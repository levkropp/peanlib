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
* 23 49
s 108
= 31 109
imp 110 9
all 111
imp 112 9
v n8
* 3 109
+ 115 5
= 114 116
imp 117 9
all 118
imp 119 9
imp 120 9
imp 113 121
imp 122 9
imp 123 48
imp 29 124
all 125
all 126
imp 127 9
imp 90 128
imp 129 9
imp 130 9
all 131
imp 132 9
imp 133 9
all 134
imp 135 9
all 136
all 137
all 138
all 139
+ 1 3
* 1 49
s 142
= 141 143
imp 144 9
all 145
imp 146 9
* 3 143
+ 148 0
= 114 149
imp 150 9
all 151
imp 152 9
imp 153 9
imp 147 154
imp 155 9
v n5
* 1 157
s 158
= 4 159
imp 160 9
all 161
imp 162 9
* 3 159
+ 164 1
= 25 165
imp 166 9
all 167
imp 168 9
imp 169 9
imp 163 170
imp 171 9
* 75 49
s 173
= 24 174
imp 175 9
all 176
imp 177 9
* 3 174
+ 179 13
= 114 180
imp 181 9
all 182
imp 183 9
imp 184 9
imp 178 185
imp 186 9
* 75 157
s 188
= 31 189
imp 190 9
all 191
imp 192 9
* 3 189
+ 194 5
= 25 195
imp 196 9
all 197
imp 198 9
imp 199 9
imp 193 200
imp 201 9
= 74 49
imp 203 9
all 204
imp 205 9
v n10
* 73 207
s 208
= 24 209
imp 210 9
all 211
imp 212 9
v n11
* 3 209
+ 215 13
= 214 216
imp 217 9
all 218
imp 219 9
imp 220 9
imp 213 221
imp 222 9
* 73 114
s 224
= 31 225
imp 226 9
all 227
imp 228 9
v n9
* 3 225
+ 231 5
= 230 232
imp 233 9
all 234
imp 235 9
imp 236 9
imp 229 237
imp 238 9
= 31 49
imp 240 9
all 241
imp 242 9
* 49 32
+ 5 244
s 245
+ 246 3
s 75
* 248 214
s 249
= 247 250
imp 251 9
all 252
imp 253 9
v n12
* 3 250
+ 256 245
= 255 257
imp 258 9
all 259
imp 260 9
imp 261 9
imp 254 262
imp 263 9
* 13 49
s 265
+ 266 3
* 248 230
s 268
= 267 269
imp 270 9
all 271
imp 272 9
* 3 269
+ 274 265
= 207 275
imp 276 9
all 277
imp 278 9
imp 279 9
imp 273 280
imp 281 9
imp 282 9
imp 264 283
imp 284 9
imp 285 9
imp 243 286
imp 287 9
imp 288 9
all 289
imp 290 9
imp 239 291
imp 223 292
imp 206 293
all 294
all 295
all 296
= 24 5
imp 298 9
all 299
imp 300 9
imp 297 301
imp 202 302
imp 187 303
imp 172 304
imp 156 305
all 306
all 307
all 308
all 309
all 310
all 311
all 312
all 313
imp 314 9
imp 140 315
imp 316 9
+ 75 3
* 1 214
s 319
= 318 320
imp 321 9
all 322
imp 323 9
* 3 320
+ 325 39
= 255 326
imp 327 9
all 328
imp 329 9
imp 330 9
imp 324 331
imp 332 9
* 1 230
s 334
= 141 335
imp 336 9
all 337
imp 338 9
* 3 335
+ 340 0
= 207 341
imp 342 9
all 343
imp 344 9
imp 345 9
imp 339 346
imp 347 9
= 4 143
imp 349 9
all 350
imp 351 9
+ 148 1
= 114 353
imp 354 9
all 355
imp 356 9
imp 357 9
imp 352 358
imp 359 9
s 25
* 361 214
s 362
= 74 363
imp 364 9
all 365
imp 366 9
* 3 363
+ 368 32
= 255 369
imp 370 9
all 371
imp 372 9
imp 373 9
imp 367 374
imp 375 9
* 361 230
s 377
= 24 378
imp 379 9
all 380
imp 381 9
* 3 378
+ 383 13
= 207 384
imp 385 9
all 386
imp 387 9
imp 388 9
imp 382 389
imp 390 9
* 361 49
s 392
= 31 393
imp 394 9
all 395
imp 396 9
* 3 393
+ 398 5
= 114 399
imp 400 9
all 401
imp 402 9
imp 403 9
imp 397 404
imp 405 9
= 318 207
imp 407 9
all 408
imp 409 9
v n15
* 75 411
s 412
= 74 413
imp 414 9
all 415
imp 416 9
v n16
* 3 413
+ 419 32
= 418 420
imp 421 9
all 422
imp 423 9
imp 424 9
imp 417 425
imp 426 9
v n13
* 75 428
s 429
= 24 430
imp 431 9
all 432
imp 433 9
v n14
* 3 430
+ 436 13
= 435 437
imp 438 9
all 439
imp 440 9
imp 441 9
imp 434 442
imp 443 9
* 75 214
s 445
= 31 446
imp 447 9
all 448
imp 449 9
* 3 446
+ 451 5
= 255 452
imp 453 9
all 454
imp 455 9
imp 456 9
imp 450 457
imp 458 9
* 207 39
+ 5 460
s 461
+ 462 3
s 157
s 464
* 465 418
s 466
= 463 467
imp 468 9
all 469
imp 470 9
v n17
* 3 467
+ 473 461
= 472 474
imp 475 9
all 476
imp 477 9
imp 478 9
imp 471 479
imp 480 9
* 207 32
+ 5 482
s 483
+ 484 3
* 465 435
s 486
= 485 487
imp 488 9
all 489
imp 490 9
* 3 487
+ 492 483
= 411 493
imp 494 9
all 495
imp 496 9
imp 497 9
imp 491 498
imp 499 9
* 13 207
s 501
+ 502 3
* 465 255
s 504
= 503 505
imp 506 9
all 507
imp 508 9
* 3 505
+ 510 501
= 428 511
imp 512 9
all 513
imp 514 9
imp 515 9
imp 509 516
imp 517 9
imp 518 9
imp 500 519
imp 520 9
imp 521 9
imp 481 522
imp 523 9
imp 524 9
all 525
imp 526 9
imp 459 527
imp 444 528
imp 427 529
imp 410 530
all 531
all 532
all 533
all 534
* 3 32
+ 5 536
= 13 537
imp 535 538
imp 406 539
imp 391 540
imp 376 541
imp 360 542
imp 348 543
imp 333 544
all 545
all 546
all 547
all 548
all 549
all 550
all 551
all 552
all 553
all 554
all 555
all 556
= 141 157
imp 558 9
all 559
imp 560 9
+ 39 3
= 562 32
imp 563 9
all 564
imp 565 9
= 24 114
imp 567 9
all 568
imp 569 9
* 5 230
s 571
+ 572 3
= 573 55
imp 574 9
all 575
imp 576 9
+ 60 571
= 39 578
imp 579 9
all 580
imp 581 9
imp 582 9
imp 577 583
imp 584 9
imp 48 585
imp 570 586
all 587
all 588
* 361 5
s 590
= 318 591
imp 592 9
all 593
imp 594 9
* 3 591
+ 596 39
= 13 597
imp 598 9
all 599
imp 600 9
imp 601 9
imp 595 602
imp 603 9
imp 604 9
imp 589 605
imp 606 9
imp 607 9
imp 22 608
imp 609 9
imp 610 9
all 611
imp 612 9
imp 613 9
all 614
imp 615 9
= 24 49
imp 617 9
all 618
imp 619 9
imp 620 586
all 621
all 622
* 464 5
s 624
= 74 625
imp 626 9
all 627
imp 628 9
* 3 625
+ 630 32
= 13 631
imp 632 9
all 633
imp 634 9
imp 635 9
imp 629 636
imp 637 9
imp 638 9
imp 623 639
imp 640 9
imp 641 9
imp 22 642
imp 643 9
imp 644 9
all 645
imp 646 9
imp 647 9
all 648
imp 649 9
+ 13 3
= 651 5
imp 652 9
all 653
imp 654 9
imp 650 655
imp 616 656
imp 566 657
imp 561 658
all 659
all 660
all 661
all 662
all 663
+ 464 3
= 665 25
imp 666 9
all 667
imp 668 9
* 157 32
+ 39 670
= 671 13
= 157 0
= 5 0
imp 673 674
= 141 25
imp 676 9
all 677
imp 678 9
* 25 13
+ 680 3
= 681 32
imp 682 9
imp 243 683
imp 684 9
imp 685 9
all 686
imp 687 9
imp 679 688
imp 689 9
imp 675 690
imp 691 9
= 3 13
imp 673 693
= 31 25
imp 695 9
all 696
imp 697 9
* 25 3
+ 699 5
= 700 32
imp 701 9
all 702
imp 703 9
imp 704 9
imp 698 705
imp 706 9
imp 679 707
imp 708 9
imp 694 709
imp 710 9
= 5 32
= 3 39
imp 713 9
imp 712 714
imp 715 9
imp 711 716
imp 692 717
imp 672 718
imp 669 719
all 720
all 721
all 722
all 723
all 724
all 725
imp 726 9
imp 664 727
imp 728 9
imp 729 9
imp 314 730
imp 731 9
imp 732 9
imp 557 733
imp 734 9
imp 735 9
imp 140 736
imp 737 9
= 141 159
imp 739 9
all 740
imp 741 9
+ 164 0
= 25 743
imp 744 9
all 745
imp 746 9
imp 747 9
imp 742 748
imp 749 9
= 49 0
= 13 0
imp 751 752
= 141 114
imp 754 9
all 755
imp 756 9
= 31 230
imp 758 9
all 759
imp 760 9
* 114 32
+ 762 3
= 763 5
imp 764 9
imp 761 765
imp 766 9
imp 767 9
all 768
imp 769 9
imp 757 770
imp 771 9
imp 753 772
imp 773 9
= 5 3
imp 751 775
* 114 3
+ 777 13
= 778 5
imp 779 9
all 780
imp 781 9
imp 782 9
imp 570 783
imp 784 9
imp 757 785
imp 786 9
imp 776 787
imp 788 9
* 114 39
+ 13 790
s 791
+ 792 3
= 793 505
imp 794 9
all 795
imp 796 9
+ 510 791
= 428 798
imp 799 9
all 800
imp 801 9
imp 802 9
imp 797 803
imp 804 9
* 465 207
s 806
= 31 807
imp 808 9
all 809
imp 810 9
* 3 807
+ 812 5
= 214 813
imp 814 9
all 815
imp 816 9
imp 817 9
imp 811 818
imp 819 9
imp 820 9
imp 805 821
imp 822 9
imp 823 9
imp 789 824
imp 825 9
imp 826 9
imp 774 827
imp 828 9
imp 829 9
all 830
imp 831 9
imp 832 9
all 833
imp 834 9
imp 239 835
imp 223 836
imp 206 837
all 838
all 839
all 840
imp 841 775
imp 202 842
imp 187 843
imp 750 844
imp 156 845
all 846
all 847
all 848
all 849
all 850
all 851
all 852
all 853
* 1 32
s 855
= 141 856
imp 857 9
all 858
imp 859 9
* 3 856
+ 861 0
= 39 862
imp 863 9
all 864
imp 865 9
imp 866 9
imp 860 867
imp 868 9
= 24 39
imp 870 9
all 871
imp 872 9
* 23 157
s 874
= 31 875
imp 876 9
all 877
imp 878 9
* 3 875
+ 880 5
= 25 881
imp 882 9
all 883
imp 884 9
imp 885 9
imp 879 886
imp 887 9
+ 1 6
s 889
+ 890 3
* 53 157
s 892
= 891 893
imp 894 9
all 895
imp 896 9
* 3 893
+ 898 889
= 25 899
imp 900 9
all 901
imp 902 9
imp 903 9
imp 897 904
imp 905 9
imp 888 906
imp 873 907
all 908
all 909
= 3 5
imp 910 911
imp 48 912
imp 869 913
all 914
all 915
all 916
all 917
* 0 0
+ 3 919
= 920 3
all 921
imp 922 9
imp 918 923
imp 924 9
imp 925 9
imp 854 926
imp 927 9
imp 928 9
imp 140 929
imp 930 9
= 141 32
imp 932 9
all 933
imp 934 9
imp 673 775
+ 699 13
= 937 5
imp 938 9
all 939
imp 940 9
imp 941 9
imp 29 942
imp 943 9
imp 679 944
imp 945 9
imp 936 946
imp 947 9
imp 948 9
all 949
imp 950 9
imp 123 951
imp 29 952
all 953
all 954
= 31 32
imp 956 9
all 957
imp 958 9
imp 955 959
imp 888 960
imp 873 961
imp 935 962
all 963
all 964
all 965
all 966
all 967
all 968
imp 969 9
imp 140 970
imp 971 9
* 1 39
s 973
= 141 974
imp 975 9
all 976
imp 977 9
* 3 974
+ 979 0
= 157 980
imp 981 9
all 982
imp 983 9
imp 984 9
imp 978 985
imp 986 9
* 73 39
s 988
= 31 989
imp 990 9
all 991
imp 992 9
* 3 989
+ 994 5
= 157 995
imp 996 9
all 997
imp 998 9
imp 999 9
imp 993 1000
imp 1001 9
= 24 157
imp 1003 9
all 1004
imp 1005 9
* 23 25
s 1007
= 31 1008
imp 1009 9
all 1010
imp 1011 9
* 3 1008
+ 1013 5
= 49 1014
imp 1015 9
all 1016
imp 1017 9
imp 1018 9
imp 1012 1019
imp 1020 9
= 3 0
* 157 13
+ 5 1023
s 1024
+ 1025 3
s 73
* 1027 49
s 1028
= 1026 1029
imp 1030 9
all 1031
imp 1032 9
* 3 1029
+ 1034 1024
= 114 1035
imp 1036 9
all 1037
imp 1038 9
imp 1039 9
imp 1033 1040
imp 1041 9
imp 1042 9
imp 1022 1043
imp 1044 9
imp 1045 9
all 1046
imp 1047 9
imp 1021 1048
imp 1006 1049
all 1050
all 1051
imp 1052 1022
imp 1002 1053
imp 987 1054
all 1055
all 1056
all 1057
all 1058
all 1059
* 1 207
s 1061
= 141 1062
imp 1063 9
all 1064
imp 1065 9
* 3 1062
+ 1067 0
= 214 1068
imp 1069 9
all 1070
imp 1071 9
imp 1072 9
imp 1066 1073
imp 1074 9
* 1 114
s 1076
= 141 1077
imp 1078 9
all 1079
imp 1080 9
* 3 1077
+ 1082 0
= 230 1083
imp 1084 9
all 1085
imp 1086 9
imp 1087 9
imp 1081 1088
imp 1089 9
* 1 25
s 1091
= 4 1092
imp 1093 9
all 1094
imp 1095 9
* 3 1092
+ 1097 1
= 49 1098
imp 1099 9
all 1100
imp 1101 9
imp 1102 9
imp 1096 1103
imp 1104 9
* 464 207
s 1106
= 74 1107
imp 1108 9
all 1109
imp 1110 9
* 3 1107
+ 1112 32
= 214 1113
imp 1114 9
all 1115
imp 1116 9
imp 1117 9
imp 1111 1118
imp 1119 9
* 464 114
s 1121
= 24 1122
imp 1123 9
all 1124
imp 1125 9
* 3 1122
+ 1127 13
= 230 1128
imp 1129 9
all 1130
imp 1131 9
imp 1132 9
imp 1126 1133
imp 1134 9
* 464 25
s 1136
= 31 1137
imp 1138 9
all 1139
imp 1140 9
* 3 1137
+ 1142 5
= 49 1143
imp 1144 9
all 1145
imp 1146 9
imp 1147 9
imp 1141 1148
imp 1149 9
= 318 230
imp 1151 9
all 1152
imp 1153 9
* 75 435
s 1155
= 74 1156
imp 1157 9
all 1158
imp 1159 9
* 3 1156
+ 1161 32
= 411 1162
imp 1163 9
all 1164
imp 1165 9
imp 1166 9
imp 1160 1167
imp 1168 9
* 75 255
s 1170
= 24 1171
imp 1172 9
all 1173
imp 1174 9
* 3 1171
+ 1176 13
= 428 1177
imp 1178 9
all 1179
imp 1180 9
imp 1181 9
imp 1175 1182
imp 1183 9
* 75 207
s 1185
= 31 1186
imp 1187 9
all 1188
imp 1189 9
* 3 1186
+ 1191 5
= 214 1192
imp 1193 9
all 1194
imp 1195 9
imp 1196 9
imp 1190 1197
imp 1198 9
* 230 39
+ 5 1200
s 1201
+ 1202 3
* 465 411
s 1204
= 1203 1205
imp 1206 9
all 1207
imp 1208 9
* 3 1205
+ 1210 1201
= 418 1211
imp 1212 9
all 1213
imp 1214 9
imp 1215 9
imp 1209 1216
imp 1217 9
* 230 32
+ 5 1219
s 1220
+ 1221 3
* 465 428
s 1223
= 1222 1224
imp 1225 9
all 1226
imp 1227 9
* 3 1224
+ 1229 1220
= 435 1230
imp 1231 9
all 1232
imp 1233 9
imp 1234 9
imp 1228 1235
imp 1236 9
* 13 230
s 1238
+ 1239 3
* 465 214
s 1241
= 1240 1242
imp 1243 9
all 1244
imp 1245 9
* 3 1242
+ 1247 1238
= 255 1248
imp 1249 9
all 1250
imp 1251 9
imp 1252 9
imp 1246 1253
imp 1254 9
imp 1255 9
imp 1237 1256
imp 1257 9
imp 1258 9
imp 1218 1259
imp 1260 9
imp 1261 9
all 1262
imp 1263 9
imp 1199 1264
imp 1184 1265
imp 1169 1266
imp 1154 1267
all 1268
all 1269
all 1270
all 1271
= 13 5
imp 1272 1273
imp 1150 1274
imp 1135 1275
imp 1120 1276
imp 1105 1277
imp 1090 1278
imp 1075 1279
all 1280
all 1281
all 1282
all 1283
all 1284
all 1285
all 1286
all 1287
all 1288
all 1289
all 1290
imp 1291 9
imp 1060 1292
imp 1293 9
imp 1294 9
imp 140 1295
imp 1296 9
= 4 157
imp 1298 9
all 1299
imp 1300 9
= 39 0
= 32 0
imp 1303 752
imp 1303 9
= 13 1
imp 1305 1306
imp 1307 9
imp 1304 1308
imp 1309 9
imp 1302 1310
= 39 1
= 13 32
imp 1312 1313
* 5 207
s 1315
+ 1316 3
= 1317 55
imp 1318 9
all 1319
imp 1320 9
+ 60 1315
= 39 1322
imp 1323 9
all 1324
imp 1325 9
imp 1326 9
imp 1321 1327
imp 1328 9
imp 48 1329
imp 570 1330
all 1331
all 1332
= 74 591
imp 1334 9
all 1335
imp 1336 9
+ 596 32
= 13 1338
imp 1339 9
all 1340
imp 1341 9
imp 1342 9
imp 1337 1343
imp 1344 9
imp 1345 9
imp 1333 1346
imp 1347 9
imp 1348 9
imp 22 1349
imp 1350 9
imp 1351 9
all 1352
imp 1353 9
imp 1354 9
all 1355
imp 1356 9
= 665 5
imp 1358 9
all 1359
imp 1360 9
imp 1357 1361
all 1362
= 30 39
* 5 214
s 1365
+ 1366 3
= 1367 55
imp 1368 9
all 1369
imp 1370 9
+ 60 1365
= 39 1372
imp 1373 9
all 1374
imp 1375 9
imp 1376 9
imp 1371 1377
imp 1378 9
imp 48 1379
imp 29 1380
all 1381
all 1382
imp 1383 91
imp 1384 9
imp 1385 9
imp 22 1386
imp 1387 9
imp 1388 9
all 1389
imp 1390 9
imp 1391 9
all 1392
imp 1393 9
+ 5 3
= 1395 25
imp 1396 9
all 1397
imp 1398 9
imp 1394 1399
imp 1364 1400
all 1401
all 1402
imp 1403 9
imp 935 1404
imp 1405 9
imp 1305 1406
imp 1407 9
imp 1363 1408
imp 1409 9
imp 1410 9
imp 1304 1411
imp 1412 9
imp 1301 1413
imp 1414 9
imp 1314 1415
imp 1416 9
imp 1417 9
imp 1311 1418
imp 1419 9
imp 29 586
all 1421
all 1422
imp 1423 91
imp 1424 9
imp 1425 9
imp 22 1426
imp 1427 9
imp 1428 9
all 1429
imp 1430 9
imp 1431 9
all 1432
imp 1433 9
+ 32 3
= 1435 13
imp 1436 9
all 1437
imp 1438 9
= 318 5
imp 1440 9
all 1441
imp 1442 9
imp 1439 1443
imp 1443 1439
imp 1445 9
imp 1444 1446
imp 1447 9
imp 1434 1448
imp 1420 1449
imp 1301 1450
all 1451
all 1452
all 1453
all 1454
all 1455
imp 1456 9
imp 1297 1457
imp 1458 9
imp 1459 9
imp 972 1460
imp 1461 9
imp 1462 9
imp 931 1463
imp 1464 9
imp 1465 9
imp 738 1466
imp 1467 9
imp 1468 9
imp 317 1469
imp 1470 9
imp 1471 9
imp 107 1472
imp 1473 9"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
= 619 112
imp 889 89
all 890
imp 891 89
s 133
+ 893 1
= 894 135
imp 895 89
all 896
imp 897 89
imp 108 898
imp 892 899
all 900
all 901
all 902
all 903
* 51 576
s 905
= 289 906
imp 907 89
all 908
imp 909 89
* 1 906
+ 911 0
= 747 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 910 917
imp 918 89
* 51 252
s 920
= 217 921
imp 922 89
all 923
imp 924 89
* 1 921
+ 926 51
= 569 927
imp 928 89
all 929
imp 930 89
imp 931 89
imp 925 932
imp 933 89
* 618 576
s 935
= 169 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 17
= 747 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
* 618 252
s 950
= 7 951
imp 952 89
all 953
imp 954 89
* 1 951
+ 956 5
= 569 957
imp 958 89
all 959
imp 960 89
imp 961 89
imp 955 962
imp 963 89
= 722 576
imp 965 89
all 966
imp 967 89
v n10
* 356 969
s 970
= 169 971
imp 972 89
all 973
imp 974 89
v n11
* 1 971
+ 977 17
= 976 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 975 983
imp 984 89
* 356 747
s 986
= 7 987
imp 988 89
all 989
imp 990 89
* 1 987
+ 992 5
= 780 993
imp 994 89
all 995
imp 996 89
imp 997 89
imp 991 998
imp 999 89
= 7 576
imp 1001 89
all 1002
imp 1003 89
* 576 112
+ 5 1005
s 1006
+ 1007 1
* 857 976
s 1009
= 1008 1010
imp 1011 89
all 1012
imp 1013 89
v n12
* 1 1010
+ 1016 1006
= 1015 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 1014 1022
imp 1023 89
* 17 576
s 1025
+ 1026 1
* 857 780
s 1028
= 1027 1029
imp 1030 89
all 1031
imp 1032 89
* 1 1029
+ 1034 1025
= 969 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
imp 1033 1040
imp 1041 89
imp 1042 89
imp 1024 1043
imp 1044 89
imp 1045 89
imp 1004 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
imp 1000 1051
imp 985 1052
imp 968 1053
all 1054
all 1055
all 1056
imp 1057 186
imp 964 1058
imp 949 1059
imp 934 1060
imp 919 1061
all 1062
all 1063
all 1064
all 1065
all 1066
all 1067
all 1068
all 1069
* 51 976
s 1071
= 619 1072
imp 1073 89
all 1074
imp 1075 89
* 1 1072
+ 1077 127
= 1015 1078
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
imp 1076 1083
imp 1084 89
* 51 780
s 1086
= 289 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 0
= 969 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
= 217 906
imp 1101 89
all 1102
imp 1103 89
+ 911 51
= 747 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1104 1110
imp 1111 89
* 846 976
s 1113
= 722 1114
imp 1115 89
all 1116
imp 1117 89
* 1 1114
+ 1119 112
= 1015 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
imp 1118 1125
imp 1126 89
* 846 780
s 1128
= 169 1129
imp 1130 89
all 1131
imp 1132 89
* 1 1129
+ 1134 17
= 969 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1133 1140
imp 1141 89
* 846 576
s 1143
= 7 1144
imp 1145 89
all 1146
imp 1147 89
* 1 1144
+ 1149 5
= 747 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1148 1155
imp 1156 89
= 619 969
imp 1158 89
all 1159
imp 1160 89
v n15
* 618 1162
s 1163
= 722 1164
imp 1165 89
all 1166
imp 1167 89
v n16
* 1 1164
+ 1170 112
= 1169 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 1168 1176
imp 1177 89
v n13
* 618 1179
s 1180
= 169 1181
imp 1182 89
all 1183
imp 1184 89
v n14
* 1 1181
+ 1187 17
= 1186 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
imp 1185 1193
imp 1194 89
* 618 976
s 1196
= 7 1197
imp 1198 89
all 1199
imp 1200 89
* 1 1197
+ 1202 5
= 1015 1203
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
imp 1201 1208
imp 1209 89
* 969 127
+ 5 1211
s 1212
+ 1213 1
s 620
* 1215 1169
s 1216
= 1214 1217
imp 1218 89
all 1219
imp 1220 89
v n17
* 1 1217
+ 1223 1212
= 1222 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1221 1229
imp 1230 89
* 969 112
+ 5 1232
s 1233
+ 1234 1
* 1215 1186
s 1236
= 1235 1237
imp 1238 89
all 1239
imp 1240 89
* 1 1237
+ 1242 1233
= 1162 1243
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
imp 1241 1248
imp 1249 89
* 17 969
s 1251
+ 1252 1
* 1215 1015
s 1254
= 1253 1255
imp 1256 89
all 1257
imp 1258 89
* 1 1255
+ 1260 1251
= 1179 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1259 1266
imp 1267 89
imp 1268 89
imp 1250 1269
imp 1270 89
imp 1271 89
imp 1231 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1210 1277
imp 1195 1278
imp 1178 1279
imp 1161 1280
all 1281
all 1282
all 1283
all 1284
* 1 112
+ 5 1286
= 17 1287
imp 1285 1288
imp 1157 1289
imp 1142 1290
imp 1127 1291
imp 1112 1292
imp 1100 1293
imp 1085 1294
all 1295
all 1296
all 1297
all 1298
all 1299
all 1300
all 1301
all 1302
all 1303
all 1304
all 1305
all 1306
= 70 5
imp 1308 89
all 1309
imp 1310 89
imp 192 108
imp 1311 1312
all 1313
all 1314
imp 845 89
all 1316
imp 1317 89
all 1318
all 1319
* 5 569
s 1321
+ 1322 1
= 1323 258
imp 1324 89
all 1325
imp 1326 89
+ 263 1321
= 127 1328
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 1327 1333
imp 1334 89
imp 251 1335
imp 236 1336
all 1337
all 1338
= 722 219
imp 1340 89
all 1341
imp 1342 89
+ 224 112
= 17 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1343 1349
imp 1350 89
imp 1351 89
imp 1339 1352
imp 1353 89
imp 1354 89
imp 232 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
= 1 51
imp 1363 1364
all 1365
all 1366
= 722 859
imp 1368 89
all 1369
imp 1370 89
+ 864 112
= 17 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1371 1377
imp 1378 89
imp 1379 89
imp 853 1380
imp 1381 89
imp 1382 89
imp 232 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
= 169 576
imp 1392 89
all 1393
imp 1394 89
* 5 747
s 1396
+ 1397 1
= 1398 258
imp 1399 89
all 1400
imp 1401 89
+ 263 1396
= 127 1403
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
imp 1402 1408
imp 1409 89
imp 251 1410
imp 1395 1411
all 1412
all 1413
* 620 5
s 1415
= 722 1416
imp 1417 89
all 1418
imp 1419 89
* 1 1416
+ 1421 112
= 17 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1420 1427
imp 1428 89
imp 1429 89
imp 1414 1430
imp 1431 89
imp 1432 89
imp 232 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
= 5 1286
imp 1442 89
imp 1441 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1391 1448
all 1449
all 1450
all 1451
= 619 1416
imp 1453 89
all 1454
imp 1455 89
+ 1421 127
= 17 1457
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
imp 1456 1462
imp 1463 89
imp 1464 89
imp 1414 1465
imp 1466 89
imp 1467 89
imp 232 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
imp 1441 104
imp 1476 1477
all 1478
all 1479
all 1480
all 1481
* 5 780
s 1483
+ 1484 1
= 1485 258
imp 1486 89
all 1487
imp 1488 89
+ 263 1483
= 127 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1489 1495
imp 1496 89
imp 251 1497
imp 740 1498
all 1499
all 1500
imp 1501 834
imp 1502 89
imp 1503 89
imp 232 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
+ 747 569
= 169 1513
imp 1514 89
all 1515
imp 1516 89
imp 1517 1498
all 1518
all 1519
* 252 112
s 1521
+ 1522 1
+ 569 127
s 1524
* 1525 5
s 1526
= 1523 1527
imp 1528 89
all 1529
imp 1530 89
* 1 1527
+ 1532 1521
= 17 1533
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
imp 1531 1538
imp 1539 89
imp 1540 89
imp 1520 1541
imp 1542 89
imp 1543 89
imp 232 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1512 1552
all 1553
all 1554
imp 845 1555
all 1556
all 1557
all 1558
= 169 747
imp 1560 89
all 1561
imp 1562 89
imp 1563 1498
all 1564
all 1565
* 846 5
s 1567
= 619 1568
imp 1569 89
all 1570
imp 1571 89
* 1 1568
+ 1573 127
= 17 1574
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
imp 1572 1579
imp 1580 89
imp 1581 89
imp 1566 1582
imp 1583 89
imp 1584 89
imp 232 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1395 1498
all 1594
all 1595
imp 1596 1430
imp 1597 89
imp 1598 89
imp 232 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1607 1311
imp 1593 1608
imp 132 1609
all 1610
all 1611
all 1612
all 1613
all 1614
imp 845 302
all 1616
all 1617
imp 302 1618
all 1619
= 289 252
imp 1621 89
all 1622
imp 1623 89
imp 1607 108
imp 1593 1625
imp 132 1626
imp 1624 1627
all 1628
all 1629
all 1630
all 1631
all 1632
= 722 252
imp 1634 89
all 1635
imp 1636 89
* 127 112
+ 1638 17
= 1639 252
imp 1640 89
imp 1637 1641
imp 1642 89
= 7 252
imp 1644 89
all 1645
imp 1646 89
* 127 5
+ 1648 1
= 1649 252
imp 1650 89
imp 1647 1651
imp 1652 89
= 112 5
= 17 1
imp 1655 89
imp 1654 1656
imp 1657 89
imp 1653 1658
imp 1643 1659
all 1660
all 1661
all 1662
all 1663
all 1664
all 1665
= 17 0
= 5 0
imp 1667 1668
= 7 127
imp 1670 89
all 1671
imp 1672 89
+ 406 1
= 1674 127
imp 1675 89
imp 1673 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 550 1681
imp 1682 89
imp 1669 1683
imp 1684 89
imp 1667 191
+ 148 1
= 1687 127
imp 1688 89
imp 1673 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 550 1694
imp 1695 89
imp 1686 1696
imp 1697 89
imp 1698 104
imp 1685 1699
all 1700
all 1701
all 1702
all 1703
+ 69 1
= 1705 112
imp 1706 89
imp 480 1707
imp 1708 89
imp 1709 1685
all 1710
all 1711
all 1712
all 1713
= 5 112
imp 1667 1715
+ 311 17
= 1717 127
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 797 1722
imp 1723 89
imp 550 1724
imp 1725 89
imp 1716 1726
imp 1727 89
= 1 112
imp 1667 1729
+ 311 5
= 1731 127
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
imp 480 1736
imp 1737 89
imp 550 1738
imp 1739 89
imp 1730 1740
imp 1741 89
imp 1742 104
imp 1728 1743
all 1744
all 1745
all 1746
all 1747
imp 1709 1742
all 1749
all 1750
all 1751
all 1752
+ 620 1
= 1754 569
imp 1755 89
all 1756
imp 1757 89
+ 127 1521
= 1759 17
= 252 0
imp 1761 1668
= 289 569
imp 1763 89
all 1764
imp 1765 89
* 569 17
+ 1767 1
= 1768 112
imp 1769 89
imp 1004 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1766 1775
imp 1776 89
imp 1762 1777
imp 1778 89
= 1 17
imp 1761 1780
= 7 569
imp 1782 89
all 1783
imp 1784 89
* 569 1
+ 1786 5
= 1787 112
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1785 1792
imp 1793 89
imp 1766 1794
imp 1795 89
imp 1781 1796
imp 1797 89
= 1 127
imp 1799 89
imp 1715 1800
imp 1801 89
imp 1798 1802
imp 1779 1803
imp 1760 1804
imp 1758 1805
all 1806
all 1807
all 1808
all 1809
all 1810
all 1811
imp 1742 1709
imp 1685 1813
imp 550 1814
all 1815
all 1816
all 1817
all 1818
imp 1742 1706
imp 1685 1820
all 1821
all 1822
all 1823
all 1824
= 289 921
imp 1826 89
all 1827
imp 1828 89
+ 926 0
= 569 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1829 1835
imp 1836 89
= 576 0
imp 1838 1667
= 289 747
imp 1840 89
all 1841
imp 1842 89
= 7 780
imp 1844 89
all 1845
imp 1846 89
* 747 112
+ 1848 1
= 1849 5
imp 1850 89
imp 1847 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1843 1856
imp 1857 89
imp 1839 1858
imp 1859 89
imp 1838 104
* 747 1
+ 1862 17
= 1863 5
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
imp 1563 1868
imp 1869 89
imp 1843 1870
imp 1871 89
imp 1861 1872
imp 1873 89
* 747 127
+ 17 1875
s 1876
+ 1877 1
= 1878 1255
imp 1879 89
all 1880
imp 1881 89
+ 1260 1876
= 1179 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 1882 1888
imp 1889 89
* 1215 969
s 1891
= 7 1892
imp 1893 89
all 1894
imp 1895 89
* 1 1892
+ 1897 5
= 976 1898
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1896 1903
imp 1904 89
imp 1905 89
imp 1890 1906
imp 1907 89
imp 1908 89
imp 1874 1909
imp 1910 89
imp 1911 89
imp 1860 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1000 1920
imp 985 1921
imp 968 1922
all 1923
all 1924
all 1925
imp 1926 104
imp 964 1927
imp 949 1928
imp 1837 1929
imp 919 1930
all 1931
all 1932
all 1933
all 1934
all 1935
all 1936
all 1937
all 1938
* 51 112
s 1940
= 289 1941
imp 1942 89
all 1943
imp 1944 89
* 1 1941
+ 1946 0
= 127 1947
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1945 1952
imp 1953 89
= 169 127
imp 1955 89
all 1956
imp 1957 89
= 7 438
imp 1959 89
all 1960
imp 1961 89
* 1 438
+ 1963 5
= 569 1964
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 1962 1969
imp 1970 89
+ 51 218
s 1972
+ 1973 1
* 256 252
s 1975
= 1974 1976
imp 1977 89
all 1978
imp 1979 89
* 1 1976
+ 1981 1972
= 569 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1980 1987
imp 1988 89
imp 1971 1989
imp 1958 1990
all 1991
all 1992
= 1 5
imp 1993 1994
imp 251 1995
imp 1954 1996
all 1997
all 1998
all 1999
all 2000
* 0 0
+ 1 2002
= 2003 1
all 2004
imp 1761 104
+ 1786 17
= 2007 5
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
imp 740 2012
imp 2013 89
imp 1766 2014
imp 2015 89
imp 2006 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 756 2021
imp 740 2022
all 2023
all 2024
imp 2025 480
imp 1971 2026
imp 1958 2027
imp 550 2028
all 2029
all 2030
all 2031
all 2032
all 2033
all 2034
* 51 127
s 2036
= 289 2037
imp 2038 89
all 2039
imp 2040 89
* 1 2037
+ 2042 0
= 252 2043
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
imp 2041 2048
imp 2049 89
* 252 17
+ 5 2051
s 2052
+ 2053 1
s 356
* 2055 576
s 2056
= 2054 2057
imp 2058 89
all 2059
imp 2060 89
* 1 2057
+ 2062 2052
= 747 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 2061 2068
imp 2069 89
imp 2070 89
imp 191 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 585 2076
imp 568 2077
all 2078
all 2079
imp 2080 191
imp 681 2081
imp 2050 2082
all 2083
all 2084
all 2085
all 2086
all 2087
* 51 969
s 2089
= 289 2090
imp 2091 89
all 2092
imp 2093 89
* 1 2090
+ 2095 0
= 976 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2094 2101
imp 2102 89
* 51 747
s 2104
= 289 2105
imp 2106 89
all 2107
imp 2108 89
* 1 2105
+ 2110 0
= 780 2111
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
imp 2109 2116
imp 2117 89
* 51 569
s 2119
= 217 2120
imp 2121 89
all 2122
imp 2123 89
* 1 2120
+ 2125 51
= 576 2126
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
imp 2124 2131
imp 2132 89
* 620 969
s 2134
= 722 2135
imp 2136 89
all 2137
imp 2138 89
* 1 2135
+ 2140 112
= 976 2141
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
imp 2139 2146
imp 2147 89
* 620 747
s 2149
= 169 2150
imp 2151 89
all 2152
imp 2153 89
* 1 2150
+ 2155 17
= 780 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2154 2161
imp 2162 89
* 620 569
s 2164
= 7 2165
imp 2166 89
all 2167
imp 2168 89
* 1 2165
+ 2170 5
= 576 2171
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
imp 2169 2176
imp 2177 89
= 619 780
imp 2179 89
all 2180
imp 2181 89
* 618 1186
s 2183
= 722 2184
imp 2185 89
all 2186
imp 2187 89
* 1 2184
+ 2189 112
= 1162 2190
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 2188 2195
imp 2196 89
* 618 1015
s 2198
= 169 2199
imp 2200 89
all 2201
imp 2202 89
* 1 2199
+ 2204 17
= 1179 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2203 2210
imp 2211 89
* 618 969
s 2213
= 7 2214
imp 2215 89
all 2216
imp 2217 89
* 1 2214
+ 2219 5
= 976 2220
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
imp 2218 2225
imp 2226 89
* 780 127
+ 5 2228
s 2229
+ 2230 1
* 1215 1162
s 2232
= 2231 2233
imp 2234 89
all 2235
imp 2236 89
* 1 2233
+ 2238 2229
= 1169 2239
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
imp 2237 2244
imp 2245 89
* 780 112
+ 5 2247
s 2248
+ 2249 1
* 1215 1179
s 2251
= 2250 2252
imp 2253 89
all 2254
imp 2255 89
* 1 2252
+ 2257 2248
= 1186 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2256 2263
imp 2264 89
* 17 780
s 2266
+ 2267 1
* 1215 976
s 2269
= 2268 2270
imp 2271 89
all 2272
imp 2273 89
* 1 2270
+ 2275 2266
= 1015 2276
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
imp 2274 2281
imp 2282 89
imp 2283 89
imp 2265 2284
imp 2285 89
imp 2286 89
imp 2246 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2227 2292
imp 2212 2293
imp 2197 2294
imp 2182 2295
all 2296
all 2297
all 2298
all 2299
imp 2300 37
imp 2178 2301
imp 2163 2302
imp 2148 2303
imp 2133 2304
imp 2118 2305
imp 2103 2306
all 2307
all 2308
all 2309
all 2310
all 2311
all 2312
all 2313
all 2314
all 2315
all 2316
all 2317
imp 186 89
imp 2319 204
all 2320
all 2321
imp 1070 89
imp 773 2323
imp 2324 89
imp 1812 89
imp 1633 2326
imp 2327 89
imp 2328 89
imp 1070 2329
imp 2330 89
imp 2331 89
imp 1307 2332
imp 2333 89
imp 2334 89
imp 773 2335
imp 2336 89
imp 2005 89
imp 2001 2338
imp 2339 89
imp 2340 89
imp 1939 2341
imp 2342 89
imp 2343 89
imp 773 2344
imp 2345 89
imp 2035 89
imp 773 2347
imp 2348 89
imp 2318 89
imp 2088 2350
imp 2351 89
imp 2352 89
imp 773 2353
imp 2354 89
= 217 252
imp 2356 89
all 2357
imp 2358 89
= 127 0
= 112 0
imp 2361 1667
imp 2361 89
= 17 51
imp 2363 2364
imp 2365 89
imp 2362 2366
imp 2367 89
imp 2360 2368
= 127 51
= 17 112
imp 2370 2371
* 5 969
s 2373
+ 2374 1
= 2375 258
imp 2376 89
all 2377
imp 2378 89
+ 263 2373
= 127 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2379 2385
imp 2386 89
imp 251 2387
imp 1563 2388
all 2389
all 2390
= 722 1568
imp 2392 89
all 2393
imp 2394 89
+ 1573 112
= 17 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
imp 2395 2401
imp 2402 89
imp 2403 89
imp 2391 2404
imp 2405 89
imp 2406 89
imp 232 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
= 1754 5
imp 2416 89
all 2417
imp 2418 89
imp 2415 2419
all 2420
= 6 127
* 5 976
s 2423
+ 2424 1
= 2425 258
imp 2426 89
all 2427
imp 2428 89
+ 263 2423
= 127 2430
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 2429 2435
imp 2436 89
imp 251 2437
imp 740 2438
all 2439
all 2440
imp 2441 834
imp 2442 89
imp 2443 89
imp 232 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
= 8 569
imp 2453 89
all 2454
imp 2455 89
imp 2452 2456
imp 2422 2457
all 2458
all 2459
imp 2460 89
imp 550 2461
imp 2462 89
imp 2363 2463
imp 2464 89
imp 2421 2465
imp 2466 89
imp 2467 89
imp 2362 2468
imp 2469 89
imp 2359 2470
imp 2471 89
imp 2372 2472
imp 2473 89
imp 2474 89
imp 2369 2475
imp 2476 89
= 619 5
imp 2478 89
all 2479
imp 2480 89
imp 117 2481
imp 2481 117
imp 2483 89
imp 2482 2484
imp 2485 89
imp 1512 2486
imp 2477 2487
imp 2359 2488
all 2489
all 2490
all 2491
all 2492
all 2493
imp 2494 89
imp 2355 2495
imp 2496 89
imp 2497 89
imp 2349 2498
imp 2499 89
imp 2500 89
imp 2346 2501
imp 2502 89
imp 2503 89
imp 2337 2504
imp 2505 89
imp 2506 89
imp 2325 2507
imp 2508 89
hyp
imp 1391 89
all 2511
imp 2512 89
imp 1318 2513
all 2514
imp 1363 89
all 2516
imp 2517 89
ind 1318
spec 2516 51 2510
spec 287 1 2510
mp 287 2520 2521
intro 2522
mp 2518 2519 2523
s 576
= 169 2525
imp 2526 89
all 2527
imp 2528 89
imp 2529 1411
all 2530
all 2531
* 1215 5
s 2533
= 722 2534
imp 2535 89
all 2536
imp 2537 89
* 1 2534
+ 2539 112
= 17 2540
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
imp 2538 2545
imp 2546 89
imp 2547 89
imp 2532 2548
imp 2549 89
imp 2550 89
imp 232 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
* 1 17
spec 2560 2563 2510
* 112 569
s 2565
+ 2566 1
= 2567 2534
imp 2568 89
all 2569
imp 2570 89
+ 2539 2565
= 17 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 2571 2577
imp 2578 89
imp 2579 89
imp 2532 2580
imp 2581 89
imp 2582 89
imp 232 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 1441 2591
imp 850 1498
all 2593
all 2594
* 112 576
s 2596
+ 2597 1
= 2598 859
imp 2599 89
all 2600
imp 2601 89
+ 864 2596
= 17 2603
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2602 2608
imp 2609 89
imp 2610 89
imp 2595 2611
imp 2612 89
imp 2613 89
imp 232 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 1512 2622
all 2623
spec 887 17 2510
spec 2624 5 2625
spec 2592 1 2626
mp 845 2627 2510
mp 884 2564 2628
intro 2629
mp 2562 2510 2630
intro 2631
gen 2632
mp 1317 2510 2633
intro 2634
dne 2635
intro 2636
gen 2637
mp 2515 2524 2638
gen 2639
mp 1320 2510 2640
mp 773 2510 2510
mp 1070 2642 2510
intro 2643
mp 2325 2510 2644
mp 1307 2510 2510
mp 1070 2510 2510
mp 1633 2510 2510
mp 1812 2648 2510
intro 2649
mp 2328 2647 2650
intro 2651
mp 2331 2646 2652
intro 2653
mp 2334 2642 2654
intro 2655
mp 2337 2510 2656
mp 1939 2510 2510
mp 2001 2510 2510
mp 2005 2659 2510
intro 2660
mp 2340 2658 2661
intro 2662
mp 2343 2642 2663
intro 2664
mp 2346 2510 2665
mp 2035 2642 2510
intro 2667
mp 2349 2510 2668
mp 2088 2510 2510
mp 2318 2670 2510
intro 2671
mp 2352 2642 2672
intro 2673
mp 2355 2510 2674
imp 2415 89
all 2676
imp 2452 89
all 2678
imp 2679 89
spec 1319 127 2510
spec 2680 17 2681
= 1754 17
imp 2683 89
all 2684
imp 2685 89
+ 846 1
= 2687 17
imp 2688 89
all 2689
imp 2690 89
= 2687 5
imp 2692 89
all 2693
imp 2694 89
imp 108 2695
imp 2691 2696
+ 2525 1
= 2698 17
imp 2699 89
all 2700
imp 2701 89
= 2698 5
imp 2703 89
all 2704
imp 2705 89
imp 108 2706
imp 2702 2707
all 2708
spec 125 618 2510
spec 2709 1 2710
spec 2697 5 2711
= 169 780
imp 2713 89
all 2714
imp 2715 89
imp 2716 2438
all 2717
all 2718
* 2525 5
s 2720
= 722 2721
imp 2722 89
all 2723
imp 2724 89
* 1 2721
+ 2726 112
= 17 2727
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 2725 2732
imp 2733 89
imp 2734 89
imp 2719 2735
imp 2736 89
imp 2737 89
imp 232 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 2695
all 2747
imp 2360 89
= 6 252
* 5 1015
s 2751
+ 2752 1
= 2753 258
imp 2754 89
all 2755
imp 2756 89
+ 263 2751
= 127 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2757 2763
imp 2764 89
imp 251 2765
imp 740 2766
all 2767
all 2768
imp 2769 834
imp 2770 89
imp 2771 89
imp 232 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
= 8 576
imp 2781 89
all 2782
imp 2783 89
imp 2780 2784
imp 2750 2785
all 2786
all 2787
imp 2788 89
imp 417 2789
imp 2790 89
imp 2749 2791
imp 2792 89
imp 2748 2793
imp 2360 2361
imp 2794 89
imp 2796 89
imp 2795 2797
= 217 569
imp 2799 89
all 2800
imp 2801 89
= 252 51
= 112 127
imp 2803 2804
imp 2798 89
imp 2802 2806
imp 2807 89
imp 2805 2808
= 112 51
imp 2749 2810
imp 2811 89
imp 2795 2812
imp 2813 89
imp 1761 2814
imp 2809 89
imp 2816 89
imp 2815 2817
mp 2816 2510 2510
intro 2819
intro 2820
mp 2818 2510 2821
intro 2822
dne 2823
mp 2807 2510 2510
intro 2825
intro 2826
mp 2809 2824 2827
intro 2828
dne 2829
mp 2802 2830 2510
mp 2796 2510 2510
intro 2832
intro 2833
mp 2798 2831 2834
intro 2835
dne 2836
mp 2748 2510 2510
intro 2838
intro 2839
mp 2794 2837 2840
intro 2841
dne 2842
spec 2747 1 2843
mp 2415 2844 2510
mp 2419 2712 2845
imp 1395 2388
all 2847
all 2848
imp 2849 1465
imp 2850 89
imp 2851 89
imp 232 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
= 289 576
imp 2861 89
all 2862
imp 2863 89
+ 252 1
= 2865 127
imp 2866 89
all 2867
imp 2868 89
= 619 2721
imp 2870 89
all 2871
imp 2872 89
+ 2726 127
= 17 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2873 2879
imp 2880 89
imp 2881 89
imp 2719 2882
imp 2883 89
imp 2884 89
imp 232 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 1563 2438
all 2894
all 2895
imp 2896 2404
imp 2897 89
imp 2898 89
imp 232 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 108
imp 2893 2908
imp 2869 2909
imp 2864 2910
+ 569 1
= 2912 252
imp 2913 89
all 2914
imp 2915 89
= 169 969
imp 2917 89
all 2918
imp 2919 89
imp 2920 2766
all 2921
all 2922
s 747
* 2924 5
s 2925
= 619 2926
imp 2927 89
all 2928
imp 2929 89
* 1 2926
+ 2931 127
= 17 2932
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 2930 2937
imp 2938 89
imp 2939 89
imp 2923 2940
imp 2941 89
imp 2942 89
imp 232 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2716 2766
all 2952
all 2953
imp 2954 2735
imp 2955 89
imp 2956 89
imp 232 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2965 108
imp 2951 2966
imp 2916 2967
imp 1843 2968
all 2969
= 289 780
imp 2971 89
all 2972
imp 2973 89
+ 576 1
= 2975 112
imp 2976 89
all 2977
imp 2978 89
= 169 976
imp 2980 89
all 2981
imp 2982 89
* 5 1179
s 2984
+ 2985 1
= 2986 258
imp 2987 89
all 2988
imp 2989 89
+ 263 2984
= 127 2991
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 2990 2996
imp 2997 89
imp 251 2998
imp 2983 2999
all 3000
all 3001
s 780
* 3003 5
s 3004
= 619 3005
imp 3006 89
all 3007
imp 3008 89
* 1 3005
+ 3010 127
= 17 3011
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
imp 3009 3016
imp 3017 89
imp 3018 89
imp 3002 3019
imp 3020 89
imp 3021 89
imp 232 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 1395 2999
all 3031
all 3032
imp 3033 1430
imp 3034 89
imp 3035 89
imp 232 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3044 108
imp 3030 3045
imp 2979 3046
imp 2974 3047
all 3048
all 3049
= 289 969
imp 3051 89
all 3052
imp 3053 89
* 5 1186
s 3055
+ 3056 1
= 3057 258
imp 3058 89
all 3059
imp 3060 89
+ 263 3055
= 127 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3061 3067
imp 3068 89
imp 251 3069
imp 1563 3070
all 3071
all 3072
imp 3073 1582
imp 3074 89
imp 3075 89
imp 232 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 1395 3070
all 3085
all 3086
imp 3087 1430
imp 3088 89
imp 3089 89
imp 232 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3098 108
imp 3084 3099
imp 132 3100
imp 3054 3101
all 3102
all 3103
all 3104
spec 1632 252 2510
spec 3105 112 3106
spec 3050 17 3107
spec 2970 1 3108
spec 2911 5 3109
= 289 51
imp 3111 89
all 3112
imp 3113 89
imp 302 302
imp 3114 3115
imp 108 302
imp 298 3117
all 3118
spec 125 51 2510
spec 3119 51 3120
spec 3116 252 3121
spec 293 0 2510
mp 3114 3122 3123
= 289 216
imp 3125 89
all 3126
imp 3127 89
= 217 5
imp 3129 89
all 3130
imp 3131 89
imp 3132 302
imp 3128 3133
spec 3119 216 3120
spec 3134 252 3135
spec 102 51 2510
mp 3128 3136 3137
mp 2802 3138 2510
mp 1766 3124 3139
mp 1766 3110 3140
mp 132 3141 2510
mp 2415 3142 2510
mp 2860 3143 2510
mp 204 2846 3144
mp 2686 2510 3145
intro 3146
gen 3147
mp 2677 2682 3148
intro 3149
dne 3150
intro 3151
mp 2482 2510 3152
imp 797 89
= 722 5
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 3159 337
spec 2321 5 2510
spec 3160 17 3161
= 112 193
imp 3163 89
all 3164
spec 395 17 2510
mp 2474 2510 2510
intro 3167
intro 3168
mp 2476 2510 3169
intro 3170
dne 3171
mp 2471 2510 2510
intro 3173
intro 3174
mp 2473 3172 3175
intro 3176
dne 3177
mp 2359 3178 2510
mp 2467 2510 2510
intro 3180
intro 3181
mp 2469 3179 3182
intro 3183
dne 3184
mp 2464 2510 2510
intro 3186
intro 3187
mp 2466 3185 3188
intro 3189
dne 3190
mp 2363 3191 2510
mp 550 2510 2510
intro 3193
intro 3194
mp 2462 3192 3195
intro 3196
dne 3197
mp 550 3166 3198
imp 2780 89
all 3200
imp 3201 89
spec 1319 252 2510
spec 3202 1 3203
= 2687 569
imp 3205 89
all 3206
imp 3207 89
spec 181 252 2510
= 113 569
imp 3210 89
all 3211
imp 3212 89
= 2687 112
imp 3214 89
all 3215
imp 3216 89
= 2698 127
imp 3218 89
all 3219
imp 3220 89
imp 692 2706
imp 3221 3222
+ 2924 1
= 3224 17
imp 3225 89
all 3226
imp 3227 89
= 3224 5
imp 3229 89
all 3230
imp 3231 89
imp 108 3232
imp 3228 3233
all 3234
spec 125 620 2510
spec 3235 17 3236
spec 3223 252 3237
mp 3217 3238 2510
= 128 17
imp 3240 89
all 3241
imp 3242 89
imp 108 692
imp 3243 3244
= 2865 17
imp 3246 89
all 3247
imp 3248 89
= 2865 5
imp 3250 89
all 3251
imp 3252 89
imp 108 3253
imp 3249 3254
all 3255
spec 125 17 2510
spec 3256 1 3257
spec 3245 252 3258
= 1754 1568
imp 3260 89
all 3261
imp 3262 89
+ 1573 252
= 17 3264
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
imp 3263 3269
imp 3270 89
imp 3271 89
imp 2896 3272
imp 3273 89
imp 3274 89
imp 232 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
= 2865 112
imp 3284 89
all 3285
imp 3286 89
= 2687 2721
imp 3288 89
all 3289
imp 3290 89
+ 2726 569
= 17 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
imp 3291 3297
imp 3298 89
imp 3299 89
imp 2954 3300
imp 3301 89
imp 3302 89
imp 232 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 1395 2766
all 3312
all 3313
imp 3314 1430
imp 3315 89
imp 3316 89
imp 232 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 692
imp 3311 3326
imp 3287 3327
imp 1843 3328
= 2912 127
imp 3330 89
all 3331
imp 3332 89
imp 2920 2999
all 3334
all 3335
imp 3336 2940
imp 3337 89
imp 3338 89
imp 232 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 1563 2999
all 3348
all 3349
imp 3350 2404
imp 3351 89
imp 3352 89
imp 232 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 108
imp 3347 3362
imp 3333 3363
imp 2974 3364
all 3365
imp 2983 3070
all 3367
all 3368
imp 3369 3019
imp 3370 89
imp 3371 89
imp 232 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 3099
imp 2979 3381
imp 3054 3382
all 3383
all 3384
= 289 976
imp 3386 89
all 3387
imp 3388 89
* 5 1162
s 3390
+ 3391 1
= 3392 258
imp 3393 89
all 3394
imp 3395 89
+ 263 3390
= 127 3397
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
imp 3396 3402
imp 3403 89
imp 251 3404
imp 1563 3405
all 3406
all 3407
imp 3408 1582
imp 3409 89
imp 3410 89
imp 232 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 1395 3405
all 3420
all 3421
imp 3422 1430
imp 3423 89
imp 3424 89
imp 232 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 108
imp 3419 3434
imp 132 3435
imp 3389 3436
all 3437
all 3438
all 3439
spec 1632 569 2510
spec 3440 112 3441
spec 3385 5 3442
spec 3366 17 3443
spec 3329 1 3444
spec 3116 569 3121
mp 3114 3446 3123
= 217 576
imp 3448 89
all 3449
imp 3450 89
spec 3134 569 3135
mp 3128 3452 3137
mp 3451 3453 2510
mp 2864 3447 3454
mp 2864 3445 3455
= 619 168
imp 3457 89
all 3458
imp 3459 89
= 1754 6
imp 3461 89
all 3462
imp 3463 89
imp 3464 3253
spec 325 112 2510
spec 3465 5 3466
subst 2419 127 6 2510 2510
mp 3460 3467 3468
mp 3243 3456 3469
mp 3283 3470 2510
mp 2452 3471 2510
mp 121 3259 3472
= 168 252
imp 3325 2784
imp 3474 3475
= 6 569
imp 740 2999
all 3478
all 3479
imp 3480 834
imp 3481 89
imp 3482 89
imp 232 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
= 8 747
imp 3492 89
all 3493
imp 3494 89
imp 3491 3495
imp 3477 3496
all 3497
all 3498
imp 3499 89
imp 1624 3500
imp 1761 89
= 722 2926
imp 3503 89
all 3504
imp 3505 89
+ 2931 112
= 17 3507
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
imp 3506 3512
imp 3513 89
imp 3514 89
imp 2923 3515
imp 3516 89
imp 3517 89
imp 232 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 2706
all 3527
imp 3501 89
imp 3502 3529
imp 3530 89
imp 3528 3531
imp 1761 2360
imp 3532 89
imp 3534 89
imp 3533 3535
= 569 51
= 127 252
imp 3537 3538
imp 3536 89
imp 3451 3540
imp 3541 89
imp 3539 3542
= 569 0
imp 3502 2370
imp 3545 89
imp 3533 3546
imp 3547 89
imp 3544 3548
imp 3543 89
imp 3550 89
imp 3549 3551
mp 3550 2510 2510
intro 3553
intro 3554
mp 3552 2510 3555
intro 3556
dne 3557
mp 3541 2510 2510
intro 3559
intro 3560
mp 3543 3558 3561
intro 3562
dne 3563
mp 3451 3564 2510
mp 3534 2510 2510
intro 3566
intro 3567
mp 3536 3565 3568
intro 3569
dne 3570
mp 3530 2510 2510
intro 3572
intro 3573
mp 3532 3571 3574
intro 3575
dne 3576
mp 3502 3577 2510
mp 3499 2510 2510
intro 3579
intro 3580
mp 3501 3578 3581
intro 3582
dne 3583
spec 3498 5 3584
spec 3476 1 3585
= 1 252
refl 127
law 3588
subst 3587 127 6 2510 3589
mp 2422 3586 3590
mp 2452 3591 2510
mp 2456 3473 3592
mp 3213 3239 3593
mp 3208 3209 3594
mp 89 2510 3595
intro 3596
gen 3597
mp 2679 3204 3598
intro 3599
dne 3600
mp 89 2510 3601
intro 3602
gen 3603
mp 3165 3199 3604
intro 3605
dne 3606
intro 3607
mp 3154 3162 3608
mp 117 2510 3609
intro 3610
mp 2362 2510 2510
intro 3612
intro 3613
mp 2469 3179 3614
intro 3615
dne 3616
mp 2361 3617 2510
refl 17
law 3619
subst 1729 17 0 3618 3620
spec 97 5 2510
subst 337 0 17 3621 3622
mp 117 2510 3623
intro 3624
mp 2363 3611 3625
intro 3626
dne 3627
intro 3628
mp 2483 3153 3629
intro 3630
intro 3631
intro 3632
intro 3633
gen 3634
gen 3635
gen 3636
gen 3637
gen 3638
mp 2494 2675 3639
intro 3640
mp 2497 2669 3641
intro 3642
mp 2500 2666 3643
intro 3644
mp 2503 2657 3645
intro 3646
mp 2506 2645 3647
intro 3648
mp 2509 2641 3649
intro 3650
intro 3651
imp 204 89
spec 616 1 2510
spec 615 5 3654
mp 3653 3655 2510
mp 186 2510 3656
intro 3657
dne 3658
intro 3659
gen 3660
gen 3661
mp 2322 3652 3662
intro 3663
= 112 1
* 1 0
+ 5 3666
* 5 0
+ 17 3668
= 3669 1
+ 5 0
add0 5
law 3672
= 3669 25
mul0 1
law 3675
refl 3667
law 3677
subst 3674 3666 0 3676 3678
subst 3670 3671 5 3673 3679
= 289 1072
imp 3681 89
all 3682
imp 3683 89
+ 1077 0
= 1015 3685
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
imp 3684 3690
imp 3691 89
= 619 1114
imp 3693 89
all 3694
imp 3695 89
+ 1119 127
= 1015 3697
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
imp 3696 3702
imp 3703 89
= 722 1129
imp 3705 89
all 3706
imp 3707 89
+ 1134 112
= 969 3709
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 3708 3714
imp 3715 89
+ 17 3666
= 112 3717
imp 1285 3718
imp 1157 3719
imp 3716 3720
imp 3704 3721
imp 1112 3722
imp 1100 3723
imp 3692 3724
* 51 1015
s 3726
= 289 3727
imp 3728 89
all 3729
imp 3730 89
* 1 3727
+ 3732 0
= 1179 3733
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
imp 3731 3738
imp 3739 89
= 217 2105
imp 3741 89
all 3742
imp 3743 89
+ 2110 51
= 780 3745
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
imp 3744 3750
imp 3751 89
* 2525 1015
s 3753
= 1754 3754
imp 3755 89
all 3756
imp 3757 89
* 1 3754
+ 3759 252
= 1179 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
imp 3758 3765
imp 3766 89
* 2525 969
s 3768
= 169 3769
imp 3770 89
all 3771
imp 3772 89
* 1 3769
+ 3774 17
= 976 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3773 3780
imp 3781 89
* 2525 747
s 3783
= 7 3784
imp 3785 89
all 3786
imp 3787 89
* 1 3784
+ 3789 5
= 780 3790
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
imp 3788 3795
imp 3796 89
= 619 976
imp 3798 89
all 3799
imp 3800 89
* 618 1169
s 3802
= 722 3803
imp 3804 89
all 3805
imp 3806 89
* 1 3803
+ 3808 112
= 1222 3809
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
imp 3807 3814
imp 3815 89
= 169 2184
imp 3817 89
all 3818
imp 3819 89
+ 2189 17
= 1162 3821
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
imp 3820 3826
imp 3827 89
= 7 2199
imp 3829 89
all 3830
imp 3831 89
+ 2204 5
= 1179 3833
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
imp 3832 3838
imp 3839 89
* 976 127
+ 5 3841
s 3842
+ 3843 1
* 1215 1222
s 3845
= 3844 3846
imp 3847 89
all 3848
imp 3849 89
v n18
* 1 3846
+ 3852 3842
= 3851 3853
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
imp 3850 3858
imp 3859 89
* 976 112
+ 5 3861
s 3862
+ 3863 1
= 3864 2233
imp 3865 89
all 3866
imp 3867 89
+ 2238 3862
= 1169 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 3868 3874
imp 3875 89
* 17 976
s 3877
+ 3878 1
= 3879 2252
imp 3880 89
all 3881
imp 3882 89
+ 2257 3877
= 1186 3884
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
imp 3883 3889
imp 3890 89
imp 3891 89
imp 3876 3892
imp 3893 89
imp 3894 89
imp 3860 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3840 3900
imp 3828 3901
imp 3816 3902
imp 3801 3903
all 3904
all 3905
all 3906
all 3907
= 127 3667
imp 3908 3909
imp 3797 3910
imp 3782 3911
imp 3767 3912
imp 3752 3913
imp 2103 3914
imp 3740 3915
all 3916
* 51 1179
s 3918
= 289 3919
imp 3920 89
all 3921
imp 3922 89
* 1 3919
+ 3924 0
= 1186 3925
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
imp 3923 3930
imp 3931 89
= 217 1087
imp 3933 89
all 3934
imp 3935 89
+ 1092 51
= 969 3937
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
imp 3936 3942
imp 3943 89
* 2924 1179
s 3945
= 722 3946
imp 3947 89
all 3948
imp 3949 89
* 1 3946
+ 3951 112
= 1186 3952
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 3950 3957
imp 3958 89
* 2924 976
s 3960
= 169 3961
imp 3962 89
all 3963
imp 3964 89
* 1 3961
+ 3966 17
= 1015 3967
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
imp 3965 3972
imp 3973 89
* 2924 780
s 3975
= 7 3976
imp 3977 89
all 3978
imp 3979 89
* 1 3976
+ 3981 5
= 969 3982
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
imp 3980 3987
imp 3988 89
= 619 1015
imp 3990 89
all 3991
imp 3992 89
* 618 1222
s 3994
= 722 3995
imp 3996 89
all 3997
imp 3998 89
* 1 3995
+ 4000 112
= 3851 4001
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
imp 3999 4006
imp 4007 89
= 169 1164
imp 4009 89
all 4010
imp 4011 89
+ 1170 17
= 1169 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4012 4018
imp 4019 89
= 7 1181
imp 4021 89
all 4022
imp 4023 89
+ 1187 5
= 1186 4025
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
imp 4024 4030
imp 4031 89
* 1015 127
+ 5 4033
s 4034
+ 4035 1
* 1215 3851
s 4037
= 4036 4038
imp 4039 89
all 4040
imp 4041 89
v n19
* 1 4038
+ 4044 4034
= 4043 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4042 4050
imp 4051 89
* 1015 112
+ 5 4053
s 4054
+ 4055 1
= 4056 1217
imp 4057 89
all 4058
imp 4059 89
+ 1223 4054
= 1222 4061
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
imp 4060 4066
imp 4067 89
* 17 1015
s 4069
+ 4070 1
= 4071 1237
imp 4072 89
all 4073
imp 4074 89
+ 1242 4069
= 1162 4076
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 4075 4081
imp 4082 89
imp 4083 89
imp 4068 4084
imp 4085 89
imp 4086 89
imp 4052 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4032 4092
imp 4020 4093
imp 4008 4094
imp 3993 4095
all 4096
all 4097
all 4098
all 4099
= 17 3667
imp 4100 4101
imp 3989 4102
imp 3974 4103
imp 3959 4104
imp 3944 4105
imp 3692 4106
imp 3932 4107
all 4108
all 4109
* 51 1186
s 4111
= 619 4112
imp 4113 89
all 4114
imp 4115 89
* 1 4112
+ 4117 127
= 1162 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 4116 4123
imp 4124 89
= 217 2090
imp 4126 89
all 4127
imp 4128 89
+ 2095 51
= 976 4130
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
imp 4129 4135
imp 4136 89
* 3003 1186
s 4138
= 722 4139
imp 4140 89
all 4141
imp 4142 89
* 1 4139
+ 4144 112
= 1162 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
imp 4143 4150
imp 4151 89
* 3003 1015
s 4153
= 169 4154
imp 4155 89
all 4156
imp 4157 89
* 1 4154
+ 4159 17
= 1179 4160
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
imp 4158 4165
imp 4166 89
* 3003 969
s 4168
= 7 4169
imp 4170 89
all 4171
imp 4172 89
* 1 4169
+ 4174 5
= 976 4175
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
imp 4173 4180
imp 4181 89
= 619 1179
imp 4183 89
all 4184
imp 4185 89
* 618 3851
s 4187
= 722 4188
imp 4189 89
all 4190
imp 4191 89
* 1 4188
+ 4193 112
= 4043 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 4192 4199
imp 4200 89
= 169 3803
imp 4202 89
all 4203
imp 4204 89
+ 3808 17
= 1222 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 4205 4211
imp 4212 89
= 7 2184
imp 4214 89
all 4215
imp 4216 89
+ 2189 5
= 1162 4218
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 4217 4223
imp 4224 89
* 1179 127
+ 5 4226
s 4227
+ 4228 1
* 1215 4043
s 4230
= 4229 4231
imp 4232 89
all 4233
imp 4234 89
v n20
* 1 4231
+ 4237 4227
= 4236 4238
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
imp 4235 4243
imp 4244 89
* 1179 112
+ 5 4246
s 4247
+ 4248 1
= 4249 3846
imp 4250 89
all 4251
imp 4252 89
+ 3852 4247
= 3851 4254
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
imp 4253 4259
imp 4260 89
* 17 1179
s 4262
+ 4263 1
= 4264 2233
imp 4265 89
all 4266
imp 4267 89
+ 2238 4262
= 1169 4269
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
imp 4268 4274
imp 4275 89
imp 4276 89
imp 4261 4277
imp 4278 89
imp 4279 89
imp 4245 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4225 4285
imp 4213 4286
imp 4201 4287
imp 4186 4288
all 4289
all 4290
all 4291
all 4292
imp 4293 1288
imp 4182 4294
imp 4167 4295
imp 4152 4296
imp 4137 4297
imp 3740 4298
imp 4125 4299
all 4300
all 4301
all 4302
* 51 1162
s 4304
= 619 4305
imp 4306 89
all 4307
imp 4308 89
* 1 4305
+ 4310 127
= 1169 4311
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
imp 4309 4316
imp 4317 89
= 217 1072
imp 4319 89
all 4320
imp 4321 89
+ 1077 51
= 1015 4323
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
imp 4322 4328
imp 4329 89
s 969
* 4331 1162
s 4332
= 722 4333
imp 4334 89
all 4335
imp 4336 89
* 1 4333
+ 4338 112
= 1169 4339
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
imp 4337 4344
imp 4345 89
* 4331 1179
s 4347
= 169 4348
imp 4349 89
all 4350
imp 4351 89
* 1 4348
+ 4353 17
= 1186 4354
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
imp 4352 4359
imp 4360 89
* 4331 976
s 4362
= 7 4363
imp 4364 89
all 4365
imp 4366 89
* 1 4363
+ 4368 5
= 1015 4369
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 4367 4374
imp 4375 89
= 619 1186
imp 4377 89
all 4378
imp 4379 89
* 618 4043
s 4381
= 722 4382
imp 4383 89
all 4384
imp 4385 89
* 1 4382
+ 4387 112
= 4236 4388
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
imp 4386 4393
imp 4394 89
= 169 3995
imp 4396 89
all 4397
imp 4398 89
+ 4000 17
= 3851 4400
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
imp 4399 4405
imp 4406 89
= 7 1164
imp 4408 89
all 4409
imp 4410 89
+ 1170 5
= 1169 4412
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
imp 4411 4417
imp 4418 89
* 1215 4236
s 4420
= 1214 4421
imp 4422 89
all 4423
imp 4424 89
v n21
* 1 4421
+ 4427 1212
= 4426 4428
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
imp 4425 4433
imp 4434 89
= 1235 4038
imp 4436 89
all 4437
imp 4438 89
+ 4044 1233
= 4043 4440
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 4439 4445
imp 4446 89
= 1253 1217
imp 4448 89
all 4449
imp 4450 89
+ 1223 1251
= 1222 4452
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 4451 4457
imp 4458 89
imp 4459 89
imp 4447 4460
imp 4461 89
imp 4462 89
imp 4435 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4419 4468
imp 4407 4469
imp 4395 4470
imp 4380 4471
all 4472
all 4473
all 4474
all 4475
imp 4476 1288
imp 4376 4477
imp 4361 4478
imp 4346 4479
imp 4330 4480
imp 3932 4481
imp 4318 4482
all 4483
all 4484
all 4485
all 4486
* 51 1169
s 4488
= 619 4489
imp 4490 89
all 4491
imp 4492 89
* 1 4489
+ 4494 127
= 1222 4495
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
imp 4493 4500
imp 4501 89
= 289 4112
imp 4503 89
all 4504
imp 4505 89
+ 4117 0
= 1162 4507
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
imp 4506 4512
imp 4513 89
= 217 3727
imp 4515 89
all 4516
imp 4517 89
+ 3732 51
= 1179 4519
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
imp 4518 4524
imp 4525 89
* 846 1169
s 4527
= 722 4528
imp 4529 89
all 4530
imp 4531 89
* 1 4528
+ 4533 112
= 1222 4534
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
imp 4532 4539
imp 4540 89
* 846 1186
s 4542
= 169 4543
imp 4544 89
all 4545
imp 4546 89
* 1 4543
+ 4548 17
= 1162 4549
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
imp 4547 4554
imp 4555 89
* 846 1015
s 4557
= 7 4558
imp 4559 89
all 4560
imp 4561 89
* 1 4558
+ 4563 5
= 1179 4564
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
imp 4562 4569
imp 4570 89
* 618 4236
s 4572
= 722 4573
imp 4574 89
all 4575
imp 4576 89
* 1 4573
+ 4578 112
= 4426 4579
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
imp 4577 4584
imp 4585 89
= 169 4188
imp 4587 89
all 4588
imp 4589 89
+ 4193 17
= 4043 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
imp 4590 4596
imp 4597 89
= 7 3803
imp 4599 89
all 4600
imp 4601 89
+ 3808 5
= 1222 4603
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
imp 4602 4608
imp 4609 89
* 1215 4426
s 4611
= 1214 4612
imp 4613 89
all 4614
imp 4615 89
v n22
* 1 4612
+ 4618 1212
= 4617 4619
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
imp 4616 4624
imp 4625 89
= 1235 4231
imp 4627 89
all 4628
imp 4629 89
+ 4237 1233
= 4236 4631
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 4630 4636
imp 4637 89
= 1253 3846
imp 4639 89
all 4640
imp 4641 89
+ 3852 1251
= 3851 4643
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
imp 4642 4648
imp 4649 89
imp 4650 89
imp 4638 4651
imp 4652 89
imp 4653 89
imp 4626 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 4610 4659
imp 4598 4660
imp 4586 4661
imp 1161 4662
all 4663
all 4664
all 4665
all 4666
imp 4667 1288
imp 4571 4668
imp 4556 4669
imp 4541 4670
imp 4526 4671
imp 4514 4672
imp 4502 4673
all 4674
all 4675
all 4676
all 4677
all 4678
* 51 1222
s 4680
= 619 4681
imp 4682 89
all 4683
imp 4684 89
* 1 4681
+ 4686 127
= 3851 4687
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 4685 4692
imp 4693 89
= 289 4305
imp 4695 89
all 4696
imp 4697 89
+ 4310 0
= 1169 4699
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
imp 4698 4704
imp 4705 89
= 1186 1105
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
imp 1104 4711
imp 4712 89
* 846 1222
s 4714
= 722 4715
imp 4716 89
all 4717
imp 4718 89
* 1 4715
+ 4720 112
= 3851 4721
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 4719 4726
imp 4727 89
* 846 1162
s 4729
= 169 4730
imp 4731 89
all 4732
imp 4733 89
* 1 4730
+ 4735 17
= 1169 4736
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
imp 4734 4741
imp 4742 89
= 1186 1150
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 1148 4748
imp 4749 89
* 618 4426
s 4751
= 722 4752
imp 4753 89
all 4754
imp 4755 89
* 1 4752
+ 4757 112
= 4617 4758
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
imp 4756 4763
imp 4764 89
= 169 4382
imp 4766 89
all 4767
imp 4768 89
+ 4387 17
= 4236 4770
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
imp 4769 4775
imp 4776 89
= 3851 1203
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 1201 4782
imp 4783 89
* 1215 4617
s 4785
= 1214 4786
imp 4787 89
all 4788
imp 4789 89
v n23
* 1 4786
+ 4792 1212
= 4791 4793
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
imp 4790 4798
imp 4799 89
= 1235 4421
imp 4801 89
all 4802
imp 4803 89
+ 4427 1233
= 4426 4805
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 4804 4810
imp 4811 89
= 4043 1261
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
imp 1259 4817
imp 4818 89
imp 4819 89
imp 4812 4820
imp 4821 89
imp 4822 89
imp 4800 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 4784 4828
imp 4777 4829
imp 4765 4830
imp 1161 4831
all 4832
all 4833
all 4834
all 4835
imp 4836 1288
imp 4750 4837
imp 4743 4838
imp 4728 4839
imp 4713 4840
imp 4706 4841
imp 4694 4842
all 4843
all 4844
all 4845
all 4846
all 4847
all 4848
* 51 3851
s 4850
= 619 4851
imp 4852 89
all 4853
imp 4854 89
* 1 4851
+ 4856 127
= 4043 4857
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
imp 4855 4862
imp 4863 89
= 289 4489
imp 4865 89
all 4866
imp 4867 89
+ 4494 0
= 1222 4869
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
imp 4868 4874
imp 4875 89
* 846 3851
s 4877
= 722 4878
imp 4879 89
all 4880
imp 4881 89
* 1 4878
+ 4883 112
= 4043 4884
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 4882 4889
imp 4890 89
= 169 4528
imp 4892 89
all 4893
imp 4894 89
+ 4533 17
= 1222 4896
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 4895 4901
imp 4902 89
* 618 4617
s 4904
= 722 4905
imp 4906 89
all 4907
imp 4908 89
* 1 4905
+ 4910 112
= 4791 4911
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 4909 4916
imp 4917 89
= 169 4573
imp 4919 89
all 4920
imp 4921 89
+ 4578 17
= 4426 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 4922 4928
imp 4929 89
* 1215 4791
s 4931
= 1214 4932
imp 4933 89
all 4934
imp 4935 89
v n24
* 1 4932
+ 4938 1212
= 4937 4939
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
imp 4936 4944
imp 4945 89
= 1235 4612
imp 4947 89
all 4948
imp 4949 89
+ 4618 1233
= 4617 4951
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
imp 4950 4956
imp 4957 89
imp 4958 1269
imp 4959 89
imp 4960 89
imp 4946 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 1210 4966
imp 4930 4967
imp 4918 4968
imp 1161 4969
all 4970
all 4971
all 4972
all 4973
imp 4974 1288
imp 1157 4975
imp 4903 4976
imp 4891 4977
imp 1112 4978
imp 4876 4979
imp 4864 4980
all 4981
all 4982
all 4983
all 4984
all 4985
all 4986
all 4987
* 51 4043
s 4989
= 619 4990
imp 4991 89
all 4992
imp 4993 89
* 1 4990
+ 4995 127
= 4236 4996
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
imp 4994 5001
imp 5002 89
= 3851 1093
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
imp 1091 5008
imp 5009 89
* 846 4043
s 5011
= 722 5012
imp 5013 89
all 5014
imp 5015 89
* 1 5012
+ 5017 112
= 4236 5018
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 5016 5023
imp 5024 89
= 3851 1135
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
imp 1133 5030
imp 5031 89
* 618 4791
s 5033
= 722 5034
imp 5035 89
all 5036
imp 5037 89
* 1 5034
+ 5039 112
= 4937 5040
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
imp 5038 5045
imp 5046 89
= 4617 1188
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
imp 1185 5052
imp 5053 89
* 1215 4937
s 5055
= 1214 5056
imp 5057 89
all 5058
imp 5059 89
v n25
* 1 5056
+ 5062 1212
= 5061 5063
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
imp 5060 5068
imp 5069 89
= 4791 1243
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
imp 1241 5075
imp 5076 89
imp 5077 1269
imp 5078 89
imp 5079 89
imp 5070 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 1210 5085
imp 5054 5086
imp 5047 5087
imp 1161 5088
all 5089
all 5090
all 5091
all 5092
imp 5093 1288
imp 1157 5094
imp 5032 5095
imp 5025 5096
imp 1112 5097
imp 5010 5098
imp 5003 5099
all 5100
all 5101
all 5102
all 5103
all 5104
all 5105
all 5106
all 5107
* 51 4236
s 5109
= 619 5110
imp 5111 89
all 5112
imp 5113 89
* 1 5110
+ 5115 127
= 4426 5116
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
imp 5114 5121
imp 5122 89
* 846 4236
s 5124
= 722 5125
imp 5126 89
all 5127
imp 5128 89
* 1 5125
+ 5130 112
= 4426 5131
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
imp 5129 5136
imp 5137 89
* 618 4937
s 5139
= 722 5140
imp 5141 89
all 5142
imp 5143 89
* 1 5140
+ 5145 112
= 5061 5146
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 5144 5151
imp 5152 89
* 1215 5061
s 5154
= 1214 5155
imp 5156 89
all 5157
imp 5158 89
v n26
* 1 5155
+ 5161 1212
= 5160 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 5159 5167
imp 5168 89
imp 5169 1272
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 1210 5174
imp 1195 5175
imp 5153 5176
imp 1161 5177
all 5178
all 5179
all 5180
all 5181
imp 5182 1288
imp 1157 5183
imp 1142 5184
imp 5138 5185
imp 1112 5186
imp 1100 5187
imp 5123 5188
all 5189
all 5190
all 5191
all 5192
all 5193
all 5194
all 5195
all 5196
all 5197
= 4617 1078
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 1076 5203
imp 5204 89
= 4617 1120
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
imp 1118 5210
imp 5211 89
= 5160 1171
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
imp 1168 5217
imp 5218 89
v n27
= 5220 1224
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 1221 5225
imp 5226 89
imp 5227 1272
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 1210 5232
imp 1195 5233
imp 5219 5234
imp 1161 5235
all 5236
all 5237
all 5238
all 5239
imp 5240 1288
imp 1157 5241
imp 1142 5242
imp 5212 5243
imp 1112 5244
imp 1100 5245
imp 5205 5246
all 5247
all 5248
all 5249
all 5250
all 5251
all 5252
all 5253
all 5254
all 5255
all 5256
spec 1306 969 2510
spec 5257 780 5258
spec 5198 747 5259
spec 5108 576 5260
spec 4988 569 5261
spec 4849 252 5262
spec 4679 127 5263
spec 4487 112 5264
spec 4303 0 5265
spec 4110 17 5266
spec 3917 5 5267
spec 3725 1 5268
mp 2103 5269 2510
mp 2118 5270 2510
mp 2133 5271 2510
mp 2148 5272 2510
mp 2163 5273 2510
mp 2178 5274 2510
mp 2300 5275 2510
subst 3665 3667 5 3680 5276
intro 5277
intro 5278
intro 5279
intro 5280
intro 5281
intro 5282
intro 5283
gen 5284
gen 5285
gen 5286
gen 5287
gen 5288
gen 5289
gen 5290
gen 5291
gen 5292
gen 5293
gen 5294
mp 2318 3664 5295
intro 5296
imp 585 191
all 5298
imp 421 5299
all 5300
imp 964 191
= 113 112
imp 5303 89
all 5304
imp 5305 89
spec 5300 17 2510
spec 92 17 2510
mp 5306 5307 5308
spec 5302 1 5309
mp 681 5310 2510
intro 5311
* 256 569
s 5313
= 7 5314
imp 5315 89
all 5316
imp 5317 89
* 1 5314
+ 5319 5
= 576 5320
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 5318 5325
imp 5326 89
imp 5327 191
all 5328
imp 1673 5329
imp 5300 5330
all 5331
= 2 112
imp 5333 89
all 5334
imp 5335 89
= 7 921
imp 5337 89
all 5338
imp 5339 89
+ 926 5
= 569 5341
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 5340 5346
imp 5347 89
imp 5348 191
all 5349
imp 5336 5350
ind 5300
= 289 2120
imp 5353 89
all 5354
imp 5355 89
+ 2125 0
= 576 5357
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
imp 5356 5362
imp 5363 89
= 7 2120
imp 5365 89
all 5366
imp 5367 89
+ 2125 5
= 576 5369
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
imp 5368 5374
imp 5375 89
= 0 1
imp 5376 5377
imp 5364 5378
= 169 906
imp 5380 89
all 5381
imp 5382 89
+ 911 17
= 747 5384
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
imp 5383 5389
imp 5390 89
= 7 906
imp 5392 89
all 5393
imp 5394 89
+ 911 5
= 747 5396
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 5395 5401
imp 5402 89
imp 5403 104
imp 5391 5404
all 5405
= 169 987
imp 5407 89
all 5408
imp 5409 89
+ 992 17
= 780 5411
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
imp 5410 5416
imp 5417 89
imp 1000 104
imp 5418 5419
all 5420
all 5421
= 969 519
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
imp 517 5427
imp 5428 89
= 969 674
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
imp 673 5434
imp 5435 89
imp 5436 104
imp 5429 5437
all 5438
all 5439
all 5440
spec 687 252 2510
spec 5441 127 5442
spec 5422 0 5443
spec 5406 0 5444
spec 5379 1 5445
mp 1837 5446 2510
mp 5348 5447 2510
refl 0
law 5449
subst 191 0 1 5448 5450
intro 5451
gen 5452
intro 5453
mp 5351 5352 5454
* 356 576
s 5456
= 7 5457
imp 5458 89
all 5459
imp 5460 89
* 1 5457
+ 5462 5
= 747 5463
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
imp 5461 5468
imp 5469 89
imp 5470 89
all 5471
imp 789 89
all 5473
imp 5474 89
= 969 244
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 242 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
all 5485
spec 393 569 2510
spec 5486 252 5487
spec 5475 5 5488
+ 5 1767
s 5490
+ 5491 1
* 857 747
s 5493
= 5492 5494
imp 5495 89
all 5496
imp 5497 89
* 1 5494
+ 5499 5490
= 780 5500
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 5498 5505
imp 5506 89
imp 5507 89
imp 191 5508
imp 5509 89
imp 5510 89
all 5511
= 722 569
imp 5513 89
all 5514
imp 5515 89
= 619 576
imp 5517 89
all 5518
imp 5519 89
* 618 747
s 5521
= 7 5522
imp 5523 89
all 5524
imp 5525 89
* 1 5522
+ 5527 5
= 780 5528
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
imp 5526 5533
imp 5534 89
* 576 17
+ 5 5536
s 5537
+ 5538 1
* 1215 780
s 5540
= 5539 5541
imp 5542 89
all 5543
imp 5544 89
* 1 5541
+ 5546 5537
= 969 5547
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
imp 5545 5552
imp 5553 89
imp 5554 89
imp 191 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5535 5560
imp 5520 5561
* 168 780
s 5563
= 7 5564
imp 5565 89
all 5566
imp 5567 89
* 1 5564
+ 5569 5
= 969 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
imp 5568 5575
imp 5576 89
* 747 17
+ 5 5578
s 5579
+ 5580 1
* 2055 969
s 5582
= 5581 5583
imp 5584 89
all 5585
imp 5586 89
* 1 5583
+ 5588 5579
= 976 5589
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
imp 5587 5594
imp 5595 89
imp 5596 89
imp 191 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5577 5602
imp 1563 5603
all 5604
spec 5605 17 2510
spec 5562 1 5606
mp 5516 5607 2510
mp 5470 5608 2510
* 252 5
+ 1 5610
= 722 5494
imp 5612 89
all 5613
imp 5614 89
+ 5499 112
= 780 5616
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
imp 5615 5621
imp 5622 89
+ 17 1005
s 5624
+ 5625 1
= 5626 5541
imp 5627 89
all 5628
imp 5629 89
+ 5546 5624
= 969 5631
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
imp 5630 5636
imp 5637 89
= 7 5541
imp 5639 89
all 5640
imp 5641 89
+ 5546 5
= 969 5643
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
imp 5642 5648
imp 5649 89
= 5490 1
imp 5650 5651
imp 5638 5652
s 846
* 5654 969
s 5655
= 169 5656
imp 5657 89
all 5658
imp 5659 89
* 1 5656
+ 5661 17
= 976 5662
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
imp 5660 5667
imp 5668 89
= 7 5656
imp 5670 89
all 5671
imp 5672 89
+ 5661 5
= 976 5674
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 5673 5679
imp 5680 89
imp 5681 104
imp 5669 5682
all 5683
* 356 976
s 5685
= 169 5686
imp 5687 89
all 5688
imp 5689 89
* 1 5686
+ 5691 17
= 1015 5692
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 5690 5697
imp 5698 89
= 7 5686
imp 5700 89
all 5701
imp 5702 89
+ 5691 5
= 1015 5704
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
imp 5703 5709
imp 5710 89
imp 5711 104
imp 5699 5712
all 5713
all 5714
= 1179 519
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
imp 517 5720
imp 5721 89
= 1179 674
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 673 5727
imp 5728 89
imp 5729 104
imp 5722 5730
all 5731
all 5732
all 5733
spec 687 747 2510
spec 5734 576 5735
spec 5715 356 5736
spec 5684 5611 5737
spec 5653 17 5738
mp 5507 5739 2510
mp 5623 5740 2510
+ 1 1767
= 5742 0
refl 1
law 5744
subst 1994 1 0 2510 5745
+ 0 1786
= 5747 0
= 169 5522
imp 5749 89
all 5750
imp 5751 89
+ 5527 17
= 780 5753
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
imp 5752 5758
imp 5759 89
* 620 780
s 5761
= 7 5762
imp 5763 89
all 5764
imp 5765 89
* 1 5762
+ 5767 5
= 969 5768
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
imp 5766 5773
imp 5774 89
imp 5775 191
= 128 576
imp 5777 89
all 5778
imp 5779 89
= 128 618
imp 5781 89
all 5782
imp 5783 89
= 2865 620
imp 5785 89
all 5786
imp 5787 89
imp 2419 3253
imp 5788 5789
= 2912 17
imp 5791 89
all 5792
imp 5793 89
= 2912 5
imp 5795 89
all 5796
imp 5797 89
imp 108 5798
imp 5794 5799
all 5800
spec 125 112 2510
spec 5801 356 5802
spec 5790 569 5803
spec 102 112 2510
mp 5784 5804 5805
mp 5520 5806 2510
mp 5780 2510 5807
spec 5776 5 5808
mp 5760 5809 2510
refl 5
law 5811
subst 1780 5 0 5810 5812
* 569 0
+ 0 5814
= 5815 1
+ 0 0
add0 0
law 5818
= 5815 2
* 252 0
mul0 252
law 5822
+ 0 5821
refl 5824
law 5825
subst 5820 5821 0 5823 5826
subst 5816 5817 0 5819 5827
subst 5748 0 5 5813 5828
subst 5743 0 1 5746 5829
subst 191 5611 17 5741 5830
intro 5831
mp 5507 2510 2510
intro 5833
intro 5834
mp 5509 2510 5835
intro 5836
dne 5837
mp 5507 5832 5838
intro 5839
mp 191 2510 2510
intro 5841
intro 5842
mp 5509 2510 5843
intro 5844
dne 5845
mp 191 5840 5846
intro 5847
mp 5510 5848 2510
mp 1667 2510 5849
intro 5850
gen 5851
mp 5512 5609 5852
intro 5853
dne 5854
mp 1668 2510 5855
intro 5856
gen 5857
mp 5472 5489 5858
intro 5859
dne 5860
intro 5861
gen 5862
intro 5863
intro 5864
gen 5865
mp 5332 5455 5866
mp 5301 5312 5867
intro 5868
intro 5869
intro 5870
gen 5871
gen 5872
gen 5873
gen 5874
gen 5875
mp 2088 5297 5876
intro 5877
imp 2361 104
* 127 1
+ 5880 17
= 5881 5
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 1958 5886
imp 5887 89
imp 417 5888
imp 5889 89
imp 5879 5890
imp 5891 89
imp 5892 89
all 5893
* 356 569
s 5895
= 7 5896
imp 5897 89
all 5898
imp 5899 89
* 1 5896
+ 5901 5
= 576 5902
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
imp 5900 5907
imp 5908 89
imp 2360 104
* 252 1
+ 5911 17
= 5912 5
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
imp 568 5917
imp 5918 89
imp 1624 5919
imp 5920 89
imp 5910 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5909 5926
imp 1637 5927
spec 2024 5 2510
spec 5928 1 5929
mp 1958 5930 2510
mp 1971 5931 2510
mp 5889 2510 2510
intro 5933
intro 5934
mp 5891 2510 5935
intro 5936
dne 5937
mp 417 5938 2510
mp 1958 2510 2510
intro 5940
intro 5941
mp 5887 5939 5942
intro 5943
dne 5944
mp 1958 2510 5945
intro 5946
gen 5947
mp 5894 5932 5948
intro 5949
dne 5950
intro 5951
intro 5952
intro 5953
intro 5954
gen 5955
gen 5956
gen 5957
gen 5958
gen 5959
gen 5960
mp 2035 5878 5961
intro 5962
+ 5 2002
= 5964 1
+ 1 0
add0 1
law 5967
= 5964 8
mul0 0
law 5970
refl 2003
law 5972
subst 5969 2002 0 5971 5973
subst 5965 5966 1 5968 5974
gen 5975
mp 2005 5963 5976
intro 5977
= 7 482
imp 5979 89
all 5980
imp 5981 89
* 1 482
+ 5983 5
= 252 5984
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
imp 5982 5989
imp 5990 89
imp 337 5991
all 5992
= 169 238
imp 5994 89
all 5995
imp 5996 89
+ 243 17
= 127 5998
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
imp 5997 6003
imp 6004 89
= 169 951
imp 6006 89
all 6007
imp 6008 89
+ 956 17
= 569 6010
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
imp 6009 6015
imp 6016 89
imp 964 104
imp 6017 6018
all 6019
= 169 5896
imp 6021 89
all 6022
imp 6023 89
+ 5901 17
= 576 6025
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 6024 6030
imp 6031 89
imp 5909 104
imp 6032 6033
all 6034
all 6035
= 747 519
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
imp 517 6041
imp 6042 89
= 747 674
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 673 6048
imp 6049 89
imp 6050 104
imp 6043 6051
all 6052
all 6053
all 6054
spec 687 112 2510
spec 6055 17 6056
spec 6036 5 6057
spec 6020 1 6058
spec 683 5 6059
mp 251 6060 2510
= 25 17
imp 6062 89
all 6063
imp 6064 89
spec 5992 5 2510
spec 92 5 2510
mp 6065 6066 6067
mp 6005 6061 6068
intro 6069
s 6
+ 6071 1
* 6071 127
s 6073
= 6072 6074
imp 6075 89
all 6076
imp 6077 89
* 1 6074
+ 6079 6
= 252 6080
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 6078 6085
imp 6086 89
imp 480 6087
imp 5992 6088
all 6089
= 2 17
imp 6091 89
all 6092
imp 6093 89
imp 6094 1954
ind 5992
intro 2510
mp 6095 6096 6097
= 7 1976
imp 6099 89
all 6100
imp 6101 89
+ 1981 5
= 569 6103
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
imp 6102 6108
imp 6109 89
+ 51 55
= 1972 1
= 1 6
= 6 1
+ 1 51
spec 15 1 2510
spec 14 51 6116
+ 5 51
= 1 6118
= 6118 1
s 5966
s 3671
= 6122 193
refl 6121
law 6124
subst 6123 5966 1 5968 6125
addS 1 0
law 6127
subst 6120 6121 193 6126 6128
refl 6115
law 6130
subst 6119 6115 193 6129 6131
subst 6114 6115 289 6117 6132
refl 193
law 6134
subst 6113 193 289 6133 6135
= 1972 289
spec 56 1 2510
refl 6111
law 6139
subst 6137 55 1 6138 6140
subst 6112 289 193 6136 6141
= 1974 5314
imp 6143 89
all 6144
imp 6145 89
+ 5319 1972
= 576 6147
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
imp 6146 6152
imp 6153 89
imp 585 6154
imp 568 6155
all 6156
spec 6157 1 2510
spec 1991 1 6158
mp 480 6159 2510
= 25 168
imp 6161 89
all 6162
imp 6163 89
imp 186 108
imp 6164 6165
spec 125 1 2510
spec 124 193 6167
spec 6166 17 6168
spec 102 1 2510
mp 102 6169 6170
mp 480 6171 2510
mp 337 2510 6172
mp 5991 6160 6173
subst 6110 6111 193 6142 6174
intro 6175
intro 6176
gen 6177
mp 6090 6098 6178
mp 5993 6070 6179
intro 6180
intro 6181
intro 6182
gen 6183
gen 6184
gen 6185
gen 6186
mp 2001 5978 6187
intro 6188
= 8 252
imp 6190 89
all 6191
imp 6192 89
imp 985 5419
all 6194
all 6195
imp 6193 6196
all 6197
= 722 2150
imp 6199 89
all 6200
imp 6201 89
+ 2155 112
= 780 6203
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
imp 6202 6208
imp 6209 89
imp 2178 1655
imp 6210 6211
imp 1157 104
imp 1142 6213
all 6214
= 128 127
imp 6216 89
all 6217
imp 6218 89
spec 6197 112 2510
spec 92 112 2510
mp 6219 6220 6221
spec 6215 5 6222
spec 6212 1 6223
mp 949 6224 2510
mp 964 6225 2510
intro 6226
= 169 5583
imp 6228 89
all 6229
imp 6230 89
+ 5588 17
= 976 6232
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
imp 6231 6237
imp 6238 89
* 2055 747
s 6240
= 7 6241
imp 6242 89
all 6243
imp 6244 89
* 1 6241
+ 6246 5
= 780 6247
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
imp 6245 6252
imp 6253 89
imp 6254 104
imp 6239 6255
all 6256
all 6257
imp 1647 6258
imp 6197 6259
all 6260
= 2 127
imp 6262 89
all 6263
imp 6264 89
= 169 1087
imp 6266 89
all 6267
imp 6268 89
+ 1092 17
= 969 6270
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
imp 6269 6275
imp 6276 89
imp 6277 5404
all 6278
all 6279
imp 6265 6280
ind 6197
= 169 2105
imp 6283 89
all 6284
imp 6285 89
+ 2110 17
= 780 6287
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
imp 6286 6292
imp 6293 89
= 7 2105
imp 6295 89
all 6296
imp 6297 89
+ 2110 5
= 780 6299
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
imp 6298 6304
imp 6305 89
imp 6306 104
imp 6294 6307
= 7 1087
imp 6309 89
all 6310
imp 6311 89
+ 1092 5
= 969 6313
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
imp 6312 6318
imp 6319 89
imp 6320 104
imp 6277 6321
all 6322
= 7 971
imp 6324 89
all 6325
imp 6326 89
+ 977 5
= 976 6328
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
imp 6327 6333
imp 6334 89
imp 6335 104
imp 985 6336
all 6337
all 6338
= 1015 519
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
imp 517 6344
imp 6345 89
= 1015 674
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
imp 673 6351
imp 6352 89
imp 6353 104
imp 6346 6354
all 6355
all 6356
all 6357
spec 687 576 2510
spec 6358 569 6359
spec 6339 0 6360
spec 6323 1 6361
spec 6308 0 6362
mp 5403 6363 2510
mp 919 6364 2510
subst 1994 1 0 6365 5745
= 722 2090
imp 6367 89
all 6368
imp 6369 89
+ 2095 112
= 976 6371
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 6370 6376
imp 6377 89
= 7 2090
imp 6379 89
all 6380
imp 6381 89
+ 2095 5
= 976 6383
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
imp 6382 6388
imp 6389 89
imp 6390 1655
imp 6378 6391
= 169 1072
imp 6393 89
all 6394
imp 6395 89
+ 1077 17
= 1015 6397
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
imp 6396 6402
imp 6403 89
= 7 1072
imp 6405 89
all 6406
imp 6407 89
+ 1077 5
= 1015 6409
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
imp 6408 6414
imp 6415 89
imp 6416 104
imp 6404 6417
all 6418
* 356 1015
s 6420
= 169 6421
imp 6422 89
all 6423
imp 6424 89
* 1 6421
+ 6426 17
= 1179 6427
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
imp 6425 6432
imp 6433 89
= 7 6421
imp 6435 89
all 6436
imp 6437 89
+ 6426 5
= 1179 6439
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
imp 6438 6444
imp 6445 89
imp 6446 104
imp 6434 6447
all 6448
all 6449
= 1186 519
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
imp 517 6455
imp 6456 89
= 1186 674
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
imp 673 6462
imp 6463 89
imp 6464 104
imp 6457 6465
all 6466
all 6467
all 6468
spec 687 780 2510
spec 6469 747 6470
spec 6450 0 6471
spec 6419 5 6472
spec 6392 0 6473
mp 6277 6474 2510
mp 1100 6475 2510
subst 1655 0 1 6366 6476
intro 6477
intro 6478
gen 6479
gen 6480
intro 6481
mp 6281 6282 6482
imp 1210 89
all 6484
* 168 1015
s 6486
= 7 6487
imp 6488 89
all 6489
imp 6490 89
* 1 6487
+ 6492 5
= 1179 6493
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 6491 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
= 1186 244
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
imp 242 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
all 6513
spec 393 969 2510
spec 6514 780 6515
spec 6503 17 6516
= 7 2135
imp 6518 89
all 6519
imp 6520 89
+ 2140 5
= 976 6522
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
imp 6521 6527
imp 6528 89
imp 6529 89
all 6530
* 168 976
s 6532
= 7 6533
imp 6534 89
all 6535
imp 6536 89
* 1 6533
+ 6538 5
= 1015 6539
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
imp 6537 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
= 1179 244
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
imp 242 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
all 6559
spec 393 780 2510
spec 6560 747 6561
spec 6549 112 6562
= 112 17
= 780 0
imp 6565 1667
= 7 976
imp 6567 89
all 6568
imp 6569 89
+ 1232 1
= 6571 5
imp 6572 89
imp 6570 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 3054 6578
imp 6579 89
imp 6566 6580
imp 6581 89
imp 6565 104
* 969 1
+ 6584 17
= 6585 5
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
imp 2920 6590
imp 6591 89
imp 3054 6592
imp 6593 89
imp 6583 6594
imp 6595 89
+ 17 1211
s 6597
+ 6598 1
s 2525
* 6600 1186
s 6601
= 6599 6602
imp 6603 89
all 6604
imp 6605 89
* 1 6602
+ 6607 6597
= 1162 6608
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
imp 6606 6613
imp 6614 89
* 6600 1015
s 6616
= 7 6617
imp 6618 89
all 6619
imp 6620 89
* 1 6617
+ 6622 5
= 1179 6623
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
imp 6621 6628
imp 6629 89
imp 6630 89
imp 6615 6631
imp 6632 89
imp 6633 89
imp 6596 6634
imp 6635 89
imp 6636 89
imp 6582 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
all 6643
* 620 1015
s 6645
= 169 6646
imp 6647 89
all 6648
imp 6649 89
* 1 6646
+ 6651 17
= 1179 6652
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
imp 6650 6657
imp 6658 89
= 1754 780
imp 6660 89
all 6661
imp 6662 89
= 2687 969
imp 6664 89
all 6665
imp 6666 89
* 846 1179
s 6668
= 722 6669
imp 6670 89
all 6671
imp 6672 89
* 1 6669
+ 6674 112
= 1186 6675
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
imp 6673 6680
imp 6681 89
= 7 1114
imp 6683 89
all 6684
imp 6685 89
+ 1119 5
= 1015 6687
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
imp 6686 6692
imp 6693 89
= 969 0
imp 6695 1667
= 7 1015
imp 6697 89
all 6698
imp 6699 89
+ 3861 1
= 6701 5
imp 6702 89
imp 6700 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
imp 3389 6708
imp 6709 89
imp 6696 6710
imp 6711 89
imp 6695 104
* 976 1
+ 6714 17
= 6715 5
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 2983 6720
imp 6721 89
imp 3389 6722
imp 6723 89
imp 6713 6724
imp 6725 89
* 976 252
+ 17 6727
s 6728
+ 6729 1
s 2924
* 6731 1162
s 6732
= 6730 6733
imp 6734 89
all 6735
imp 6736 89
* 1 6733
+ 6738 6728
= 1169 6739
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 6737 6744
imp 6745 89
* 6731 1179
s 6747
= 7 6748
imp 6749 89
all 6750
imp 6751 89
* 1 6748
+ 6753 5
= 1186 6754
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
imp 6752 6759
imp 6760 89
imp 6761 89
imp 6746 6762
imp 6763 89
imp 6764 89
imp 6726 6765
imp 6766 89
imp 6767 89
imp 6712 6768
imp 6769 89
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 6694 6776
imp 6682 6777
imp 6667 6778
= 2698 976
imp 6780 89
all 6781
imp 6782 89
* 2525 1186
s 6784
= 169 6785
imp 6786 89
all 6787
imp 6788 89
* 1 6785
+ 6790 17
= 1162 6791
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 6789 6796
imp 6797 89
= 7 3754
imp 6799 89
all 6800
imp 6801 89
+ 3759 5
= 1179 6803
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
imp 6802 6808
imp 6809 89
= 976 0
imp 6811 1667
= 289 1015
imp 6813 89
all 6814
imp 6815 89
= 7 1179
imp 6817 89
all 6818
imp 6819 89
+ 4053 1
= 6821 5
imp 6822 89
imp 6820 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6816 6828
imp 6829 89
imp 6812 6830
imp 6831 89
imp 6811 104
= 169 1015
imp 6834 89
all 6835
imp 6836 89
* 1015 1
+ 6838 17
= 6839 5
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 6837 6844
imp 6845 89
imp 6816 6846
imp 6847 89
imp 6833 6848
imp 6849 89
+ 17 4033
s 6851
+ 6852 1
s 3003
* 6854 1169
s 6855
= 6853 6856
imp 6857 89
all 6858
imp 6859 89
* 1 6856
+ 6861 6851
= 1222 6862
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 6860 6867
imp 6868 89
* 6854 1186
s 6870
= 7 6871
imp 6872 89
all 6873
imp 6874 89
* 1 6871
+ 6876 5
= 1162 6877
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 6875 6882
imp 6883 89
imp 6884 89
imp 6869 6885
imp 6886 89
imp 6887 89
imp 6850 6888
imp 6889 89
imp 6890 89
imp 6832 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 6810 6899
imp 6798 6900
imp 6783 6901
all 6902
= 722 1015
imp 6904 89
all 6905
imp 6906 89
* 356 1162
s 6908
= 169 6909
imp 6910 89
all 6911
imp 6912 89
* 1 6909
+ 6914 17
= 1169 6915
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
imp 6913 6920
imp 6921 89
* 356 1179
s 6923
= 7 6924
imp 6925 89
all 6926
imp 6927 89
* 1 6924
+ 6929 5
= 1186 6930
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
imp 6928 6935
imp 6936 89
= 1015 0
imp 6938 1667
= 289 1179
imp 6940 89
all 6941
imp 6942 89
= 7 1186
imp 6944 89
all 6945
imp 6946 89
+ 4246 1
= 6948 5
imp 6949 89
imp 6947 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 6943 6955
imp 6956 89
imp 6939 6957
imp 6958 89
imp 6938 104
= 169 1179
imp 6961 89
all 6962
imp 6963 89
* 1179 1
+ 6965 17
= 6966 5
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
imp 6964 6971
imp 6972 89
imp 6943 6973
imp 6974 89
imp 6960 6975
imp 6976 89
+ 17 4226
s 6978
+ 6979 1
= 6980 3846
imp 6981 89
all 6982
imp 6983 89
+ 3852 6978
= 3851 6985
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
imp 6984 6990
imp 6991 89
= 7 2233
imp 6993 89
all 6994
imp 6995 89
+ 2238 5
= 1169 6997
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
imp 6996 7002
imp 7003 89
imp 7004 89
imp 6992 7005
imp 7006 89
imp 7007 89
imp 6977 7008
imp 7009 89
imp 7010 89
imp 6959 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 6937 7019
imp 6922 7020
imp 6907 7021
all 7022
all 7023
spec 7024 127 2510
spec 6903 5 7025
spec 6779 1 7026
mp 6663 7027 2510
mp 6659 7028 2510
mp 6529 7029 2510
= 127 112
= 252 127
= 569 1
= 6597 1
* 780 17
+ 5 7035
+ 17 1232
= 7037 1
+ 7035 5
+ 1232 17
= 7040 1
= 1754 6617
imp 7042 89
all 7043
imp 7044 89
+ 6622 252
= 1179 7046
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
imp 7045 7051
imp 7052 89
= 169 6748
imp 7054 89
all 7055
imp 7056 89
+ 6753 17
= 1186 7058
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
imp 7057 7063
imp 7064 89
imp 6761 104
imp 7065 7066
= 169 6871
imp 7068 89
all 7069
imp 7070 89
+ 6876 17
= 1162 7072
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
imp 7071 7077
imp 7078 89
imp 6884 104
imp 7079 7080
all 7081
= 7 6909
imp 7083 89
all 7084
imp 7085 89
+ 6914 5
= 1169 7087
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
imp 7086 7092
imp 7093 89
imp 7094 104
imp 6922 7095
all 7096
all 7097
= 1222 519
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
imp 517 7103
imp 7104 89
= 1222 674
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 673 7110
imp 7111 89
imp 7112 104
imp 7105 7113
all 7114
all 7115
all 7116
spec 687 1015 2510
spec 7117 976 7118
spec 7098 846 7119
spec 7082 1 7120
spec 7067 127 7121
mp 6630 7122 2510
mp 7053 7123 2510
imp 6695 2361
+ 3841 1
= 7126 17
imp 7127 89
imp 6700 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 3389 7133
imp 7134 89
imp 7125 7135
imp 7136 89
imp 6695 1994
+ 6714 5
= 7139 17
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 6570 7144
imp 7145 89
imp 3389 7146
imp 7147 89
imp 7138 7148
imp 7149 89
imp 7150 6572
imp 7137 7151
imp 6811 1668
* 1015 17
+ 7154 1
= 7155 112
imp 7156 89
imp 6820 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
imp 6816 7162
imp 7163 89
imp 7153 7164
imp 7165 89
imp 6811 1780
+ 6838 5
= 7168 112
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
imp 6700 7173
imp 7174 89
imp 6816 7175
imp 7176 89
imp 7167 7177
imp 7178 89
* 976 5
+ 7180 1
= 7181 17
imp 7179 7182
imp 7166 7183
all 7184
spec 1824 1 2510
spec 1823 780 7186
spec 7185 17 7187
spec 7152 5 7188
mp 6582 7189 2510
mp 6596 7190 2510
subst 7041 1 127 7124 7191
+ 5 2266
= 1 7040
+ 2266 5
* 112 969
+ 7196 1
+ 1 7196
= 7197 7198
spec 15 2266 2510
spec 7199 5 7200
= 7040 42
* 1 969
= 6584 7203
spec 66 780 2510
spec 7204 17 7205
refl 7039
law 7207
subst 7202 7035 2266 7206 7208
subst 7041 7195 7193 7201 7209
subst 7194 7039 7193 7210 7208
= 7037 25
refl 7036
law 7213
subst 7212 7035 2266 7206 7214
subst 7038 7193 7039 7211 7215
subst 7038 7039 127 7192 7216
+ 17 6584
= 7218 7037
= 722 3754
imp 7220 89
all 7221
imp 7222 89
+ 3759 112
= 1179 7224
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
imp 7223 7229
imp 7230 89
= 619 6785
imp 7232 89
all 7233
imp 7234 89
+ 6790 127
= 1162 7236
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 7235 7241
imp 7242 89
* 2924 1162
s 7244
= 1754 7245
imp 7246 89
all 7247
imp 7248 89
* 1 7245
+ 7250 252
= 1169 7251
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
imp 7249 7256
imp 7257 89
= 7 3946
imp 7259 89
all 7260
imp 7261 89
+ 3951 5
= 1186 7263
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
imp 7262 7268
imp 7269 89
= 127 1
imp 7270 7271
imp 7258 7272
* 3003 1169
s 7274
= 169 7275
imp 7276 89
all 7277
imp 7278 89
* 1 7275
+ 7280 17
= 1222 7281
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
imp 7279 7286
imp 7287 89
= 7 4139
imp 7289 89
all 7290
imp 7291 89
+ 4144 5
= 1162 7293
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
imp 7292 7298
imp 7299 89
imp 7300 104
imp 7288 7301
all 7302
= 2975 976
imp 7304 89
all 7305
imp 7306 89
= 2975 2525
imp 7308 89
all 7309
imp 7310 89
+ 747 1
= 7312 2924
imp 7313 89
all 7314
imp 7315 89
= 7312 5
imp 7317 89
all 7318
imp 7319 89
imp 3232 7320
imp 7316 7321
+ 780 1
= 7323 17
imp 7324 89
all 7325
imp 7326 89
= 7323 5
imp 7328 89
all 7329
imp 7330 89
imp 108 7331
imp 7327 7332
all 7333
spec 125 569 2510
spec 7334 846 7335
spec 7322 969 7336
spec 102 569 2510
mp 7311 7337 7338
mp 6783 7339 2510
mp 7307 2510 7340
spec 7303 112 7341
spec 7273 17 7342
mp 7243 7343 2510
mp 7231 7344 2510
refl 112
law 7346
subst 1799 112 17 7345 7347
subst 7219 17 112 7348 7214
subst 7034 7036 127 7217 7349
= 2687 6602
imp 7351 89
all 7352
imp 7353 89
+ 6607 569
= 1162 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 7354 7360
imp 7361 89
= 2698 6733
imp 7363 89
all 7364
imp 7365 89
+ 6738 576
= 1169 7367
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
imp 7366 7372
imp 7373 89
= 7 6733
imp 7375 89
all 7376
imp 7377 89
+ 6738 5
= 1169 7379
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
imp 7378 7384
imp 7385 89
imp 7386 7033
imp 7374 7387
= 169 6856
imp 7389 89
all 7390
imp 7391 89
+ 6861 17
= 1222 7393
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
imp 7392 7398
imp 7399 89
= 7 6856
imp 7401 89
all 7402
imp 7403 89
+ 6861 5
= 1222 7405
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
imp 7404 7410
imp 7411 89
imp 7412 104
imp 7400 7413
all 7414
* 356 1222
s 7416
= 169 7417
imp 7418 89
all 7419
imp 7420 89
* 1 7417
+ 7422 17
= 3851 7423
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
imp 7421 7428
imp 7429 89
= 7 7417
imp 7431 89
all 7432
imp 7433 89
+ 7422 5
= 3851 7435
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
imp 7434 7440
imp 7441 89
imp 7442 104
imp 7430 7443
all 7444
all 7445
= 4043 519
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
imp 517 7451
imp 7452 89
= 4043 674
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
imp 673 7458
imp 7459 89
imp 7460 104
imp 7453 7461
all 7462
all 7463
all 7464
spec 687 1186 2510
spec 7465 1179 7466
spec 7446 846 7467
spec 7415 252 7468
spec 7388 2248 7469
mp 7362 7470 2510
mp 6615 7471 2510
subst 7033 2248 127 7350 7472
intro 7473
mp 6630 2510 2510
intro 7475
intro 7476
mp 6632 2510 7477
intro 7478
dne 7479
mp 6630 7474 7480
intro 7481
mp 6615 2510 2510
intro 7483
intro 7484
mp 6632 2510 7485
intro 7486
dne 7487
mp 6615 7482 7488
intro 7489
mp 6633 2510 2510
intro 7491
intro 7492
mp 6635 2510 7493
intro 7494
dne 7495
mp 6633 7490 7496
intro 7497
mp 6596 2510 2510
intro 7499
intro 7500
mp 6635 2510 7501
intro 7502
dne 7503
mp 6596 7498 7504
intro 7505
mp 6636 2510 2510
intro 7507
intro 7508
mp 6638 2510 7509
intro 7510
dne 7511
mp 6636 7506 7512
intro 7513
mp 6582 2510 2510
intro 7515
intro 7516
mp 6638 2510 7517
intro 7518
dne 7519
mp 6582 7514 7520
intro 7521
mp 6639 7522 2510
mp 7032 2510 7523
intro 7524
gen 7525
mp 6641 2510 7526
intro 7527
dne 7528
mp 7031 2510 7529
intro 7530
gen 7531
mp 6644 7030 7532
intro 7533
dne 7534
mp 6564 2510 7535
intro 7536
gen 7537
mp 6531 6563 7538
intro 7539
dne 7540
mp 37 2510 7541
intro 7542
gen 7543
mp 6485 6517 7544
intro 7545
dne 7546
intro 7547
intro 7548
gen 7549
gen 7550
intro 7551
intro 7552
gen 7553
mp 6261 6483 7554
mp 6198 6227 7555
intro 7556
intro 7557
intro 7558
intro 7559
intro 7560
gen 7561
gen 7562
gen 7563
gen 7564
gen 7565
gen 7566
gen 7567
gen 7568
mp 1939 6189 7569
intro 7570
imp 1667 89
+ 1638 1
= 7573 252
imp 7574 89
imp 1647 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
imp 417 7580
imp 7581 89
imp 2362 7582
imp 7583 89
imp 2361 1799
+ 5880 5
= 7586 252
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 1673 7591
imp 7592 89
imp 417 7593
imp 7594 89
imp 7585 7595
imp 7596 89
imp 7597 1678
imp 7584 7598
imp 417 7599
imp 2360 1668
+ 2051 1
= 7602 569
imp 7603 89
imp 1785 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
imp 1624 7609
imp 7610 89
imp 7601 7611
imp 7612 89
imp 2360 3587
+ 5911 5
= 7615 569
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
imp 1647 7620
imp 7621 89
imp 1624 7622
imp 7623 89
imp 7614 7624
imp 7625 89
imp 7626 1653
imp 7613 7627
imp 1624 7628
all 7629
= 1674 576
imp 7631 89
imp 1673 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
imp 550 7637
imp 7638 89
imp 1669 7639
imp 7640 89
= 1 569
imp 1667 7642
= 1731 576
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
imp 480 7648
imp 7649 89
imp 550 7650
imp 7651 89
imp 7643 7652
imp 7653 89
= 1705 569
imp 7655 89
imp 480 7656
imp 7657 89
imp 7654 7658
imp 7641 7659
imp 550 7660
all 7661
all 7662
spec 1818 112 2510
spec 7663 17 7664
spec 7630 5 7665
spec 7600 1 7666
= 0 17
imp 7668 89
imp 5377 89
imp 7670 302
imp 97 7671
spec 210 0 2510
spec 7672 17 7673
spec 97 17 2510
mp 5336 7674 7675
subst 191 0 17 2510 5450
mp 1667 2510 7677
intro 7678
mp 7669 7676 7679
mp 550 7667 7680
mp 1685 7681 2510
mp 1742 7682 2510
mp 1706 2510 2510
intro 7684
intro 7685
mp 1708 7683 7686
intro 7687
dne 7688
mp 1706 2510 7689
intro 7690
= 502 1
mp 1730 2510 2510
intro 7693
intro 7694
mp 1741 2510 7695
intro 7696
dne 7697
mp 1667 7698 2510
spec 3 1 2510
= 502 13
= 406 1
* 0 5
spec 49 5 2510
= 406 2563
refl 69
law 7706
subst 7705 17 0 2510 7707
subst 7702 7703 0 7704 7708
refl 1705
law 7710
subst 7701 69 0 7709 7711
subst 7692 2 1 7700 7712
subst 7692 1 112 7699 7713
mp 1706 2510 7714
intro 7715
mp 7572 7691 7716
intro 7717
dne 7718
intro 7719
intro 7720
gen 7721
gen 7722
gen 7723
gen 7724
mp 1825 7571 7725
intro 7726
mp 1682 2510 2510
intro 7728
intro 7729
mp 1684 2510 7730
intro 7731
dne 7732
mp 550 7733 2510
= 502 127
imp 7735 89
imp 1958 7736
imp 7737 89
= 5881 252
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
imp 1958 7743
imp 7744 89
imp 1637 7740
imp 7746 89
* 252 127
+ 7748 1
= 7749 569
imp 7750 89
imp 1785 7751
imp 7752 89
= 5 17
imp 7754 89
imp 3665 7755
+ 1638 5
= 7757 252
imp 7758 89
imp 568 7759
imp 7760 89
+ 7748 17
= 7762 569
imp 7763 89
imp 5516 7764
imp 7765 89
+ 5610 1
= 7767 569
imp 7768 89
imp 1785 7769
imp 7770 89
= 127 5
imp 7772 1656
imp 7773 89
imp 7771 7774
imp 7766 7775
* 569 252
+ 7777 112
= 7778 576
imp 7779 89
imp 5520 7780
imp 7781 89
* 569 5
+ 7783 1
= 7784 576
imp 7785 89
imp 1004 7786
imp 7787 89
= 252 5
imp 3665 89
imp 7789 7790
imp 7791 89
imp 7788 7792
imp 7782 7793
all 7794
= 722 747
imp 7796 89
all 7797
imp 7798 89
* 576 569
+ 7800 17
= 7801 747
imp 7802 89
imp 7799 7803
imp 7804 89
= 7 747
imp 7806 89
all 7807
imp 7808 89
* 576 5
+ 7810 1
= 7811 747
imp 7812 89
imp 7809 7813
imp 7814 89
= 569 5
imp 7816 1656
imp 7817 89
imp 7815 7818
imp 7805 7819
all 7820
all 7821
= 722 780
imp 7823 89
all 7824
imp 7825 89
+ 1848 17
= 7827 780
imp 7828 89
imp 7826 7829
imp 7830 89
* 747 5
+ 7832 1
= 7833 780
imp 7834 89
imp 1847 7835
imp 7836 89
imp 7837 1658
imp 7831 7838
all 7839
all 7840
all 7841
= 1639 969
imp 7843 89
imp 1637 7844
imp 7845 89
= 1649 969
imp 7847 89
imp 1647 7848
imp 7849 89
imp 7850 1658
imp 7846 7851
all 7852
all 7853
all 7854
all 7855
spec 1665 252 2510
spec 7856 127 7857
spec 7842 112 7858
spec 7822 5 7859
spec 7795 1 7860
spec 7776 17 7861
mp 7761 7862 2510
mp 7747 7863 2510
mp 7754 2510 2510
intro 7865
intro 7866
mp 7756 7864 7867
intro 7868
dne 7869
subst 7753 5 17 7870 2510
intro 7871
mp 1637 2510 2510
mp 7739 7873 2510
intro 7874
mp 7747 7872 7875
mp 1643 2510 7876
intro 7877
gen 7878
mp 7741 2510 7879
intro 7880
dne 7881
intro 7882
mp 7742 2510 2510
intro 7884
intro 7885
mp 7744 2510 7886
intro 7887
dne 7888
mp 7742 7883 7889
intro 7890
mp 7744 2510 5942
intro 7892
dne 7893
mp 1958 7891 7894
intro 7895
= 5 127
imp 2361 7897
imp 417 7745
imp 7899 89
imp 7898 7900
mp 7899 2510 2510
intro 7902
intro 7903
mp 7901 2510 7904
intro 7905
dne 7906
mp 417 7907 2510
mp 7745 7896 7908
intro 7909
mp 1675 2510 2510
intro 7911
intro 7912
mp 1677 2510 7913
intro 7914
dne 7915
mp 1675 7910 7916
intro 7917
mp 1673 2510 2510
intro 7919
intro 7920
mp 1677 2510 7921
intro 7922
dne 7923
mp 1673 7918 7924
intro 7925
mp 1678 7926 2510
mp 7738 2510 7927
intro 7928
gen 7929
mp 1680 7734 7930
intro 7931
dne 7932
intro 7933
intro 7934
intro 7935
gen 7936
gen 7937
gen 7938
gen 7939
mp 1819 7727 7940
intro 7941
imp 1761 2361
* 569 127
+ 7944 1
= 7945 112
imp 7946 89
imp 1004 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
imp 1766 7952
imp 7953 89
imp 7943 7954
imp 7955 89
imp 3544 1667
+ 1005 1
= 7958 127
imp 7959 89
imp 7809 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
imp 2864 7965
imp 7966 89
imp 7957 7967
imp 7968 89
imp 3544 191
= 7811 127
imp 7971 89
imp 7809 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
imp 2864 7977
imp 7978 89
imp 7970 7979
imp 7980 89
imp 7981 1655
imp 7969 7982
imp 1838 1668
+ 5578 1
= 7985 252
imp 7986 89
imp 1847 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 1843 7992
imp 7993 89
imp 7984 7994
imp 7995 89
imp 1838 191
= 7833 252
imp 7998 89
imp 1847 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
imp 1843 8004
imp 8005 89
imp 7997 8006
imp 8007 89
imp 8008 104
imp 7996 8009
all 8010
= 1674 569
imp 8012 89
imp 1673 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
imp 550 8018
imp 8019 89
imp 1669 8020
imp 8021 89
= 1687 569
imp 8023 89
imp 1673 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
imp 550 8029
imp 8030 89
imp 1686 8031
imp 8032 89
imp 8033 104
imp 8022 8034
all 8035
all 8036
spec 1703 17 2510
spec 8037 252 8038
spec 8011 5 8039
spec 7983 112 8040
mp 1779 8041 2510
+ 1521 127
= 8043 17
imp 8044 89
imp 1758 8045
imp 8046 89
imp 3544 2360
* 576 252
+ 8049 1
= 8050 127
imp 8051 89
imp 7809 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 2864 8057
imp 8058 89
imp 8048 8059
imp 8060 89
imp 7949 8061
imp 7974 7996
all 8063
= 1705 252
imp 8065 89
imp 480 8066
imp 8067 89
imp 8068 8022
all 8069
all 8070
spec 1713 17 2510
spec 8071 252 8072
spec 8064 112 8073
spec 8062 127 8074
mp 1758 2510 2510
+ 7944 252
= 8077 1
+ 854 127
+ 252 7944
= 1 8080
= 8080 1
+ 127 854
+ 1 252
= 2865 8084
spec 15 127 2510
spec 8085 854 8086
= 8080 2865
* 1 569
= 1786 8089
spec 66 252 2510
spec 8090 112 8091
refl 1759
law 8093
subst 8088 1521 854 8092 8094
subst 8082 8083 8079 8087 8095
subst 8081 1759 8079 8096 8094
= 8077 8084
refl 8043
law 8099
subst 8098 1521 854 8092 8100
subst 8078 8079 1759 8097 8101
subst 8078 1759 17 2510 8102
mp 8044 8076 8103
intro 8104
mp 8047 8075 8105
mp 7956 8042 8106
mp 1715 2510 8107
= 127 17
imp 1761 8109
+ 1786 252
= 8111 112
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
imp 1758 8116
imp 8117 89
imp 1766 8118
imp 8119 89
imp 8110 8120
imp 8121 89
imp 3544 1715
* 576 1
+ 8124 17
= 8125 127
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
imp 1395 8130
imp 8131 89
imp 2864 8132
imp 8133 89
imp 8123 8134
imp 8135 89
imp 3544 1729
+ 8124 5
= 8138 127
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 1004 8143
imp 8144 89
imp 2864 8145
imp 8146 89
imp 8137 8147
imp 8148 89
imp 8149 104
imp 8136 8150
imp 1838 7897
= 1863 252
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
imp 1563 8157
imp 8158 89
imp 1843 8159
imp 8160 89
imp 8152 8161
imp 8162 89
imp 1838 1799
+ 1862 5
= 8165 252
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
imp 7809 8170
imp 8171 89
imp 1843 8172
imp 8173 89
imp 8164 8174
imp 8175 89
imp 8176 104
imp 8163 8177
all 8178
= 5 252
imp 1667 8180
= 1717 569
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
imp 797 8186
imp 8187 89
imp 550 8188
imp 8189 89
imp 8181 8190
imp 8191 89
imp 1667 3587
= 1731 569
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
imp 480 8198
imp 8199 89
imp 550 8200
imp 8201 89
imp 8193 8202
imp 8203 89
imp 8204 104
imp 8192 8205
all 8206
all 8207
spec 1747 17 2510
spec 8208 252 8209
spec 8179 1 8210
spec 8151 127 8211
mp 1798 8212 2510
imp 7949 8149
imp 7974 8176
all 8215
imp 8068 8204
all 8217
all 8218
spec 1752 17 2510
spec 8219 252 8220
spec 8216 112 8221
spec 8214 127 8222
mp 8047 8223 8105
mp 8122 8213 8224
mp 1799 8108 8225
intro 8226
intro 8227
intro 8228
intro 8229
intro 8230
gen 8231
gen 8232
gen 8233
gen 8234
gen 8235
gen 8236
mp 1812 7942 8237
intro 8238
imp 302 7670
spec 189 0 2510
spec 8240 17 8241
= 289 168
imp 8243 89
all 8244
imp 8245 89
imp 186 302
imp 8246 8247
spec 3119 193 3120
spec 8248 17 8249
imp 97 293
spec 175 0 2510
spec 8251 1 8252
spec 97 1 2510
mp 97 8253 8254
mp 293 8250 8255
mp 480 2510 2510
intro 8257
intro 8258
mp 1708 2510 8259
intro 8260
dne 8261
mp 480 8256 8262
mp 550 8242 8263
subst 1729 17 0 2510 3620
mp 7668 8264 8265
intro 8266
dne 8267
intro 8268
mp 1730 2510 8269
mp 480 2510 8262
spec 1733 5 2510
mp 1708 2510 7686
intro 8273
dne 8274
mp 1706 8272 8275
intro 8276
mp 1735 8271 8277
intro 8278
intro 8279
mp 1739 8270 8280
intro 8281
intro 8282
gen 8283
gen 8284
gen 8285
gen 8286
mp 1753 8239 8287
intro 8288
= 722 127
imp 8290 89
all 8291
imp 8292 89
imp 8293 1719
imp 8294 89
imp 6564 89
imp 104 8296
= 619 252
imp 8298 89
all 8299
imp 8300 89
+ 1648 112
= 8302 252
imp 8303 89
imp 8301 8304
imp 8305 89
+ 2051 127
= 8307 569
imp 8308 89
imp 1758 8309
imp 8310 89
imp 7271 89
imp 37 8312
imp 8313 89
imp 7771 8314
imp 8311 8315
= 2687 576
imp 8317 89
all 8318
imp 8319 89
* 569 112
+ 8321 252
= 8322 576
imp 8323 89
imp 8320 8324
imp 8325 89
= 252 1
imp 8327 89
imp 1654 8328
imp 8329 89
imp 7788 8330
imp 8326 8331
all 8332
* 576 127
+ 8334 17
= 8335 747
imp 8336 89
imp 7799 8337
imp 8338 89
imp 7815 7774
imp 8339 8340
all 8341
all 8342
spec 7842 5 7858
spec 8343 112 8344
spec 8333 1 8345
spec 8316 17 8346
mp 8306 8347 2510
mp 7747 8348 2510
mp 6564 2510 2510
intro 8350
intro 8351
mp 8297 8349 8352
intro 8353
dne 8354
intro 8355
mp 7747 8356 7875
mp 6564 2510 8357
intro 8358
gen 8359
mp 7741 2510 8360
intro 8361
dne 8362
intro 8363
mp 7742 8364 7889
intro 8365
mp 1958 8366 7894
intro 8367
= 0 112
imp 8369 89
spec 7672 112 7673
spec 97 112 2510
mp 6265 8371 8372
subst 191 0 112 2510 5450
mp 2361 2510 8374
intro 8375
mp 8370 8373 8376
mp 417 7907 8377
mp 7745 8368 8378
intro 8379
mp 8293 2510 2510
mp 1718 8381 2510
intro 8382
mp 8295 8380 8383
mp 37 2510 8384
intro 8385
gen 8386
mp 1720 2510 8387
intro 8388
dne 8389
intro 8390
mp 1721 2510 2510
intro 8392
intro 8393
mp 1723 2510 8394
intro 8395
dne 8396
mp 1721 8391 8397
intro 8398
mp 797 2510 2510
intro 8400
intro 8401
mp 1723 2510 8402
intro 8403
dne 8404
mp 797 8399 8405
intro 8406
mp 1725 2510 2510
intro 8408
intro 8409
mp 1727 2510 8410
intro 8411
dne 8412
mp 550 8413 7680
mp 1724 8407 8414
mp 104 2510 8415
intro 8416
subst 1994 1 112 7699 5745
mp 1716 2510 2510
intro 8419
intro 8420
mp 1727 2510 8421
intro 8422
dne 8423
mp 1667 8424 2510
subst 1655 112 1 8418 8425
mp 104 2510 8426
intro 8427
mp 7572 8417 8428
intro 8429
dne 8430
intro 8431
intro 8432
gen 8433
gen 8434
gen 8435
gen 8436
mp 1748 8289 8437
intro 8438
mp 1669 2510 8269
spec 1679 1 2510
mp 1709 8441 2510
intro 8442
intro 8443
mp 1682 8440 8444
intro 8445
intro 8446
gen 8447
gen 8448
gen 8449
gen 8450
mp 1714 8439 8451
intro 8452
mp 550 7733 7680
= 147 252
imp 8455 89
imp 1647 8456
imp 8457 89
imp 8458 89
all 8459
imp 2361 1668
imp 8460 89
imp 417 8462
imp 8463 89
imp 8461 8464
mp 8463 2510 2510
intro 8466
intro 8467
mp 8465 2510 8468
intro 8469
dne 8470
mp 417 8471 8377
imp 6564 187
+ 1521 1
= 8474 569
imp 8475 89
imp 1785 8476
imp 8477 89
imp 7031 1656
imp 8479 89
imp 8478 8480
imp 7766 8481
spec 7795 17 7860
spec 8482 1 8483
mp 7761 8484 2510
mp 8458 8485 2510
mp 8473 8486 8352
intro 8487
dne 8488
intro 8489
mp 8455 2510 2510
intro 8491
intro 8492
mp 8457 2510 8493
intro 8494
dne 8495
mp 8455 8490 8496
intro 8497
mp 1647 2510 2510
intro 8499
intro 8500
mp 8457 2510 8501
intro 8502
dne 8503
mp 1647 8498 8504
intro 8505
mp 8458 8506 2510
mp 6564 2510 8507
intro 8508
gen 8509
mp 8460 8472 8510
intro 8511
dne 8512
intro 8513
mp 1675 8514 7916
intro 8515
mp 1673 8516 7924
intro 8517
mp 1678 8518 2510
mp 37 2510 8519
intro 8520
gen 8521
mp 1680 8454 8522
intro 8523
dne 8524
mp 104 2510 8525
intro 8526
mp 1686 2510 2510
intro 8528
intro 8529
mp 1697 2510 8530
intro 8531
dne 8532
mp 1667 8533 2510
subst 1994 1 0 8534 5745
mp 1669 2510 2510
intro 8536
intro 8537
mp 1684 2510 8538
intro 8539
dne 8540
mp 1667 8541 2510
subst 1655 0 1 8535 8542
mp 104 2510 8543
intro 8544
mp 7572 8527 8545
intro 8546
dne 8547
intro 8548
intro 8549
gen 8550
gen 8551
gen 8552
gen 8553
mp 1704 8453 8554
intro 8555
= 252 193
imp 8557 89
all 8558
spec 395 127 2510
= 289 356
imp 8561 89
all 8562
imp 8563 89
= 289 618
imp 8565 89
all 8566
imp 8567 89
imp 2481 302
imp 8568 8569
spec 3119 168 3120
spec 8570 127 8571
spec 8251 17 8252
mp 5336 8573 7675
mp 8564 8572 8574
intro 7873
intro 8576
mp 1642 2510 8577
intro 8578
dne 8579
mp 1637 8575 8580
mp 1624 8560 8581
imp 1654 89
imp 8109 8583
imp 8584 89
= 619 6
imp 8586 89
all 8587
imp 8588 89
* 193 127
+ 8590 112
= 8591 569
imp 8592 89
imp 8589 8593
imp 8594 89
* 193 17
+ 8596 5
= 8597 569
imp 8598 89
imp 173 8599
imp 8600 89
= 113 252
imp 8602 89
all 8603
imp 8604 89
imp 2456 8327
imp 5798 8606
spec 214 127 2510
spec 8607 17 8608
= 722 168
imp 8610 89
all 8611
imp 8612 89
* 6 112
+ 8614 17
= 8615 576
+ 58 127
= 8617 576
imp 8618 421
imp 8616 8619
imp 8613 8620
= 619 356
imp 8622 89
all 8623
imp 8624 89
* 168 5
+ 8626 112
= 8627 747
* 168 1
+ 8629 252
= 8630 747
imp 8631 204
imp 8628 8632
imp 8625 8633
all 8634
= 1754 618
imp 8636 89
all 8637
imp 8638 89
* 356 5
+ 8640 127
= 8641 780
= 644 780
imp 8643 204
imp 8642 8644
imp 8639 8645
all 8646
all 8647
= 626 969
= 629 969
imp 8650 204
imp 8649 8651
imp 624 8652
all 8653
all 8654
all 8655
= 626 976
= 629 976
imp 8658 204
imp 8657 8659
imp 624 8660
all 8661
all 8662
all 8663
all 8664
spec 638 569 2510
spec 8665 1 8666
spec 8656 5 8667
spec 8648 112 8668
spec 8635 17 8669
spec 8621 127 8670
mp 173 8671 2510
mp 8598 8672 2510
mp 8592 8673 2510
mp 3287 8609 8674
= 1754 168
imp 8676 89
all 8677
imp 8678 89
* 6 252
+ 8680 127
= 8681 576
+ 58 17
= 8683 576
imp 8684 2456
imp 8682 8685
imp 8679 8686
= 2687 356
imp 8688 89
all 8689
imp 8690 89
+ 8626 252
= 8692 747
+ 8629 112
= 8694 747
imp 8695 204
imp 8693 8696
imp 8691 8697
all 8698
= 2698 618
imp 8700 89
all 8701
imp 8702 89
+ 8640 569
= 8704 780
imp 8705 8644
imp 8703 8706
all 8707
all 8708
spec 8656 112 8667
spec 8709 5 8710
spec 8699 127 8711
spec 8687 17 8712
mp 8589 8713 2510
mp 8592 8714 2510
mp 8598 8715 2510
mp 8605 8675 8716
mp 8109 2510 8717
+ 8590 5
= 8591 8719
+ 1 127
= 8721 42
imp 8722 8109
= 8084 13
imp 8724 7789
all 8725
spec 46 112 2510
spec 8726 5 8727
spec 8723 8590 8728
= 8681 1
= 576 1
= 8615 8683
subst 3587 127 17 8717 3589
refl 8597
law 8734
subst 8732 17 127 8733 8735
= 1 8615
subst 8737 8597 569 2510 8735
subst 8731 8597 8719 8736 8738
subst 8730 569 8719 8739 2510
mp 8720 8729 8740
mp 1654 8718 8741
intro 8742
intro 8743
mp 8598 2510 2510
intro 8745
intro 8746
mp 8600 2510 8747
intro 8748
dne 8749
mp 8598 8744 8750
intro 8751
mp 173 2510 2510
intro 8753
intro 8754
mp 8600 2510 8755
intro 8756
dne 8757
mp 173 8752 8758
intro 8759
+ 1286 17
= 8761 576
imp 8762 89
imp 3158 8763
imp 8764 89
subst 8765 252 193 2510 2510
mp 8601 8760 8766
intro 8767
mp 8592 2510 2510
intro 8769
intro 8770
mp 8594 2510 8771
intro 8772
dne 8773
mp 8592 8768 8774
intro 8775
mp 8589 2510 2510
intro 8777
intro 8778
mp 8594 2510 8779
intro 8780
dne 8781
mp 8589 8776 8782
intro 8783
* 1 252
+ 8785 127
= 8786 576
imp 8787 89
imp 2419 8788
imp 8789 89
subst 8790 252 193 2510 2510
mp 8595 8784 8791
mp 8585 2510 8792
intro 8793
gen 8794
mp 8559 8582 8795
intro 8796
dne 8797
intro 8798
intro 8799
gen 8800
gen 8801
gen 8802
gen 8803
gen 8804
gen 8805
mp 1666 8556 8806
intro 8807
= 311 5
imp 8809 89
all 8810
imp 8811 89
imp 192 121
imp 8812 8813
spec 1314 5 2510
spec 8814 1 8815
imp 2716 2388
all 8817
all 8818
= 1754 2721
imp 8820 89
all 8821
imp 8822 89
+ 2726 252
= 17 8824
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
imp 8823 8829
imp 8830 89
imp 8831 89
imp 8819 8832
imp 8833 89
imp 8834 89
imp 232 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
imp 2415 8812
imp 8843 8844
imp 2869 8845
imp 2920 2438
all 8847
all 8848
imp 8849 2940
imp 8850 89
imp 8851 89
imp 232 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 2746 1311
imp 8860 8861
imp 2916 8862
all 8863
imp 2983 2766
all 8865
all 8866
imp 8867 3019
imp 8868 89
imp 8869 89
imp 232 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
all 8876
imp 8877 89
imp 3325 1311
imp 8878 8879
imp 2979 8880
all 8881
all 8882
imp 3350 1582
imp 8884 89
imp 8885 89
imp 232 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 3044 1311
imp 8894 8895
imp 132 8896
all 8897
all 8898
all 8899
spec 1614 127 2510
spec 8900 112 8901
spec 8883 17 8902
spec 8864 5 8903
spec 8846 1 8904
mp 132 8905 2510
mp 1593 8906 2510
mp 1607 8907 2510
mp 1311 8816 8908
spec 8240 1 8241
imp 2415 302
imp 2452 302
all 8912
spec 1619 127 2510
mp 1624 8914 2510
spec 8913 17 8915
spec 8911 1 8916
mp 1607 8917 2510
mp 302 8910 8918
mp 5377 8919 5746
intro 8920
mp 192 8909 8921
intro 8922
intro 8923
intro 8924
intro 8925
gen 8926
gen 8927
gen 8928
gen 8929
gen 8930
mp 1633 8808 8931
intro 8932
imp 1391 302
all 8934
imp 1617 8935
all 8936
imp 1363 302
all 8938
ind 1617
imp 236 830
all 8941
all 8942
imp 8943 1352
imp 8944 89
imp 8945 89
imp 232 8946
imp 8947 89
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
all 8952
imp 8953 89
imp 8954 1364
spec 1366 5 2510
spec 8955 1 8956
mp 1363 8957 2510
subst 1994 1 51 8958 5745
spec 92 51 2510
subst 302 51 1 8959 8960
intro 8961
gen 8962
mp 8939 8940 8963
imp 1566 2404
imp 8965 89
imp 8966 89
imp 232 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
* 1 127
= 5 8976
imp 8977 89
imp 8975 8978
imp 8979 89
imp 8980 89
all 8981
imp 8982 89
imp 2559 8983
imp 2595 1380
imp 8985 89
imp 8986 89
imp 232 8987
imp 8988 89
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
all 8993
imp 8994 89
imp 2849 1430
imp 8996 89
imp 8997 89
imp 232 8998
imp 8999 89
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
= 5 8785
imp 9007 89
imp 9006 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
imp 8995 9013
all 9014
spec 1451 17 2510
spec 9015 5 9016
spec 8984 1 9017
mp 1391 9018 2510
mp 1442 2510 2510
intro 9020
intro 9021
mp 1444 2510 9022
intro 9023
dne 9024
subst 1780 5 1286 9025 5812
spec 309 1 2510
spec 308 112 9027
imp 8975 302
spec 9029 1 2510
mp 1441 2510 2510
intro 9031
intro 9032
mp 1444 2510 9033
intro 9034
dne 9035
mp 1441 9030 9036
mp 302 9028 9037
mp 417 9038 2510
subst 302 1286 5 9026 9039
mp 298 2510 9040
intro 9041
gen 9042
mp 1447 9019 9043
intro 9044
dne 9045
intro 9046
gen 9047
intro 9048
gen 9049
mp 8937 8964 9050
intro 9051
gen 9052
mp 1620 8933 9053
intro 9054
= 5880 112
imp 9056 89
all 9057
imp 9058 89
= 5911 5
imp 9060 89
all 9061
imp 9062 89
imp 2719 8832
imp 9064 89
imp 9065 89
imp 232 9066
imp 9067 89
imp 9068 89
all 9069
imp 9070 89
imp 9071 89
all 9072
imp 9073 89
s 8321
+ 9075 1
= 9076 2721
imp 9077 89
all 9078
imp 9079 89
+ 2726 8321
= 17 9081
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
imp 9080 9086
imp 9087 89
imp 9088 89
imp 2719 9089
imp 9090 89
imp 9091 89
imp 232 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
s 8334
+ 9101 1
= 9102 2926
imp 9103 89
all 9104
imp 9105 89
+ 2931 8334
= 17 9107
imp 9108 89
all 9109
imp 9110 89
imp 9111 89
imp 9106 9112
imp 9113 89
imp 9114 89
imp 2923 9115
imp 9116 89
imp 9117 89
imp 232 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
= 1648 1
imp 3526 9127
imp 9126 9128
= 722 3005
imp 9130 89
all 9131
imp 9132 89
+ 3010 112
= 17 9134
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
imp 9133 9139
imp 9140 89
imp 9141 89
imp 3002 9142
imp 9143 89
imp 9144 89
imp 232 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
imp 9153 104
imp 3030 9154
all 9155
imp 3087 1465
imp 9157 89
imp 9158 89
imp 232 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 3098 104
imp 9167 9168
all 9169
all 9170
spec 1481 569 2510
spec 9171 127 9172
spec 9156 311 9173
spec 9129 17 9174
imp 568 2766
all 9176
all 9177
s 8640
= 9102 9179
imp 9180 89
all 9181
imp 9182 89
* 1 9179
+ 9184 8334
= 17 9185
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
imp 9183 9190
imp 9191 89
imp 9192 89
imp 9178 9193
imp 9194 89
imp 9195 89
imp 232 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
all 9202
imp 9203 89
+ 976 576
= 169 9205
imp 9206 89
all 9207
imp 9208 89
imp 9209 2766
all 9210
all 9211
s 1005
+ 9213 1
+ 780 252
s 9215
* 9216 5
s 9217
= 9214 9218
imp 9219 89
all 9220
imp 9221 89
* 1 9218
+ 9223 1005
= 17 9224
imp 9225 89
all 9226
imp 9227 89
imp 9228 89
imp 9222 9229
imp 9230 89
imp 9231 89
imp 9212 9232
imp 9233 89
imp 9234 89
imp 232 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
imp 3325 9243
+ 1015 569
= 169 9245
imp 9246 89
all 9247
imp 9248 89
imp 9249 2999
all 9250
all 9251
s 1848
+ 9253 1
+ 969 127
s 9255
* 9256 5
s 9257
= 9254 9258
imp 9259 89
all 9260
imp 9261 89
* 1 9258
+ 9263 1848
= 17 9264
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
imp 9262 9269
imp 9270 89
imp 9271 89
imp 9252 9272
imp 9273 89
imp 9274 89
imp 232 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
imp 3491 9283
all 9284
= 2687 2926
imp 9286 89
all 9287
imp 9288 89
+ 2931 569
= 17 9290
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
imp 9289 9295
imp 9296 89
imp 9297 89
imp 8849 9298
imp 9299 89
imp 9300 89
imp 232 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
imp 8867 9142
imp 9310 89
imp 9311 89
imp 232 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
imp 740 3070
all 9321
all 9322
imp 9323 834
imp 9324 89
imp 9325 89
imp 232 9326
imp 9327 89
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
+ 1179 569
= 169 9335
imp 9336 89
all 9337
imp 9338 89
imp 9339 3070
all 9340
all 9341
+ 976 127
s 9343
* 9344 5
s 9345
= 1523 9346
imp 9347 89
all 9348
imp 9349 89
* 1 9346
+ 9351 1521
= 17 9352
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
imp 9350 9357
imp 9358 89
imp 9359 89
imp 9342 9360
imp 9361 89
imp 9362 89
imp 232 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 9334 9371
all 9372
all 9373
imp 9320 9374
imp 740 3405
all 9376
all 9377
imp 9378 834
imp 9379 89
imp 9380 89
imp 232 9381
imp 9382 89
imp 9383 89
all 9384
imp 9385 89
imp 9386 89
all 9387
imp 9388 89
imp 1517 3405
all 9390
all 9391
imp 9392 1541
imp 9393 89
imp 9394 89
imp 232 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
imp 9389 9403
all 9404
all 9405
imp 3491 9406
all 9407
spec 1558 569 2510
spec 9408 252 9409
spec 9375 112 9410
mp 9309 9411 2510
spec 9285 5 9412
spec 9244 1 9413
mp 2452 9414 2510
subst 9204 532 127 2510 9415
mp 9100 9175 9416
mp 9074 9417 2510
= 311 311
= 5880 1648
imp 9420 89
spec 9421 1 2510
refl 311
law 9423
mp 9419 9422 9424
intro 9425
subst 9063 311 17 9418 9426
mp 9059 2510 9427
intro 9428
gen 9429
mp 2679 3204 9430
intro 9431
dne 9432
mp 315 2510 9433
intro 9434
gen 9435
mp 131 2510 9436
intro 9437
dne 9438
intro 9439
intro 9440
intro 9441
gen 9442
gen 9443
gen 9444
gen 9445
gen 9446
mp 1615 9055 9447
intro 9448
+ 747 846
= 169 9450
imp 9451 89
all 9452
imp 9453 89
imp 9454 1498
all 9455
all 9456
+ 569 618
s 9458
* 9459 5
s 9460
= 1523 9461
imp 9462 89
all 9463
imp 9464 89
* 1 9461
+ 9466 1521
= 17 9467
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
imp 9465 9472
imp 9473 89
imp 9474 89
imp 9457 9475
imp 9476 89
imp 9477 89
imp 232 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
imp 8995 9486
all 9487
imp 1554 9488
all 9489
imp 236 1411
all 9491
all 9492
imp 9493 1352
imp 9494 89
imp 9495 89
imp 232 9496
imp 9497 89
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
all 9502
imp 9503 89
+ 576 0
= 169 9505
imp 9506 89
all 9507
imp 9508 89
imp 9509 1411
all 9510
all 9511
s 1638
+ 9513 1
+ 252 0
s 9515
* 9516 5
s 9517
= 9514 9518
imp 9519 89
all 9520
imp 9521 89
* 1 9518
+ 9523 1638
= 17 9524
imp 9525 89
all 9526
imp 9527 89
imp 9528 89
imp 9522 9529
imp 9530 89
imp 9531 89
imp 9512 9532
imp 9533 89
imp 9534 89
imp 232 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
all 9541
imp 9542 89
imp 9504 9543
all 9544
ind 1554
+ 747 0
= 169 9547
imp 9548 89
all 9549
imp 9550 89
imp 9551 1498
all 9552
all 9553
+ 569 0
s 9555
* 9556 5
s 9557
= 722 9558
imp 9559 89
all 9560
imp 9561 89
* 1 9558
+ 9563 112
= 17 9564
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
imp 9562 9569
imp 9570 89
imp 9571 89
imp 9554 9572
imp 9573 89
imp 9574 89
imp 232 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
all 9581
imp 9582 89
= 1 69
= 70 17
imp 236 1498
all 9586
all 9587
imp 9588 1352
imp 9589 89
imp 9590 89
imp 232 9591
imp 9592 89
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9599 1364
spec 1366 112 2510
spec 9600 1 9601
mp 9504 9602 2510
subst 1994 1 51 9603 5745
spec 53 5 2510
subst 9585 51 1 9604 9605
refl 59
law 9607
subst 9584 59 5 9606 9608
imp 568 1498
all 9610
all 9611
= 1754 9179
imp 9613 89
all 9614
imp 9615 89
+ 9184 252
= 17 9617
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
imp 9616 9622
imp 9623 89
imp 9624 89
imp 9612 9625
imp 9626 89
imp 9627 89
imp 232 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
all 9634
imp 9635 89
+ 17 0
+ 112 0
= 1 9638
add0 17
law 9640
refl 9637
law 9642
subst 9639 9637 17 9641 9643
subst 9636 17 9637 9644 2510
subst 9583 5 59 9609 9645
intro 9646
gen 9647
mp 9545 9546 9648
imp 2529 2388
all 9650
all 9651
imp 9652 2548
imp 9653 89
imp 9654 89
imp 232 9655
imp 9656 89
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
all 9661
imp 9662 89
= 5 8089
imp 9664 89
imp 2907 9665
imp 9666 89
imp 9667 89
all 9668
imp 9669 89
imp 9663 9670
imp 850 2438
all 9672
all 9673
imp 9674 1380
imp 9675 89
imp 9676 89
imp 232 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
imp 9682 89
all 9683
imp 9684 89
* 1 576
= 5 9686
imp 9687 89
imp 3325 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 9685 9693
all 9694
spec 1451 127 2510
spec 9695 5 9696
spec 9671 1 9697
mp 8995 9698 2510
+ 780 2525
= 169 9700
imp 9701 89
all 9702
imp 9703 89
imp 9704 2388
all 9705
all 9706
s 7944
+ 9708 1
+ 576 620
s 9710
* 9711 5
s 9712
= 9709 9713
imp 9714 89
all 9715
imp 9716 89
* 1 9713
+ 9718 7944
= 17 9719
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
imp 9717 9724
imp 9725 89
imp 9726 89
imp 9707 9727
imp 9728 89
imp 9729 89
imp 232 9730
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
all 9736
imp 9737 89
+ 969 2924
= 169 9739
imp 9740 89
all 9741
imp 9742 89
imp 9743 2438
all 9744
all 9745
s 9450
* 9747 5
s 9748
= 722 9749
imp 9750 89
all 9751
imp 9752 89
* 1 9749
+ 9754 112
= 17 9755
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
imp 9753 9760
imp 9761 89
imp 9762 89
imp 9746 9763
imp 9764 89
imp 9765 89
imp 232 9766
imp 9767 89
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
* 311 252
* 1648 569
= 9776 1
* 112 8785
* 127 1321
= 9779 5880
subst 1780 5 8785 2510 5812
refl 9778
law 9782
subst 9780 8785 5 9781 9783
* 1 854
= 1 9779
= 9779 1
* 1286 252
* 5 127
* 9789 1
* 5 5880
= 9790 9791
spec 86 1 2510
spec 85 112 9793
spec 9792 252 9794
= 9776 8089
= 5880 8976
spec 66 112 2510
spec 9797 1 9798
refl 9775
law 9800
subst 9796 311 1286 9799 9801
= 1 9776
* 1648 1
* 127 59
= 9804 9805
* 5610 1
* 252 59
= 9807 9808
all 9809
spec 86 112 2510
spec 9810 1 9811
spec 9806 252 9812
subst 9803 9775 9778 9813 9801
subst 9787 9775 9788 9802 9814
subst 9787 9788 9785 9795 9815
subst 9786 9778 9785 9816 9783
subst 9777 9788 9785 9795 9802
subst 9777 9785 9778 9817 9818
subst 9777 9778 148 9784 9819
imp 568 2438
all 9821
all 9822
* 8334 780
s 9824
+ 9825 1
= 9826 9179
imp 9827 89
all 9828
imp 9829 89
+ 9184 9824
= 17 9831
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
imp 9830 9836
imp 9837 89
imp 9838 89
imp 9823 9839
imp 9840 89
imp 9841 89
imp 232 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
+ 127 168
+ 252 112
s 9852
= 9853 1
+ 17 127
+ 51 9855
+ 252 356
= 1 9857
= 9857 1
+ 51 17
+ 127 9860
+ 51 112
+ 252 9862
= 9863 1
+ 51 133
+ 51 9852
= 9866 289
spec 8085 17 8086
refl 9865
law 9869
subst 9867 133 9855 9868 9870
+ 252 289
+ 51 2865
= 9872 9873
+ 569 8
+ 5 2912
= 9875 9876
all 9877
spec 34 127 2510
spec 9878 51 9879
spec 9874 17 9880
subst 9864 9865 9856 9871 9881
= 9857 2865
= 356 1
+ 17 51
+ 1 112
= 113 9886
spec 15 17 2510
spec 9887 51 9888
+ 112 51
= 1 9890
= 9890 1
s 9637
s 9638
= 9894 193
refl 9893
law 9896
subst 9895 9637 17 9641 9897
addS 17 0
law 9899
subst 9892 9893 168 9898 9900
refl 9885
law 9902
subst 9891 9885 168 9901 9903
subst 9884 9885 9860 9889 9904
refl 9851
law 9906
subst 9883 168 9860 9905 9907
subst 9859 9861 9856 9882 9908
subst 9858 9851 9856 9909 9907
+ 9855 51
+ 112 252
+ 9912 51
= 9913 1
+ 51 127
+ 17 9915
+ 112 289
+ 51 113
= 9917 9918
+ 127 8
+ 5 128
= 9920 9921
all 9922
spec 34 17 2510
spec 9923 51 9924
spec 9919 127 9925
+ 127 51
+ 17 9927
+ 252 51
+ 112 9929
= 9930 113
spec 8085 51 8086
refl 9928
law 9933
subst 9931 9927 9915 9932 9934
+ 9912 1
+ 112 2865
= 9936 9937
+ 127 5
+ 9939 1
= 9940 9920
all 9941
spec 23 17 2510
spec 9942 127 9943
spec 9938 51 9944
subst 9914 9928 9916 9935 9945
subst 9914 9916 9856 9926 9946
s 9855
= 1 9913
+ 9855 0
s 9950
+ 9912 0
s 9952
= 9953 193
add0 9855
law 9955
refl 9951
law 9957
subst 9954 9950 9855 9956 9958
addS 9855 0
law 9960
subst 9914 9951 9948 9959 9961
refl 9911
law 9963
subst 9949 9911 9948 9962 9964
= 9853 193
refl 893
law 9967
subst 9966 133 9855 9868 9968
subst 9854 9948 9911 9965 9969
subst 9854 9911 9856 9947 9970
subst 9854 9856 9851 9910 9971
+ 780 576
= 169 9973
imp 9974 89
all 9975
imp 9976 89
imp 9977 2388
all 9978
all 9979
+ 576 252
s 9981
* 9982 5
s 9983
= 9076 9984
imp 9985 89
all 9986
imp 9987 89
* 1 9984
+ 9989 8321
= 17 9990
imp 9991 89
all 9992
imp 9993 89
imp 9994 89
imp 9988 9995
imp 9996 89
imp 9997 89
imp 9980 9998
imp 9999 89
imp 10000 89
imp 232 10001
imp 10002 89
imp 10003 89
all 10004
imp 10005 89
imp 10006 89
all 10007
imp 10008 89
+ 969 747
= 169 10010
imp 10011 89
all 10012
imp 10013 89
imp 10014 2438
all 10015
all 10016
s 1513
* 10018 5
s 10019
= 722 10020
imp 10021 89
all 10022
imp 10023 89
* 1 10020
+ 10025 112
= 17 10026
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
imp 10024 10031
imp 10032 89
imp 10033 89
imp 10017 10034
imp 10035 89
imp 10036 89
imp 232 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
imp 10042 89
all 10043
imp 10044 89
s 10010
= 169 10046
imp 10047 89
all 10048
imp 10049 89
imp 10050 2438
all 10051
all 10052
* 112 780
s 10054
+ 10055 1
s 10018
* 10057 5
s 10058
= 10056 10059
imp 10060 89
all 10061
imp 10062 89
* 1 10059
+ 10064 10054
= 17 10065
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
imp 10063 10070
imp 10071 89
imp 10072 89
imp 10053 10073
imp 10074 89
imp 10075 89
imp 232 10076
imp 10077 89
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
imp 10045 10084
imp 850 2766
all 10086
all 10087
s 7196
+ 10089 1
= 10090 859
imp 10091 89
all 10092
imp 10093 89
+ 864 7196
= 17 10095
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
imp 10094 10100
imp 10101 89
imp 10102 89
imp 10088 10103
imp 10104 89
imp 10105 89
imp 232 10106
imp 10107 89
imp 10108 89
all 10109
imp 10110 89
imp 10111 89
all 10112
imp 10113 89
imp 2780 10114
all 10115
spec 887 252 2510
spec 10116 133 10117
spec 10085 311 10118
= 9214 10020
imp 10120 89
all 10121
imp 10122 89
+ 10025 1005
= 17 10124
imp 10125 89
all 10126
imp 10127 89
imp 10128 89
imp 10123 10129
imp 10130 89
imp 10131 89
imp 10017 10132
imp 10133 89
imp 10134 89
imp 232 10135
imp 10136 89
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
imp 2907 10143
spec 10144 1 2510
mp 9006 10145 2510
mp 10009 10119 10146
subst 9850 893 9851 9972 10147
subst 9774 9775 148 9820 10148
intro 10149
mp 9007 2510 2510
intro 10151
intro 10152
mp 9009 2510 10153
intro 10154
dne 10155
mp 9007 10150 10156
intro 10157
mp 9006 2510 2510
intro 10159
intro 10160
mp 9009 2510 10161
intro 10162
dne 10163
mp 9006 10158 10164
intro 10165
mp 9010 10166 2510
mp 9738 2510 10167
intro 10168
gen 10169
mp 9012 9699 10170
intro 10171
dne 10172
intro 10173
gen 10174
intro 10175
gen 10176
mp 9490 9649 10177
intro 10178
gen 10179
gen 10180
gen 10181
mp 1559 9449 10182
intro 10183
= 619 2534
imp 10185 89
all 10186
imp 10187 89
+ 2539 127
= 17 10189
imp 10190 89
all 10191
imp 10192 89
imp 10193 89
imp 10188 10194
imp 10195 89
imp 10196 89
imp 2532 10197
imp 10198 89
imp 10199 89
imp 232 10200
imp 10201 89
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
all 10206
imp 10207 89
imp 2559 104
imp 10208 10209
all 10210
all 10211
imp 1480 10212
all 10213
= 619 219
imp 10215 89
all 10216
imp 10217 89
+ 224 127
= 17 10219
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
imp 10218 10224
imp 10225 89
imp 10226 89
imp 8943 10227
imp 10228 89
imp 10229 89
imp 232 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
all 10236
imp 10237 89
imp 8954 104
imp 10238 10239
all 10240
all 10241
ind 1480
imp 9504 1364
spec 1366 17 2510
spec 10244 1 10245
mp 8954 10246 2510
subst 1994 1 51 10247 5745
spec 10244 5 10245
mp 10238 10249 2510
subst 1655 51 1 10248 10250
intro 10251
intro 10252
gen 10253
gen 10254
mp 10242 10243 10255
= 17 8976
imp 10257 89
imp 8975 10258
imp 10259 89
imp 10260 89
all 10261
= 169 2924
imp 10263 89
all 10264
imp 10265 89
imp 10266 1498
all 10267
all 10268
* 5654 5
s 10270
= 722 10271
imp 10272 89
all 10273
imp 10274 89
* 1 10271
+ 10276 112
= 17 10277
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
imp 10275 10282
imp 10283 89
imp 10284 89
imp 10269 10285
imp 10286 89
imp 10287 89
imp 232 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
imp 8819 2735
imp 10297 89
imp 10298 89
imp 232 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
imp 10307 9008
imp 10308 89
imp 10309 89
all 10310
imp 10311 89
imp 10296 10312
imp 850 2388
all 10314
all 10315
imp 10316 1380
imp 10317 89
imp 10318 89
imp 232 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
imp 1395 2438
all 10328
all 10329
imp 10330 1430
imp 10331 89
imp 10332 89
imp 232 10333
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
imp 10338 89
all 10339
imp 10340 89
imp 10341 9665
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
imp 10327 10346
all 10347
spec 1451 112 2510
spec 10348 17 10349
spec 10313 5 10350
mp 10208 10351 2510
= 17 8785
imp 10353 89
imp 10307 10354
imp 10355 89
imp 10356 89
all 10357
= 619 10271
imp 10359 89
all 10360
imp 10361 89
+ 10276 127
= 17 10363
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
imp 10362 10368
imp 10369 89
imp 10370 89
imp 10269 10371
imp 10372 89
imp 10373 89
imp 232 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
= 169 3003
imp 10383 89
all 10384
imp 10385 89
imp 10386 2388
all 10387
all 10388
* 6600 5
s 10390
= 722 10391
imp 10392 89
all 10393
imp 10394 89
* 1 10391
+ 10396 112
= 17 10397
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
imp 10395 10402
imp 10403 89
imp 10404 89
imp 10389 10405
imp 10406 89
imp 10407 89
imp 232 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 8849 3515
imp 10417 89
imp 10418 89
imp 232 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
imp 10424 89
all 10425
imp 10426 89
imp 10427 9665
imp 10428 89
imp 10429 89
all 10430
imp 10431 89
imp 10416 10432
spec 9695 112 9696
spec 10433 5 10434
mp 10382 10435 2510
* 17 569
= 10437 1
mp 10353 2510 2510
intro 10439
intro 10440
mp 10355 2510 10441
intro 10442
dne 10443
subst 1729 17 8785 10444 3620
= 10437 8089
imp 8819 2882
imp 10447 89
imp 10448 89
imp 232 10449
imp 10450 89
imp 10451 89
all 10452
imp 10453 89
imp 10454 89
all 10455
imp 10456 89
= 1754 2926
imp 10458 89
all 10459
imp 10460 89
+ 2931 252
= 17 10462
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
imp 10461 10467
imp 10468 89
imp 10469 89
imp 8849 10470
imp 10471 89
imp 10472 89
imp 232 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
imp 10427 1655
imp 10481 10482
imp 9320 104
imp 8878 10484
all 10485
spec 10486 5 2510
spec 10483 1 10487
= 112 253
imp 10489 89
imp 10457 10490
mp 10457 2510 2510
intro 10492
intro 10493
mp 10491 2510 10494
intro 10495
dne 10496
mp 10457 10488 10497
mp 10307 2510 2510
intro 10499
intro 10500
mp 10355 2510 10501
intro 10502
dne 10503
mp 10307 10498 10504
refl 253
law 10506
subst 10446 5 1 10505 10507
subst 10438 8785 17 10445 10508
mp 10489 2510 2510
intro 10510
intro 10511
mp 10491 2510 10512
intro 10513
dne 10514
subst 7271 253 17 10509 10515
mp 6564 2510 10516
intro 10517
gen 10518
mp 10358 10436 10519
intro 10520
dne 10521
mp 37 2510 10522
intro 10523
gen 10524
mp 10262 10352 10525
intro 10526
dne 10527
intro 10528
intro 10529
gen 10530
gen 10531
intro 10532
gen 10533
mp 10214 10256 10534
gen 10535
mp 1482 10184 10536
intro 10537
imp 10262 89
= 112 8785
imp 10540 89
imp 10307 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
* 620 17
s 10547
= 7 10548
imp 10549 89
all 10550
imp 10551 89
* 1 10548
+ 10553 5
= 112 10554
imp 10555 89
all 10556
imp 10557 89
imp 10558 89
imp 10552 10559
imp 10560 89
imp 10561 89
all 10562
= 252 244
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
imp 242 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
all 10573
spec 393 5 2510
spec 10574 1 10575
spec 391 112 10576
= 127 8089
imp 10578 89
imp 10427 10579
imp 10580 89
imp 10581 89
all 10582
imp 10583 89
spec 10582 1 2510
= 127 225
imp 10586 89
all 10587
imp 10588 89
imp 10589 89
imp 223 10590
imp 10591 89
= 569 244
imp 10593 89
all 10594
imp 10595 89
imp 10596 89
imp 242 10597
imp 10598 89
= 569 1490
imp 10600 89
all 10601
imp 10602 89
imp 10603 89
imp 1489 10604
imp 10605 89
imp 10599 10606
imp 1563 10607
all 10608
all 10609
= 169 1568
imp 10611 89
all 10612
imp 10613 89
+ 1573 17
= 127 10615
imp 10616 89
all 10617
imp 10618 89
imp 10619 89
imp 10614 10620
imp 10621 89
imp 10622 89
imp 10610 10623
imp 10624 89
imp 10625 89
imp 10592 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
spec 10305 17 2510
* 51 17
s 10633
= 217 10634
imp 10635 89
all 10636
imp 10637 89
* 1 10634
+ 10639 51
= 112 10640
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
imp 10638 10645
imp 10646 89
* 256 127
s 10648
= 1398 10649
imp 10650 89
all 10651
imp 10652 89
* 1 10649
+ 10654 1396
= 252 10655
imp 10656 89
all 10657
imp 10658 89
imp 10659 89
imp 10653 10660
imp 10661 89
imp 804 10662
imp 1395 10663
all 10664
all 10665
imp 10666 10562
imp 10667 89
imp 10668 89
imp 10647 10669
imp 10670 89
spec 10629 5 2510
mp 10647 2510 2510
= 722 2924
imp 10674 89
all 10675
imp 10676 89
= 7 441
imp 10678 89
all 10679
imp 10680 89
* 1 441
+ 10682 5
= 569 10683
imp 10684 89
all 10685
imp 10686 89
imp 10687 89
imp 10681 10688
imp 10689 89
* 2055 252
s 10691
= 1485 10692
imp 10693 89
all 10694
imp 10695 89
* 1 10692
+ 10697 1483
= 569 10698
imp 10699 89
all 10700
imp 10701 89
imp 10702 89
imp 10696 10703
imp 10704 89
imp 10690 10705
imp 10677 10706
= 2375 5314
imp 10708 89
all 10709
imp 10710 89
+ 5319 2373
= 576 10712
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
imp 10711 10717
imp 10718 89
imp 585 10719
imp 10386 10720
all 10721
spec 10722 5 2510
spec 10707 1 10723
imp 7320 3158
imp 7799 10725
= 619 17
imp 10727 89
all 10728
imp 10729 89
imp 108 2481
imp 10730 10731
all 10732
spec 125 6 2510
spec 10733 569 10734
spec 10726 846 10735
mp 1395 10736 2510
mp 7311 10737 7338
mp 2529 10724 10738
mp 804 10739 2510
intro 10740
intro 10741
gen 10742
gen 10743
mp 10666 2510 10744
mp 10561 10745 2510
intro 10746
mp 10668 10673 10747
intro 10748
mp 10671 10672 10749
intro 10750
mp 10631 10632 10751
intro 10752
mp 10307 2510 10753
* 1215 17
s 10755
= 1323 10756
imp 10757 89
all 10758
imp 10759 89
* 1 10756
+ 10761 1321
= 112 10762
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
imp 10760 10767
imp 10768 89
= 619 10756
imp 10770 89
all 10771
imp 10772 89
+ 10761 127
= 112 10774
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
imp 10773 10779
imp 10780 89
* 5654 112
s 10782
= 1754 10783
imp 10784 89
all 10785
imp 10786 89
* 1 10783
+ 10788 252
= 127 10789
imp 10790 89
all 10791
imp 10792 89
imp 10793 89
imp 10787 10794
imp 10795 89
= 7 10783
imp 10797 89
all 10798
imp 10799 89
+ 10788 5
= 127 10801
imp 10802 89
all 10803
imp 10804 89
imp 10805 89
imp 10800 10806
imp 10807 89
imp 10808 7271
imp 10796 10809
* 6600 127
s 10811
= 169 10812
imp 10813 89
all 10814
imp 10815 89
* 1 10812
+ 10817 17
= 252 10818
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
imp 10816 10823
imp 10824 89
= 7 10812
imp 10826 89
all 10827
imp 10828 89
+ 10817 5
= 252 10830
imp 10831 89
all 10832
imp 10833 89
imp 10834 89
imp 10829 10835
imp 10836 89
imp 10837 104
imp 10825 10838
all 10839
= 169 441
imp 10841 89
all 10842
imp 10843 89
+ 10682 17
= 569 10845
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
imp 10844 10850
imp 10851 89
imp 10690 104
imp 10852 10853
all 10854
all 10855
= 576 519
imp 10857 89
all 10858
imp 10859 89
imp 10860 89
imp 517 10861
imp 10862 89
= 576 674
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
imp 673 10868
imp 10869 89
imp 10870 104
imp 10863 10871
all 10872
all 10873
all 10874
spec 687 17 2510
spec 10875 5 10876
spec 10856 618 10877
spec 10840 112 10878
spec 10810 8785 10879
mp 10781 10880 2510
= 1754 620
imp 10882 89
all 10883
imp 10884 89
= 2687 846
imp 10886 89
all 10887
imp 10888 89
* 846 112
s 10890
= 7 10891
imp 10892 89
all 10893
imp 10894 89
* 1 10891
+ 10896 5
= 127 10897
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
imp 10895 10902
imp 10903 89
= 817 10783
imp 10905 89
all 10906
imp 10907 89
+ 10788 815
= 127 10909
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
imp 10908 10914
imp 10915 89
imp 10904 10916
imp 10889 10917
imp 2529 10663
all 10919
spec 10920 127 2510
spec 10918 1 10921
spec 92 618 2510
mp 10885 10922 10923
mp 10561 10924 2510
mp 10769 10881 10925
mp 10540 10754 10926
intro 10927
mp 10543 10585 10928
intro 10929
mp 10584 2510 10930
intro 10931
gen 10932
mp 10563 10577 10933
intro 10934
dne 10935
intro 10936
mp 1379 2510 2510
intro 10938
intro 10939
mp 1381 2510 10940
intro 10941
dne 10942
mp 1379 10937 10943
intro 10944
mp 853 2510 2510
intro 10946
intro 10947
mp 1381 2510 10948
intro 10949
dne 10950
mp 853 10945 10951
intro 10952
mp 1382 2510 2510
intro 10954
intro 10955
mp 1384 2510 10956
intro 10957
dne 10958
mp 1382 10953 10959
intro 10960
mp 232 2510 2510
intro 10962
intro 10963
mp 1384 2510 10964
intro 10965
dne 10966
mp 232 10961 10967
intro 10968
mp 1385 10969 2510
mp 10546 2510 10970
intro 10971
gen 10972
mp 1387 2510 10973
intro 10974
dne 10975
mp 10539 2510 10976
intro 10977
gen 10978
mp 1390 2510 10979
intro 10980
dne 10981
intro 10982
gen 10983
gen 10984
gen 10985
mp 1452 10538 10986
intro 10987
= 5 51
= 619 10634
imp 10990 89
all 10991
imp 10992 89
+ 10639 127
= 112 10994
imp 10995 89
all 10996
imp 10997 89
imp 10998 89
imp 10993 10999
imp 11000 89
= 7 10634
imp 11002 89
all 11003
imp 11004 89
+ 10639 5
= 112 11006
imp 11007 89
all 11008
imp 11009 89
imp 11010 89
imp 11005 11011
imp 11012 89
imp 11013 3665
imp 11001 11014
= 169 1941
imp 11016 89
all 11017
imp 11018 89
+ 1946 17
= 127 11020
imp 11021 89
all 11022
imp 11023 89
imp 11024 89
imp 11019 11025
imp 11026 89
= 7 1941
imp 11028 89
all 11029
imp 11030 89
+ 1946 5
= 127 11032
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
imp 11031 11037
imp 11038 89
imp 11039 104
imp 11027 11040
all 11041
= 569 519
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
imp 517 11047
imp 11048 89
= 569 674
imp 11050 89
all 11051
imp 11052 89
imp 11053 89
imp 673 11054
imp 11055 89
imp 11056 104
imp 11049 11057
all 11058
all 11059
all 11060
spec 687 5 2510
spec 11061 1 11062
spec 685 0 11063
spec 11042 17 11064
spec 11015 51 11065
mp 1351 11066 2510
mp 232 11067 2510
intro 11068
mp 1351 2510 2510
intro 11070
intro 11071
mp 1353 2510 11072
intro 11073
dne 11074
mp 1351 11069 11075
intro 11076
mp 1339 2510 2510
intro 11078
intro 11079
mp 1353 2510 11080
intro 11081
dne 11082
mp 1339 11077 11083
intro 11084
mp 1354 2510 2510
intro 11086
intro 11087
mp 1356 2510 11088
intro 11089
dne 11090
mp 1354 11085 11091
intro 11092
mp 1356 2510 10964
intro 11094
dne 11095
mp 232 11093 11096
intro 11097
mp 1357 11098 2510
mp 2364 2510 11099
intro 11100
gen 11101
mp 1359 2510 11102
intro 11103
dne 11104
mp 10989 2510 11105
intro 11106
gen 11107
mp 1362 2510 11108
intro 11109
dne 11110
intro 11111
gen 11112
gen 11113
mp 1367 10988 11114
intro 11115
mp 1320 11116 2640
intro 11117
= 1687 17
imp 11119 89
all 11120
imp 11121 89
= 113 148
imp 11123 89
all 11124
imp 11125 89
= 128 146
imp 11127 89
all 11128
imp 11129 89
= 147 5
imp 11131 89
all 11132
imp 11133 89
imp 11134 692
imp 11130 11135
spec 3256 70 3257
spec 11136 5 11137
= 128 1648
imp 11139 89
all 11140
imp 11141 89
imp 302 11142
spec 332 17 2510
spec 11143 1 11144
spec 7672 1 7673
mp 97 11146 8254
subst 191 0 1 2510 5450
mp 191 2510 11148
intro 11149
mp 7670 11147 11150
mp 302 11145 11151
mp 11126 11138 11152
= 148 1
imp 11154 11134
spec 110 70 2510
spec 11155 5 11156
mp 1308 11157 2510
mp 11122 11153 11158
intro 11159
* 17 0
mul0 17
law 11162
= 148 311
refl 70
law 11165
subst 11164 1 0 2510 11166
subst 11154 11161 0 11163 11167
= 1 148
subst 11169 70 5 2510 11166
subst 1655 70 0 11168 11170
mp 1668 2510 11171
intro 11172
mp 192 11160 11173
mp 117 2510 11174
intro 11175
gen 11176
mp 1310 2510 11177
intro 11178
dne 11179
intro 11180
intro 11181
gen 11182
gen 11183
mp 1315 11118 11184
intro 11185
+ 5 9686
= 17 11187
imp 1210 11188
imp 1195 11189
imp 1178 11190
all 11191
all 11192
all 11193
imp 2784 11194
all 11195
= 619 3754
imp 11197 89
all 11198
imp 11199 89
+ 3759 127
= 1179 11201
imp 11202 89
all 11203
imp 11204 89
imp 11205 89
imp 11200 11206
imp 11207 89
= 722 3769
imp 11209 89
all 11210
imp 11211 89
+ 3774 112
= 976 11213
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
imp 11212 11218
imp 11219 89
+ 17 8976
= 112 11221
imp 3797 11222
imp 11220 11223
imp 11208 11224
= 1754 3946
imp 11226 89
all 11227
imp 11228 89
+ 3951 252
= 1186 11230
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
imp 11229 11235
imp 11236 89
+ 5 8785
= 127 11238
imp 3989 11239
imp 3974 11240
imp 11237 11241
all 11242
+ 5 8089
= 17 11244
imp 4182 11245
imp 4167 11246
imp 4152 11247
all 11248
all 11249
= 2912 569
imp 11251 89
all 11252
imp 11253 89
spec 11195 252 2510
spec 92 252 2510
mp 11254 11255 11256
spec 11250 17 11257
spec 11243 5 11258
spec 11225 1 11259
mp 1127 11260 2510
mp 1142 11261 2510
mp 1157 11262 2510
intro 11263
* 857 1162
s 11265
= 722 11266
imp 11267 89
all 11268
imp 11269 89
* 1 11266
+ 11271 112
= 1169 11272
imp 11273 89
all 11274
imp 11275 89
imp 11276 89
imp 11270 11277
imp 11278 89
* 857 1179
s 11280
= 169 11281
imp 11282 89
all 11283
imp 11284 89
* 1 11281
+ 11286 17
= 1186 11287
imp 11288 89
all 11289
imp 11290 89
imp 11291 89
imp 11285 11292
imp 11293 89
= 7 1010
imp 11295 89
all 11296
imp 11297 89
+ 1016 5
= 1015 11299
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
imp 11298 11304
imp 11305 89
imp 11306 11188
imp 11294 11307
imp 11279 11308
all 11309
all 11310
all 11311
imp 1004 11312
imp 11195 11313
all 11314
= 2 569
imp 11316 89
all 11317
imp 11318 89
= 722 4112
imp 11320 89
all 11321
imp 11322 89
+ 4117 112
= 1162 11324
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
imp 11323 11329
imp 11330 89
= 169 3727
imp 11332 89
all 11333
imp 11334 89
+ 3732 17
= 1179 11336
imp 11337 89
all 11338
imp 11339 89
imp 11340 89
imp 11335 11341
imp 11342 89
imp 6390 11245
imp 11343 11344
imp 11331 11345
all 11346
all 11347
all 11348
imp 11319 11349
ind 11195
+ 17 9686
= 112 11352
= 51 1
imp 6416 11354
imp 4330 11355
= 7 3727
imp 11357 89
all 11358
imp 11359 89
+ 3732 5
= 1179 11361
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
imp 11360 11366
imp 11367 89
imp 11368 104
imp 11343 11369
all 11370
= 169 6924
imp 11372 89
all 11373
imp 11374 89
+ 6929 17
= 1186 11376
imp 11377 89
all 11378
imp 11379 89
imp 11380 89
imp 11375 11381
imp 11382 89
imp 6937 104
imp 11383 11384
all 11385
all 11386
= 1162 519
imp 11388 89
all 11389
imp 11390 89
imp 11391 89
imp 517 11392
imp 11393 89
= 1162 674
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
imp 673 11399
imp 11400 89
imp 11401 104
imp 11394 11402
all 11403
all 11404
all 11405
spec 687 969 2510
spec 11406 780 11407
spec 11387 0 11408
spec 11371 51 11409
spec 11356 1 11410
mp 4137 11411 2510
mp 6390 11412 2510
+ 1 905
= 112 11414
= 7 3919
imp 11416 89
all 11417
imp 11418 89
+ 3924 5
= 1186 11420
imp 11421 89
all 11422
imp 11423 89
imp 11424 89
imp 11419 11425
imp 11426 89
imp 11427 5377
imp 3932 11428
= 169 4112
imp 11430 89
all 11431
imp 11432 89
+ 4117 17
= 1162 11434
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
imp 11433 11439
imp 11440 89
= 7 4112
imp 11442 89
all 11443
imp 11444 89
+ 4117 5
= 1162 11446
imp 11447 89
all 11448
imp 11449 89
imp 11450 89
imp 11445 11451
imp 11452 89
imp 11453 104
imp 11441 11454
all 11455
spec 7098 0 7119
spec 11456 0 11457
spec 11429 5 11458
mp 3740 11459 2510
mp 11343 11460 2510
+ 0 905
= 1 11462
= 2698 4112
imp 11464 89
all 11465
imp 11466 89
+ 4117 576
= 1162 11468
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
imp 11467 11473
imp 11474 89
= 3224 4305
imp 11476 89
all 11477
imp 11478 89
+ 4310 747
= 1169 11480
imp 11481 89
all 11482
imp 11483 89
imp 11484 89
imp 11479 11485
imp 11486 89
= 7 4305
imp 11488 89
all 11489
imp 11490 89
+ 4310 5
= 1169 11492
imp 11493 89
all 11494
imp 11495 89
imp 11496 89
imp 11491 11497
imp 11498 89
imp 11499 8731
imp 11487 11500
= 169 4489
imp 11502 89
all 11503
imp 11504 89
+ 4494 17
= 1222 11506
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
imp 11505 11511
imp 11512 89
= 7 4489
imp 11514 89
all 11515
imp 11516 89
+ 4494 5
= 1222 11518
imp 11519 89
all 11520
imp 11521 89
imp 11522 89
imp 11517 11523
imp 11524 89
imp 11525 104
imp 11513 11526
all 11527
spec 7446 0 7467
spec 11528 569 11529
spec 11501 17 11530
mp 11475 11531 2510
mp 11331 11532 2510
+ 0 2119
= 11462 1
+ 0 569
spec 3 569 2510
= 11462 2
spec 56 569 2510
refl 11534
law 11540
subst 11538 2119 569 11539 11541
subst 11535 11536 569 11537 11542
subst 11463 11534 569 11543 11541
subst 11463 569 17 11533 11544
subst 11415 0 5 11461 11545
subst 11353 51 1 11413 11546
intro 11547
intro 11548
intro 11549
gen 11550
gen 11551
gen 11552
intro 11553
mp 11350 11351 11554
* 620 1169
s 11556
= 7 11557
imp 11558 89
all 11559
imp 11560 89
* 1 11557
+ 11562 5
= 1222 11563
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
imp 11561 11568
imp 11569 89
imp 11570 89
all 11571
* 168 1222
s 11573
= 7 11574
imp 11575 89
all 11576
imp 11577 89
* 1 11574
+ 11579 5
= 3851 11580
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
imp 11578 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
= 4043 244
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
imp 242 11595
imp 11596 89
imp 11597 89
all 11598
imp 11599 89
all 11600
spec 393 1162 2510
spec 11601 1186 11602
spec 11590 112 11603
+ 17 1396
= 112 11605
= 7 4730
imp 11607 89
all 11608
imp 11609 89
+ 4735 5
= 1169 11611
imp 11612 89
all 11613
imp 11614 89
imp 11615 89
imp 11610 11616
imp 11617 89
imp 11618 89
all 11619
* 168 1169
s 11621
= 7 11622
imp 11623 89
all 11624
imp 11625 89
* 1 11622
+ 11627 5
= 1222 11628
imp 11629 89
all 11630
imp 11631 89
imp 11632 89
imp 11626 11633
imp 11634 89
imp 11635 89
all 11636
imp 11637 89
= 3851 244
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
imp 242 11643
imp 11644 89
imp 11645 89
all 11646
imp 11647 89
all 11648
spec 393 1186 2510
spec 11649 1179 11650
spec 11638 127 11651
+ 112 2266
= 127 11653
= 7 6785
imp 11655 89
all 11656
imp 11657 89
+ 6790 5
= 1162 11659
imp 11660 89
all 11661
imp 11662 89
imp 11663 89
imp 11658 11664
imp 11665 89
imp 11666 89
all 11667
* 168 1162
s 11669
= 7 11670
imp 11671 89
all 11672
imp 11673 89
* 1 11670
+ 11675 5
= 1169 11676
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
imp 11674 11681
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
= 1222 244
imp 11687 89
all 11688
imp 11689 89
imp 11690 89
imp 242 11691
imp 11692 89
imp 11693 89
all 11694
imp 11695 89
all 11696
spec 393 1179 2510
spec 11697 1015 11698
spec 11686 252 11699
+ 127 7196
= 252 11701
* 6731 4043
s 11703
= 4229 11704
imp 11705 89
all 11706
imp 11707 89
* 1 11704
+ 11709 4227
= 4236 11710
imp 11711 89
all 11712
imp 11713 89
imp 11714 89
imp 11708 11715
imp 11716 89
* 6731 1222
s 11718
= 4249 11719
imp 11720 89
all 11721
imp 11722 89
* 1 11719
+ 11724 4247
= 3851 11725
imp 11726 89
all 11727
imp 11728 89
imp 11729 89
imp 11723 11730
imp 11731 89
= 4264 6733
imp 11733 89
all 11734
imp 11735 89
+ 6738 4262
= 1169 11737
imp 11738 89
all 11739
imp 11740 89
imp 11741 89
imp 11736 11742
imp 11743 89
imp 11744 89
imp 11732 11745
imp 11746 89
imp 11747 89
imp 11717 11748
imp 11749 89
imp 11750 89
all 11751
* 2525 1169
s 11753
= 169 11754
imp 11755 89
all 11756
imp 11757 89
* 1 11754
+ 11759 17
= 1222 11760
imp 11761 89
all 11762
imp 11763 89
imp 11764 89
imp 11758 11765
imp 11766 89
* 2525 3851
s 11768
= 722 11769
imp 11770 89
all 11771
imp 11772 89
* 1 11769
+ 11774 112
= 4043 11775
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
imp 11773 11780
imp 11781 89
= 2698 1179
imp 11783 89
all 11784
imp 11785 89
= 3224 1186
imp 11787 89
all 11788
imp 11789 89
* 2924 4043
s 11791
= 619 11792
imp 11793 89
all 11794
imp 11795 89
* 1 11792
+ 11797 127
= 4236 11798
imp 11799 89
all 11800
imp 11801 89
imp 11802 89
imp 11796 11803
imp 11804 89
* 2924 1222
s 11806
= 722 11807
imp 11808 89
all 11809
imp 11810 89
* 1 11807
+ 11812 112
= 3851 11813
imp 11814 89
all 11815
imp 11816 89
imp 11817 89
imp 11811 11818
imp 11819 89
= 7 7245
imp 11821 89
all 11822
imp 11823 89
+ 7250 5
= 1169 11825
imp 11826 89
all 11827
imp 11828 89
imp 11829 89
imp 11824 11830
imp 11831 89
* 1186 252
+ 5 11833
s 11834
+ 11835 1
* 6854 4236
s 11837
= 11836 11838
imp 11839 89
all 11840
imp 11841 89
* 1 11838
+ 11843 11834
= 4426 11844
imp 11845 89
all 11846
imp 11847 89
imp 11848 89
imp 11842 11849
imp 11850 89
* 1186 127
+ 5 11852
s 11853
+ 11854 1
* 6854 3851
s 11856
= 11855 11857
imp 11858 89
all 11859
imp 11860 89
* 1 11857
+ 11862 11853
= 4043 11863
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
imp 11861 11868
imp 11869 89
* 17 1186
s 11871
+ 11872 1
= 11873 6856
imp 11874 89
all 11875
imp 11876 89
+ 6861 11871
= 1222 11878
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
imp 11877 11883
imp 11884 89
imp 11885 89
imp 11870 11886
imp 11887 89
imp 11888 89
imp 11851 11889
imp 11890 89
imp 11891 89
all 11892
imp 11893 89
imp 11832 11894
imp 11820 11895
imp 11805 11896
imp 11790 11897
+ 3003 1
= 11899 1162
imp 11900 89
all 11901
imp 11902 89
* 3003 4236
s 11904
= 1754 11905
imp 11906 89
all 11907
imp 11908 89
* 1 11905
+ 11910 252
= 4426 11911
imp 11912 89
all 11913
imp 11914 89
imp 11915 89
imp 11909 11916
imp 11917 89
* 3003 3851
s 11919
= 169 11920
imp 11921 89
all 11922
imp 11923 89
* 1 11920
+ 11925 17
= 4043 11926
imp 11927 89
all 11928
imp 11929 89
imp 11930 89
imp 11924 11931
imp 11932 89
= 7 7275
imp 11934 89
all 11935
imp 11936 89
+ 7280 5
= 1222 11938
imp 11939 89
all 11940
imp 11941 89
imp 11942 89
imp 11937 11943
imp 11944 89
* 1162 569
+ 5 11946
s 11947
+ 11948 1
s 4331
* 11950 4426
s 11951
= 11949 11952
imp 11953 89
all 11954
imp 11955 89
* 1 11952
+ 11957 11947
= 4617 11958
imp 11959 89
all 11960
imp 11961 89
imp 11962 89
imp 11956 11963
imp 11964 89
* 1162 112
+ 5 11966
s 11967
+ 11968 1
* 11950 4043
s 11970
= 11969 11971
imp 11972 89
all 11973
imp 11974 89
* 1 11971
+ 11976 11967
= 4236 11977
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
imp 11975 11982
imp 11983 89
* 17 1162
s 11985
+ 11986 1
* 11950 1222
s 11988
= 11987 11989
imp 11990 89
all 11991
imp 11992 89
* 1 11989
+ 11994 11985
= 3851 11995
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
imp 11993 12000
imp 12001 89
imp 12002 89
imp 11984 12003
imp 12004 89
imp 12005 89
imp 11965 12006
imp 12007 89
imp 12008 89
all 12009
imp 12010 89
imp 11945 12011
imp 11933 12012
imp 11918 12013
imp 11903 12014
all 12015
+ 4331 1
= 12017 1169
imp 12018 89
all 12019
imp 12020 89
* 4331 4426
s 12022
= 722 12023
imp 12024 89
all 12025
imp 12026 89
* 1 12023
+ 12028 112
= 4617 12029
imp 12030 89
all 12031
imp 12032 89
imp 12033 89
imp 12027 12034
imp 12035 89
* 4331 4043
s 12037
= 169 12038
imp 12039 89
all 12040
imp 12041 89
* 1 12038
+ 12043 17
= 4236 12044
imp 12045 89
all 12046
imp 12047 89
imp 12048 89
imp 12042 12049
imp 12050 89
* 4331 1222
s 12052
= 7 12053
imp 12054 89
all 12055
imp 12056 89
* 1 12053
+ 12058 5
= 3851 12059
imp 12060 89
all 12061
imp 12062 89
imp 12063 89
imp 12057 12064
imp 12065 89
* 1169 127
+ 5 12067
s 12068
+ 12069 1
s 976
s 12071
* 12072 4617
s 12073
= 12070 12074
imp 12075 89
all 12076
imp 12077 89
* 1 12074
+ 12079 12068
= 4791 12080
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
imp 12078 12085
imp 12086 89
* 1169 112
+ 5 12088
s 12089
+ 12090 1
* 12072 4236
s 12092
= 12091 12093
imp 12094 89
all 12095
imp 12096 89
* 1 12093
+ 12098 12089
= 4426 12099
imp 12100 89
all 12101
imp 12102 89
imp 12103 89
imp 12097 12104
imp 12105 89
* 17 1169
s 12107
+ 12108 1
* 12072 3851
s 12110
= 12109 12111
imp 12112 89
all 12113
imp 12114 89
* 1 12111
+ 12116 12107
= 4043 12117
imp 12118 89
all 12119
imp 12120 89
imp 12121 89
imp 12115 12122
imp 12123 89
imp 12124 89
imp 12106 12125
imp 12126 89
imp 12127 89
imp 12087 12128
imp 12129 89
imp 12130 89
all 12131
imp 12132 89
imp 12066 12133
imp 12051 12134
imp 12036 12135
imp 12021 12136
all 12137
all 12138
= 619 1222
imp 12140 89
all 12141
imp 12142 89
= 7 4188
imp 12144 89
all 12145
imp 12146 89
+ 4193 5
= 4043 12148
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
imp 12147 12153
imp 12154 89
* 1222 127
+ 5 12156
s 12157
+ 12158 1
= 12159 4932
imp 12160 89
all 12161
imp 12162 89
+ 4938 12157
= 4937 12164
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
imp 12163 12169
imp 12170 89
* 1222 112
+ 5 12172
s 12173
+ 12174 1
= 12175 4612
imp 12176 89
all 12177
imp 12178 89
+ 4618 12173
= 4617 12180
imp 12181 89
all 12182
imp 12183 89
imp 12184 89
imp 12179 12185
imp 12186 89
* 17 1222
s 12188
+ 12189 1
= 12190 4231
imp 12191 89
all 12192
imp 12193 89
+ 4237 12188
= 4236 12195
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
imp 12194 12200
imp 12201 89
imp 12202 89
imp 12187 12203
imp 12204 89
imp 12205 89
imp 12171 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
imp 12155 12211
imp 4930 12212
imp 4918 12213
imp 12143 12214
all 12215
all 12216
all 12217
spec 12218 569 2510
spec 12139 17 12219
spec 12016 5 12220
spec 11898 1 12221
mp 11786 12222 2510
mp 11782 12223 2510
mp 11767 12224 2510
mp 11666 12225 2510
* 127 976
+ 252 12227
= 569 12228
* 1 1015
+ 569 12230
= 576 12231
= 1754 6733
imp 12233 89
all 12234
imp 12235 89
+ 6738 252
= 1169 12237
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
imp 12236 12242
imp 12243 89
* 112 1186
s 12245
+ 12246 1
= 12247 6856
imp 12248 89
all 12249
imp 12250 89
+ 6861 12245
= 1222 12252
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
imp 12251 12257
imp 12258 89
= 4262 1
imp 7412 12260
imp 12259 12261
= 169 11989
imp 12263 89
all 12264
imp 12265 89
+ 11994 17
= 3851 12267
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
imp 12266 12272
imp 12273 89
= 7 11989
imp 12275 89
all 12276
imp 12277 89
+ 11994 5
= 3851 12279
imp 12280 89
all 12281
imp 12282 89
imp 12283 89
imp 12278 12284
imp 12285 89
imp 12286 104
imp 12274 12287
all 12288
* 356 3851
s 12290
= 169 12291
imp 12292 89
all 12293
imp 12294 89
* 1 12291
+ 12296 17
= 4043 12297
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
imp 12295 12302
imp 12303 89
= 7 12291
imp 12305 89
all 12306
imp 12307 89
+ 12296 5
= 4043 12309
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
imp 12308 12314
imp 12315 89
imp 12316 104
imp 12304 12317
all 12318
all 12319
= 4236 519
imp 12321 89
all 12322
imp 12323 89
imp 12324 89
imp 517 12325
imp 12326 89
= 4236 674
imp 12328 89
all 12329
imp 12330 89
imp 12331 89
imp 673 12332
imp 12333 89
imp 12334 104
imp 12327 12335
all 12336
all 12337
all 12338
spec 687 1162 2510
spec 12339 1186 12340
spec 12320 2525 12341
spec 12289 2751 12342
spec 12262 127 12343
mp 11744 12344 2510
mp 12244 12345 2510
* 4262 1015
+ 1 12347
= 576 12348
+ 1 7154
= 2687 11719
imp 12351 89
all 12352
imp 12353 89
+ 11724 569
= 3851 12355
imp 12356 89
all 12357
imp 12358 89
imp 12359 89
imp 12354 12360
imp 12361 89
+ 17 11852
s 12363
+ 12364 1
= 12365 11857
imp 12366 89
all 12367
imp 12368 89
+ 11862 12363
= 4043 12370
imp 12371 89
all 12372
imp 12373 89
imp 12374 89
imp 12369 12375
imp 12376 89
= 7 11857
imp 12378 89
all 12379
imp 12380 89
+ 11862 5
= 4043 12382
imp 12383 89
all 12384
imp 12385 89
imp 12386 89
imp 12381 12387
imp 12388 89
= 4247 1
imp 12389 12390
imp 12377 12391
= 169 11971
imp 12393 89
all 12394
imp 12395 89
+ 11976 17
= 4236 12397
imp 12398 89
all 12399
imp 12400 89
imp 12401 89
imp 12396 12402
imp 12403 89
= 7 11971
imp 12405 89
all 12406
imp 12407 89
+ 11976 5
= 4236 12409
imp 12410 89
all 12411
imp 12412 89
imp 12413 89
imp 12408 12414
imp 12415 89
imp 12416 104
imp 12404 12417
all 12418
* 356 4236
s 12420
= 169 12421
imp 12422 89
all 12423
imp 12424 89
* 1 12421
+ 12426 17
= 4426 12427
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
imp 12425 12432
imp 12433 89
= 7 12421
imp 12435 89
all 12436
imp 12437 89
+ 12426 5
= 4426 12439
imp 12440 89
all 12441
imp 12442 89
imp 12443 89
imp 12438 12444
imp 12445 89
imp 12446 104
imp 12434 12447
all 12448
all 12449
= 4617 519
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
imp 517 12455
imp 12456 89
= 4617 674
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
imp 673 12462
imp 12463 89
imp 12464 104
imp 12457 12465
all 12466
all 12467
all 12468
spec 687 1222 2510
spec 12469 1169 12470
spec 12450 2525 12471
spec 12419 12350 12472
spec 12392 252 12473
mp 11732 12474 2510
mp 12362 12475 2510
+ 4247 12347
= 1 12477
+ 1 4053
= 2698 11704
imp 12480 89
all 12481
imp 12482 89
+ 11709 576
= 4236 12484
imp 12485 89
all 12486
imp 12487 89
imp 12488 89
imp 12483 12489
imp 12490 89
+ 17 11833
s 12492
+ 12493 1
= 12494 11838
imp 12495 89
all 12496
imp 12497 89
+ 11843 12492
= 4426 12499
imp 12500 89
all 12501
imp 12502 89
imp 12503 89
imp 12498 12504
imp 12505 89
= 7 11838
imp 12507 89
all 12508
imp 12509 89
+ 11843 5
= 4426 12511
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
imp 12510 12516
imp 12517 89
= 4227 1
imp 12518 12519
imp 12506 12520
= 169 11952
imp 12522 89
all 12523
imp 12524 89
+ 11957 17
= 4617 12526
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
imp 12525 12531
imp 12532 89
= 7 11952
imp 12534 89
all 12535
imp 12536 89
+ 11957 5
= 4617 12538
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
imp 12537 12543
imp 12544 89
imp 12545 104
imp 12533 12546
all 12547
* 356 4617
s 12549
= 169 12550
imp 12551 89
all 12552
imp 12553 89
* 1 12550
+ 12555 17
= 4791 12556
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
imp 12554 12561
imp 12562 89
= 7 12550
imp 12564 89
all 12565
imp 12566 89
+ 12555 5
= 4791 12568
imp 12569 89
all 12570
imp 12571 89
imp 12572 89
imp 12567 12573
imp 12574 89
imp 12575 104
imp 12563 12576
all 12577
all 12578
= 4937 519
imp 12580 89
all 12581
imp 12582 89
imp 12583 89
imp 517 12584
imp 12585 89
= 4937 674
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
imp 673 12591
imp 12592 89
imp 12593 104
imp 12586 12594
all 12595
all 12596
all 12597
spec 687 4043 2510
spec 12598 3851 12599
spec 12579 2525 12600
spec 12548 12479 12601
spec 12521 569 12602
mp 11717 12603 2510
mp 12491 12604 2510
+ 5 6965
= 12606 12477
+ 17 2423
= 169 7245
imp 12609 89
all 12610
imp 12611 89
+ 7250 17
= 1169 12613
imp 12614 89
all 12615
imp 12616 89
imp 12617 89
imp 12612 12618
imp 12619 89
= 619 11920
imp 12621 89
all 12622
imp 12623 89
+ 11925 127
= 4043 12625
imp 12626 89
all 12627
imp 12628 89
imp 12629 89
imp 12624 12630
imp 12631 89
+ 112 12230
= 127 12633
imp 11945 12634
imp 12632 12635
imp 11918 12636
= 2687 12023
imp 12638 89
all 12639
imp 12640 89
+ 12028 569
= 4617 12642
imp 12643 89
all 12644
imp 12645 89
imp 12646 89
imp 12641 12647
imp 12648 89
* 1 1179
+ 5 12650
= 252 12651
imp 12066 12652
imp 12051 12653
imp 12649 12654
all 12655
* 12071 4617
s 12657
= 722 12658
imp 12659 89
all 12660
imp 12661 89
* 1 12658
+ 12663 112
= 4791 12664
imp 12665 89
all 12666
imp 12667 89
imp 12668 89
imp 12662 12669
imp 12670 89
* 12071 4236
s 12672
= 169 12673
imp 12674 89
all 12675
imp 12676 89
* 1 12673
+ 12678 17
= 4426 12679
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
imp 12677 12684
imp 12685 89
* 12071 3851
s 12687
= 7 12688
imp 12689 89
all 12690
imp 12691 89
* 1 12688
+ 12693 5
= 4043 12694
imp 12695 89
all 12696
imp 12697 89
imp 12698 89
imp 12692 12699
imp 12700 89
* 1 1186
+ 5 12702
= 17 12703
imp 12701 12704
imp 12686 12705
imp 12671 12706
all 12707
all 12708
= 7312 1186
imp 12710 89
all 12711
imp 12712 89
= 7323 3003
imp 12714 89
all 12715
imp 12716 89
= 11899 5
imp 12718 89
all 12719
imp 12720 89
imp 12721 7331
imp 12717 12722
+ 969 1
= 12724 17
imp 12725 89
all 12726
imp 12727 89
= 12724 5
imp 12729 89
all 12730
imp 12731 89
imp 108 12732
imp 12728 12733
all 12734
spec 125 576 2510
spec 12735 2525 12736
spec 12723 1179 12737
spec 102 576 2510
mp 7316 12738 12739
mp 11790 12740 2510
mp 12713 2510 12741
spec 12709 112 12742
spec 12656 17 12743
spec 12637 5 12744
mp 11805 12745 2510
mp 11820 12746 2510
mp 12620 12747 2510
subst 1799 112 12608 12748 7347
+ 112 4069
* 1179 12750
+ 5 12751
= 12752 1
* 976 1015
* 5 12754
+ 12755 4069
+ 1 12756
* 2751 976
+ 12350 12758
= 12477 1
+ 1 4069
+ 12761 12755
* 112 1179
+ 5 12763
* 1015 1179
* 17 12765
+ 12764 12766
= 12767 1
+ 4069 12755
+ 1 12769
+ 12763 12766
+ 5 12771
= 12772 8
+ 12763 1
+ 1 12763
= 12774 12775
spec 15 4069 2510
spec 12776 12755 12777
refl 12770
law 12779
subst 12773 12769 12756 12778 12780
+ 12764 1
+ 5 12774
= 12782 12783
spec 23 1 2510
spec 22 4069 12785
spec 12784 12755 12786
subst 12768 12770 12757 12781 12787
+ 12761 12758
+ 12764 12347
= 12790 12782
= 12347 1
* 1015 976
* 5 12793
* 1179 1015
* 17 12795
= 12796 70
= 6965 12650
spec 66 1015 2510
spec 12798 976 12799
refl 12794
law 12801
subst 12797 12793 12754 12800 12802
* 4262 1
* 17 6965
= 12804 12805
* 148 1
* 112 59
= 12807 12808
all 12809
spec 86 5 2510
spec 12810 1015 12811
spec 12806 976 12812
subst 12792 12794 12755 12803 12813
refl 12789
law 12815
subst 12791 12758 12755 12814 12816
= 12477 12348
= 4247 8
spec 12798 17 12799
refl 12350
law 12821
subst 12819 7154 4069 12820 12822
refl 12759
law 12824
subst 12818 12350 12761 12823 12825
subst 12760 12789 12762 12817 12826
subst 12760 12762 12757 12788 12827
subst 12478 12759 12757 12828 12825
= 12752 8
* 1015 12608
= 12751 1
+ 2423 17
* 1015 12833
+ 4069 112
* 1179 12835
= 12836 1
* 1015 2423
+ 12838 7154
* 1179 4069
+ 12840 4246
= 12841 1
+ 12755 7154
+ 12766 4246
+ 12766 1
= 12844 12845
refl 12843
law 12847
subst 12846 7154 4069 12820 12848
+ 1 4246
= 12841 12850
= 12840 1
* 1015 5
* 12853 976
* 1179 17
* 12855 1015
= 12856 12230
spec 12798 5 12799
refl 12854
law 12859
subst 12857 12853 2751 12858 12860
= 1 12856
* 12855 1
* 1179 70
= 12863 12864
* 1186 5
* 12866 1
* 1186 59
= 12867 12868
all 12869
spec 86 1015 2510
spec 12870 5 12871
spec 12865 976 12872
subst 12862 12854 12838 12873 12860
subst 12852 12854 12758 12861 12874
subst 12852 12758 12794 12813 12875
subst 12852 12794 12755 12803 12876
refl 12839
law 12878
subst 12851 12838 12755 12877 12879
subst 12842 12843 12756 12849 12880
+ 4069 1
* 1179 12882
+ 12840 6965
= 12883 12884
* 1186 8
* 1186 1
+ 12866 12887
= 12886 12888
all 12889
spec 74 1015 2510
spec 12890 2423 12891
spec 12885 17 12892
subst 12837 12839 12756 12881 12893
= 12751 6965
spec 9887 2423 9888
refl 12831
law 12897
subst 12895 12608 12833 12896 12898
subst 12832 12834 12756 12894 12899
+ 1 12831
refl 12901
law 12902
subst 12830 12831 12756 12900 12903
subst 12753 12757 12759 12829 12904
subst 12607 12608 112 12749 12905
subst 12478 12479 569 12605 12906
subst 12349 12350 252 12476 12907
subst 12232 2751 127 12346 12908
intro 12909
mp 11744 2510 2510
intro 12911
intro 12912
mp 11746 2510 12913
intro 12914
dne 12915
mp 11744 12910 12916
intro 12917
mp 11732 2510 2510
intro 12919
intro 12920
mp 11746 2510 12921
intro 12922
dne 12923
mp 11732 12918 12924
intro 12925
mp 11747 2510 2510
intro 12927
intro 12928
mp 11749 2510 12929
intro 12930
dne 12931
mp 11747 12926 12932
intro 12933
mp 11717 2510 2510
intro 12935
intro 12936
mp 11749 2510 12937
intro 12938
dne 12939
mp 11717 12934 12940
intro 12941
mp 11750 12942 2510
mp 12229 2510 12943
intro 12944
gen 12945
mp 11752 12226 12946
intro 12947
dne 12948
mp 11702 2510 12949
intro 12950
gen 12951
mp 11668 11700 12952
intro 12953
dne 12954
mp 11654 2510 12955
intro 12956
gen 12957
mp 11620 11652 12958
intro 12959
dne 12960
mp 11606 2510 12961
intro 12962
gen 12963
mp 11572 11604 12964
intro 12965
dne 12966
intro 12967
intro 12968
intro 12969
gen 12970
gen 12971
gen 12972
intro 12973
intro 12974
gen 12975
mp 11315 11555 12976
mp 11196 11264 12977
intro 12978
intro 12979
intro 12980
intro 12981
intro 12982
intro 12983
intro 12984
gen 12985
gen 12986
gen 12987
gen 12988
gen 12989
gen 12990
gen 12991
gen 12992
gen 12993
gen 12994
gen 12995
gen 12996
mp 1307 11186 12997
intro 12998
imp 1000 186
imp 985 13000
all 13001
all 13002
imp 6193 13003
all 13004
imp 2178 3158
imp 6210 13006
imp 1157 186
imp 1142 13008
all 13009
spec 13004 112 2510
mp 6219 13011 6221
spec 13010 5 13012
spec 13007 1 13013
mp 949 13014 2510
mp 964 13015 2510
intro 13016
imp 6254 186
imp 6239 13018
all 13019
all 13020
imp 1647 13021
imp 13004 13022
all 13023
imp 5403 186
imp 6277 13025
all 13026
all 13027
imp 6265 13028
ind 13004
imp 6306 11354
imp 3752 13031
spec 6323 51 6361
spec 13032 1 13033
mp 1112 13034 2510
mp 5403 13035 2510
= 7 51
imp 13037 89
all 13038
imp 13039 89
imp 6390 5377
imp 2103 13041
spec 6419 0 6472
spec 13042 5 13043
mp 1100 13044 2510
mp 6277 13045 2510
subst 13040 0 5 13046 3123
subst 3158 51 1 13036 13047
intro 13048
intro 13049
gen 13050
gen 13051
intro 13052
mp 13029 13030 13053
= 722 17
imp 13055 89
all 13056
imp 13057 89
* 5654 1179
s 13059
= 2250 13060
imp 13061 89
all 13062
imp 13063 89
* 1 13060
+ 13065 2248
= 1186 13066
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
imp 13064 13071
imp 13072 89
* 5654 976
s 13074
= 2268 13075
imp 13076 89
all 13077
imp 13078 89
* 1 13075
+ 13080 2266
= 1015 13081
imp 13082 89
all 13083
imp 13084 89
imp 13085 89
imp 13079 13086
imp 13087 89
imp 13088 89
imp 13073 13089
imp 13090 89
imp 13091 89
imp 1847 13092
imp 13093 89
imp 13094 89
all 13095
= 7 969
imp 13097 89
all 13098
imp 13099 89
= 1214 6602
imp 13101 89
all 13102
imp 13103 89
+ 6607 1212
= 1162 13105
imp 13106 89
all 13107
imp 13108 89
imp 13109 89
imp 13104 13110
imp 13111 89
= 1253 6617
imp 13113 89
all 13114
imp 13115 89
+ 6622 1251
= 1179 13117
imp 13118 89
all 13119
imp 13120 89
imp 13121 89
imp 13116 13122
imp 13123 89
imp 13124 89
imp 13112 13125
imp 13126 89
imp 13127 89
imp 13100 13128
imp 13129 89
imp 13130 89
all 13131
imp 13132 89
imp 6694 13133
imp 6682 13134
imp 6667 13135
= 3864 6733
imp 13137 89
all 13138
imp 13139 89
+ 6738 3862
= 1169 13141
imp 13142 89
all 13143
imp 13144 89
imp 13145 89
imp 13140 13146
imp 13147 89
= 3879 6748
imp 13149 89
all 13150
imp 13151 89
+ 6753 3877
= 1186 13153
imp 13154 89
all 13155
imp 13156 89
imp 13157 89
imp 13152 13158
imp 13159 89
imp 13160 89
imp 13148 13161
imp 13162 89
imp 13163 89
imp 6570 13164
imp 13165 89
imp 13166 89
all 13167
imp 13168 89
imp 6810 13169
imp 6798 13170
imp 6783 13171
all 13172
* 857 1169
s 13174
= 4056 13175
imp 13176 89
all 13177
imp 13178 89
* 1 13175
+ 13180 4054
= 1222 13181
imp 13182 89
all 13183
imp 13184 89
imp 13185 89
imp 13179 13186
imp 13187 89
* 857 1186
s 13189
= 4071 13190
imp 13191 89
all 13192
imp 13193 89
* 1 13190
+ 13195 4069
= 1162 13196
imp 13197 89
all 13198
imp 13199 89
imp 13200 89
imp 13194 13201
imp 13202 89
imp 13203 89
imp 13188 13204
imp 13205 89
imp 13206 89
imp 6700 13207
imp 13208 89
imp 13209 89
all 13210
imp 13211 89
imp 6937 13212
imp 6922 13213
imp 6907 13214
all 13215
all 13216
spec 13217 127 2510
spec 13173 5 13218
spec 13136 1 13219
mp 6663 13220 2510
mp 6659 13221 2510
mp 6529 13222 2510
= 1754 127
imp 13224 89
all 13225
imp 13226 89
= 619 13075
imp 13228 89
all 13229
imp 13230 89
+ 13080 127
= 1015 13232
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
imp 13231 13237
imp 13238 89
= 10090 6617
imp 13240 89
all 13241
imp 13242 89
+ 6622 7196
= 1179 13244
imp 13245 89
all 13246
imp 13247 89
imp 13248 89
imp 13243 13249
imp 13250 89
= 2266 1
imp 6630 13252
imp 13251 13253
all 7067
* 356 1186
s 13256
= 169 13257
imp 13258 89
all 13259
imp 13260 89
* 1 13257
+ 13262 17
= 1162 13263
imp 13264 89
all 13265
imp 13266 89
imp 13267 89
imp 13261 13268
imp 13269 89
= 7 13257
imp 13271 89
all 13272
imp 13273 89
+ 13262 5
= 1162 13275
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
imp 13274 13280
imp 13281 89
imp 13282 104
imp 13270 13283
all 13284
all 13285
= 1169 519
imp 13287 89
all 13288
imp 13289 89
imp 13290 89
imp 517 13291
imp 13292 89
= 1169 674
imp 13294 89
all 13295
imp 13296 89
imp 13297 89
imp 673 13298
imp 13299 89
imp 13300 104
imp 13293 13301
all 13302
all 13303
all 13304
spec 687 976 2510
spec 13305 969 13306
spec 13286 620 13307
spec 13255 1396 13308
spec 13254 112 13309
mp 13088 13310 2510
mp 13239 13311 2510
= 7 7196
imp 13313 89
all 13314
imp 13315 89
+ 1 5578
= 1754 13060
imp 13318 89
all 13319
imp 13320 89
+ 13065 252
= 1186 13322
imp 13323 89
all 13324
imp 13325 89
imp 13326 89
imp 13321 13327
imp 13328 89
= 7 6602
imp 13330 89
all 13331
imp 13332 89
+ 6607 5
= 1162 13334
imp 13335 89
all 13336
imp 13337 89
imp 13338 89
imp 13333 13339
imp 13340 89
= 2248 1
imp 13341 13342
imp 6615 13343
= 169 6733
imp 13345 89
all 13346
imp 13347 89
+ 6738 17
= 1169 13349
imp 13350 89
all 13351
imp 13352 89
imp 13353 89
imp 13348 13354
imp 13355 89
imp 7386 104
imp 13356 13357
all 13358
* 356 1169
s 13360
= 169 13361
imp 13362 89
all 13363
imp 13364 89
* 1 13361
+ 13366 17
= 1222 13367
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
imp 13365 13372
imp 13373 89
= 7 13361
imp 13375 89
all 13376
imp 13377 89
+ 13366 5
= 1222 13379
imp 13380 89
all 13381
imp 13382 89
imp 13383 89
imp 13378 13384
imp 13385 89
imp 13386 104
imp 13374 13387
all 13388
all 13389
= 3851 519
imp 13391 89
all 13392
imp 13393 89
imp 13394 89
imp 517 13395
imp 13396 89
= 3851 674
imp 13398 89
all 13399
imp 13400 89
imp 13401 89
imp 673 13402
imp 13403 89
imp 13404 104
imp 13397 13405
all 13406
all 13407
all 13408
spec 687 1179 2510
spec 13409 1015 13410
spec 13390 620 13411
spec 13359 13317 13412
spec 13344 127 13413
mp 13073 13414 2510
mp 13329 13415 2510
* 356 780
+ 13417 1
= 13418 2266
imp 13419 89
all 13420
imp 13421 89
= 2250 13417
imp 13423 89
all 13424
imp 13425 89
= 6599 2213
imp 13427 89
all 13428
imp 13429 89
+ 2213 1
= 13431 5
imp 13432 89
all 13433
imp 13434 89
= 6599 5
imp 13436 89
all 13437
imp 13438 89
imp 13435 13439
imp 13430 13440
+ 112 6727
s 13442
+ 13443 1
= 13444 17
imp 13445 89
all 13446
imp 13447 89
= 13444 5
imp 13449 89
all 13450
imp 13451 89
imp 108 13452
imp 13448 13453
all 13454
s 13317
spec 125 13456 2510
spec 13455 774 13457
spec 13441 1396 13458
= 2250 2249
imp 13460 89
all 13461
imp 13462 89
= 6599 6598
imp 13464 89
all 13465
imp 13466 89
imp 13439 13439
imp 13467 13468
spec 13455 13456 13457
spec 13469 774 13470
= 13456 13456
= 2249 1
imp 13473 13439
spec 110 13456 2510
spec 13474 13456 13475
refl 13456
law 13477
mp 13472 13476 13478
mp 13463 13471 13479
+ 780 2247
+ 13481 1
= 13482 13417
imp 13483 89
all 13484
imp 13485 89
= 2250 13481
imp 13487 89
all 13488
imp 13489 89
+ 969 1211
= 6599 13491
imp 13492 89
all 13493
imp 13494 89
+ 13491 1
= 13496 5
imp 13497 89
all 13498
imp 13499 89
imp 13500 13439
imp 13495 13501
+ 747 5578
spec 13455 13503 13457
spec 13502 774 13504
+ 2247 1
= 13506 2247
imp 13507 89
all 13508
imp 13509 89
+ 1211 1
= 13511 5
imp 13512 89
all 13513
imp 13514 89
+ 969 5
= 6599 13516
imp 13517 89
all 13518
imp 13519 89
imp 13515 13520
imp 2920 13521
= 722 976
imp 13523 89
all 13524
imp 13525 89
+ 112 17
s 13527
+ 13528 1
+ 976 5
= 13529 13530
imp 13531 89
all 13532
imp 13533 89
imp 108 13534
imp 13526 13535
all 13536
spec 903 1 2510
spec 902 747 13538
spec 13537 5578 13539
spec 13522 5578 13540
mp 1847 13541 2510
spec 92 5578 2510
mp 13510 13542 13543
mp 13490 13505 13544
= 13503 774
= 13481 1
imp 13547 13500
spec 110 13503 2510
spec 13548 774 13549
* 17 747
+ 13551 747
= 1 13417
= 13417 1
* 9860 747
* 9862 780
= 13556 1
+ 747 13551
+ 1 780
= 7323 13559
spec 15 747 2510
spec 13560 13551 13561
+ 2104 13551
+ 1086 10054
+ 1 10054
= 13564 13565
spec 56 747 2510
refl 13563
law 13568
subst 13566 2104 747 13567 13569
* 9862 1
+ 55 311
= 13571 13572
+ 51 5
* 13574 1
+ 55 59
= 13575 13576
all 13577
spec 80 51 2510
spec 13578 17 13579
spec 13573 747 13580
subst 13557 13563 13558 13570 13581
subst 13557 13558 13552 13562 13582
* 1 780
= 13417 13584
refl 774
law 13586
subst 13585 168 9860 9905 13587
subst 13554 13555 13552 13583 13588
subst 13553 774 13552 13589 13587
= 13481 7323
* 780 1
= 13592 13584
spec 66 747 2510
spec 13593 17 13594
refl 13503
law 13596
subst 13591 5578 13551 13595 13597
subst 13547 13558 13552 13562 13598
subst 13547 13552 774 13590 13599
mp 13546 13550 13600
mp 13486 13545 13601
mp 13426 13480 13602
mp 13426 13459 13603
= 7323 780
imp 13605 89
all 13606
imp 13607 89
= 13431 148
imp 13609 89
all 13610
imp 13611 89
imp 12732 13612
imp 892 13613
+ 10547 1
= 13615 1648
imp 13616 89
all 13617
imp 13618 89
imp 108 13619
imp 13227 13620
all 13621
* 846 17
+ 13623 1
= 13624 148
imp 13625 89
all 13626
imp 13627 89
imp 108 13628
imp 3217 13629
all 13630
all 13631
spec 157 168 2510
spec 13632 5 13633
spec 13622 747 13634
spec 13614 747 13635
= 169 1114
imp 13637 89
all 13638
imp 13639 89
+ 1119 17
= 1015 13641
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
imp 13640 13646
imp 13647 89
imp 6810 2481
imp 7243 13649
imp 7270 186
imp 12620 13651
all 13652
= 2912 969
imp 13654 89
all 13655
imp 13656 89
= 2912 846
imp 13658 89
all 13659
imp 13660 89
= 2975 5
imp 13662 89
all 13663
imp 13664 89
imp 2706 13665
imp 7311 13666
= 7312 17
imp 13668 89
all 13669
imp 13670 89
imp 108 7320
imp 13671 13672
all 13673
spec 125 252 2510
spec 13674 620 13675
spec 13667 780 13676
spec 102 252 2510
mp 13661 13677 13678
mp 6667 13679 2510
mp 13657 2510 13680
spec 13653 17 13681
spec 13650 5 13682
mp 6682 13683 2510
mp 13648 13684 2510
mp 13058 13636 13685
spec 92 747 2510
mp 13608 13686 13687
mp 13422 13604 13688
subst 13316 13317 127 13416 13689
subst 2695 1396 112 13312 13690
intro 13691
mp 13088 2510 2510
intro 13693
intro 13694
mp 13090 2510 13695
intro 13696
dne 13697
mp 13088 13692 13698
intro 13699
mp 13073 2510 2510
intro 13701
intro 13702
mp 13090 2510 13703
intro 13704
dne 13705
mp 13073 13700 13706
intro 13707
mp 13091 2510 2510
intro 13709
intro 13710
mp 13093 2510 13711
intro 13712
dne 13713
mp 13091 13708 13714
intro 13715
mp 1847 2510 2510
intro 13717
intro 13718
mp 13093 2510 13719
intro 13720
dne 13721
mp 1847 13716 13722
intro 13723
mp 13094 13724 2510
mp 13227 2510 13725
intro 13726
gen 13727
mp 13096 13223 13728
intro 13729
dne 13730
mp 892 2510 13731
intro 13732
gen 13733
mp 6531 6563 13734
intro 13735
dne 13736
mp 13058 2510 13737
intro 13738
gen 13739
mp 6485 6517 13740
intro 13741
dne 13742
intro 13743
intro 13744
gen 13745
gen 13746
intro 13747
intro 13748
gen 13749
mp 13024 13054 13750
mp 13005 13017 13751
intro 13752
intro 13753
intro 13754
intro 13755
intro 13756
gen 13757
gen 13758
gen 13759
gen 13760
gen 13761
gen 13762
gen 13763
gen 13764
mp 1070 12999 13765
intro 13766
+ 618 17
+ 13768 1
= 13769 135
imp 13770 89
all 13771
imp 13772 89
= 894 13768
imp 13774 89
all 13775
imp 13776 89
+ 9853 1
+ 620 112
= 13778 13779
imp 13780 89
all 13781
imp 13782 89
+ 13779 1
= 13784 5
imp 13785 89
all 13786
imp 13787 89
= 13778 5
imp 13789 89
all 13790
imp 13791 89
imp 13788 13792
imp 13783 13793
+ 1525 1
= 13795 17
imp 13796 89
all 13797
imp 13798 89
= 13795 5
imp 13800 89
all 13801
imp 13802 89
imp 108 13803
imp 13799 13804
all 13805
+ 356 5
s 135
spec 125 13808 2510
spec 13806 13807 13809
spec 13794 25 13810
= 13808 13807
= 893 1
imp 13813 13792
spec 110 13808 2510
spec 13814 13807 13815
= 1 13768
s 128
= 619 13818
spec 11 112 2510
spec 13819 5 13820
refl 13807
law 13822
subst 13817 13807 13808 13821 13823
mp 13812 13816 13824
mp 13777 13811 13825
= 13784 9939
imp 13827 89
all 13828
imp 13829 89
imp 121 13830
imp 13227 13831
= 2687 252
imp 13833 89
all 13834
imp 13835 89
+ 846 17
+ 13837 1
= 13838 532
imp 13839 89
all 13840
imp 13841 89
imp 108 13842
imp 13836 13843
all 13844
= 2698 112
imp 13846 89
all 13847
imp 13848 89
+ 2525 17
+ 13850 1
= 13851 135
imp 13852 89
all 13853
imp 13854 89
imp 108 13855
imp 13849 13856
all 13857
all 13858
spec 144 356 2510
spec 13859 17 13860
spec 13845 5 13861
spec 13832 1 13862
mp 892 13863 2510
mp 108 13864 2510
mp 13773 13826 13865
intro 13866
intro 13867
gen 13868
gen 13869
gen 13870
gen 13871
mp 904 13767 13872
intro 13873
* 127 569
s 13875
+ 13876 1
= 13877 2534
imp 13878 89
all 13879
imp 13880 89
+ 2539 13875
= 17 13882
imp 13883 89
all 13884
imp 13885 89
imp 13886 89
imp 13881 13887
imp 13888 89
imp 13889 89
imp 2532 13890
imp 13891 89
imp 13892 89
imp 232 13893
imp 13894 89
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
all 13899
imp 13900 89
* 252 576
s 13902
+ 13903 1
= 13904 10271
imp 13905 89
all 13906
imp 13907 89
+ 10276 13902
= 17 13909
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
imp 13908 13914
imp 13915 89
imp 13916 89
imp 10269 13917
imp 13918 89
imp 13919 89
imp 232 13920
imp 13921 89
imp 13922 89
all 13923
imp 13924 89
imp 13925 89
all 13926
imp 13927 89
imp 1971 251
imp 10266 13929
all 13930
all 13931
imp 13932 89
imp 13916 13933
imp 13934 89
imp 13935 89
all 13936
imp 13937 89
imp 13938 89
all 13939
imp 585 251
imp 10386 13941
all 13942
all 13943
imp 13944 89
imp 10404 13945
imp 13946 89
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
all 13951
imp 13952 89
* 17 127
= 780 749
imp 13955 89
all 13956
imp 13957 89
imp 13958 89
imp 746 13959
imp 13960 89
imp 13961 251
imp 740 13962
all 13963
all 13964
imp 13965 89
imp 736 13966
imp 13967 89
imp 13968 89
all 13969
imp 13970 89
imp 13971 89
all 13972
imp 13973 89
all 13974
all 13975
spec 772 5 2510
spec 13976 1 13977
spec 770 356 13978
spec 13953 13954 13979
* 569 747
s 13981
+ 13982 1
= 13983 10391
imp 13984 89
all 13985
imp 13986 89
+ 10396 13981
= 17 13988
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
imp 13987 13993
imp 13994 89
imp 13995 89
imp 10389 13996
imp 13997 89
imp 13998 89
imp 232 13999
imp 14000 89
imp 14001 89
all 14002
imp 14003 89
imp 14004 89
all 14005
imp 14006 89
= 169 4331
imp 14008 89
all 14009
imp 14010 89
imp 14011 2438
all 14012
all 14013
* 576 780
s 14015
+ 14016 1
* 6731 5
s 14018
= 14017 14019
imp 14020 89
all 14021
imp 14022 89
* 1 14019
+ 14024 14015
= 17 14025
imp 14026 89
all 14027
imp 14028 89
imp 14029 89
imp 14023 14030
imp 14031 89
imp 14032 89
imp 14014 14033
imp 14034 89
imp 14035 89
imp 232 14036
imp 14037 89
imp 14038 89
all 14039
imp 14040 89
imp 14041 89
all 14042
imp 14043 89
= 112 225
imp 14045 89
all 14046
imp 14047 89
imp 14048 89
imp 223 14049
imp 14050 89
= 252 2380
imp 14052 89
all 14053
imp 14054 89
imp 14055 89
imp 2379 14056
imp 14057 89
imp 10570 14058
imp 10386 14059
all 14060
all 14061
= 112 13988
imp 14063 89
all 14064
imp 14065 89
imp 14066 89
imp 13987 14067
imp 14068 89
imp 14069 89
imp 14062 14070
imp 14071 89
imp 14072 89
imp 14051 14073
imp 14074 89
imp 14075 89
all 14076
imp 14077 89
spec 14042 5 2510
spec 14076 1 2510
= 217 1941
imp 14081 89
all 14082
imp 14083 89
+ 1946 51
= 127 14085
imp 14086 89
all 14087
imp 14088 89
imp 14089 89
imp 14084 14090
imp 14091 89
= 289 846
imp 14093 89
all 14094
imp 14095 89
= 289 2525
imp 14097 89
all 14098
imp 14099 89
= 7 2037
imp 14101 89
all 14102
imp 14103 89
+ 2042 5
= 252 14105
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
imp 14104 14110
imp 14111 89
imp 14112 11013
imp 14100 14113
spec 13931 0 2510
spec 14114 51 14115
spec 293 252 2510
mp 14096 14116 14117
mp 14092 14118 2510
mp 232 2510 14119
= 5 576
imp 14121 89
= 1485 1976
imp 14123 89
all 14124
imp 14125 89
+ 1981 1483
= 569 14127
imp 14128 89
all 14129
imp 14130 89
imp 14131 89
imp 14126 14132
imp 14133 89
+ 256 1
= 14135 2924
imp 14136 89
all 14137
imp 14138 89
+ 2055 1
= 14140 3003
imp 14141 89
all 14142
imp 14143 89
* 2055 569
s 14145
= 7 14146
imp 14147 89
all 14148
imp 14149 89
* 1 14146
+ 14151 5
= 576 14152
imp 14153 89
all 14154
imp 14155 89
imp 14156 89
imp 14150 14157
imp 14158 89
* 2055 127
s 14160
= 7 14161
imp 14162 89
all 14163
imp 14164 89
* 1 14161
+ 14166 5
= 252 14167
imp 14168 89
all 14169
imp 14170 89
imp 14171 89
imp 14165 14172
imp 14173 89
imp 14159 14174
imp 14144 14175
* 1 747
imp 756 1971
imp 14011 14178
all 14179
spec 14180 6 2510
spec 14176 14177 14181
= 14140 6
imp 14183 89
all 14184
imp 14185 89
imp 3158 14186
spec 175 6 2510
spec 14187 576 14188
mp 1563 14189 2510
mp 14139 14182 14190
= 2375 14146
imp 14192 89
all 14193
imp 14194 89
+ 14151 2373
= 576 14196
imp 14197 89
all 14198
imp 14199 89
imp 14200 89
imp 14195 14201
imp 14202 89
imp 5909 14203
imp 7826 14204
* 256 576
s 14206
= 2425 14207
imp 14208 89
all 14209
imp 14210 89
* 1 14207
+ 14212 2423
= 747 14213
imp 14214 89
all 14215
imp 14216 89
imp 14217 89
imp 14211 14218
imp 14219 89
imp 756 14220
imp 2920 14221
all 14222
spec 14223 5 2510
spec 14205 1 14224
mp 1563 14225 2510
all 14180
= 169 12071
imp 14228 89
all 14229
imp 14230 89
imp 14231 790
all 14232
all 14233
= 722 3003
imp 14235 89
all 14236
imp 14237 89
imp 681 5909
imp 14238 14239
imp 14234 14240
s 1015
= 169 14242
imp 14243 89
all 14244
imp 14245 89
imp 5577 756
imp 14246 14247
all 14248
all 14249
imp 1971 756
imp 14011 14251
imp 14250 14252
all 14253
* 168 969
s 14255
= 7 14256
imp 14257 89
all 14258
imp 14259 89
* 1 14256
+ 14261 5
= 976 14262
imp 14263 89
all 14264
imp 14265 89
imp 14266 89
imp 14260 14267
imp 14268 89
imp 14269 789
imp 568 14270
all 14271
all 14272
imp 585 789
imp 797 14274
imp 14273 14275
all 14276
all 14277
= 969 578
imp 14279 89
all 14280
imp 14281 89
imp 14282 89
imp 575 14283
imp 14284 89
imp 6546 14285
imp 568 14286
all 14287
all 14288
= 747 700
imp 14290 89
all 14291
imp 14292 89
imp 14293 89
imp 698 14294
imp 14295 89
imp 14296 5577
imp 797 14297
imp 14289 14298
all 14299
all 14300
all 14301
imp 6500 585
imp 568 14303
all 14304
all 14305
imp 804 14269
imp 797 14307
imp 14306 14308
all 14309
all 14310
all 14311
all 14312
= 1186 782
imp 14314 89
all 14315
imp 14316 89
imp 14317 89
imp 779 14318
imp 14319 89
imp 14320 585
imp 568 14321
all 14322
all 14323
= 1015 578
imp 14325 89
all 14326
imp 14327 89
imp 14328 89
imp 575 14329
imp 14330 89
imp 804 14331
imp 797 14332
imp 14324 14333
all 14334
all 14335
all 14336
all 14337
all 14338
spec 813 252 2510
spec 14339 127 14340
spec 14313 112 14341
spec 14302 17 14342
spec 14278 2525 14343
spec 14254 5 14344
spec 14241 1 14345
mp 14227 14346 2510
mp 10266 14347 2510
mp 251 14348 2510
mp 1971 14226 14349
mp 14134 14191 14350
intro 14351
= 25 747
imp 14353 89
all 14354
imp 14355 89
imp 1656 3158
imp 121 14357
spec 210 5 2510
spec 14358 576 14359
= 722 6
imp 14361 89
all 14362
imp 14363 89
imp 14364 121
spec 325 5 2510
spec 14365 576 14366
mp 10266 14367 2510
mp 14356 14360 14368
mp 14122 14369 2510
mp 1563 14352 14370
mp 1497 2510 14371
intro 14372
= 1253 6074
imp 14374 89
all 14375
imp 14376 89
+ 6079 1251
= 252 14378
imp 14379 89
all 14380
imp 14381 89
imp 14382 89
imp 14377 14383
imp 14384 89
subst 1780 5 576 2510 5812
* 6854 127
s 14387
= 2375 14388
imp 14389 89
all 14390
imp 14391 89
* 1 14388
+ 14393 2373
= 252 14394
imp 14395 89
all 14396
imp 14397 89
imp 14398 89
imp 14392 14399
imp 14400 89
* 2924 112
s 14402
= 7 14403
imp 14404 89
all 14405
imp 14406 89
* 1 14403
+ 14408 5
= 127 14409
imp 14410 89
all 14411
imp 14412 89
imp 14413 89
imp 14407 14414
imp 14415 89
= 2698 14403
imp 14417 89
all 14418
imp 14419 89
+ 14408 576
= 127 14421
imp 14422 89
all 14423
imp 14424 89
imp 14425 89
imp 14420 14426
imp 14427 89
* 3003 127
s 14429
= 3224 14430
imp 14431 89
all 14432
imp 14433 89
* 1 14430
+ 14435 747
= 252 14436
imp 14437 89
all 14438
imp 14439 89
imp 14440 89
imp 14434 14441
imp 14442 89
= 7 14430
imp 14444 89
all 14445
imp 14446 89
+ 14435 5
= 252 14448
imp 14449 89
all 14450
imp 14451 89
imp 14452 89
imp 14447 14453
imp 14454 89
imp 14455 8731
imp 14443 14456
* 4331 252
s 14458
= 169 14459
imp 14460 89
all 14461
imp 14462 89
* 1 14459
+ 14464 17
= 569 14465
imp 14466 89
all 14467
imp 14468 89
imp 14469 89
imp 14463 14470
imp 14471 89
= 7 14459
imp 14473 89
all 14474
imp 14475 89
+ 14464 5
= 569 14477
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
imp 14476 14482
imp 14483 89
imp 14484 104
imp 14472 14485
all 14486
spec 6036 576 6057
spec 14487 569 14488
spec 14457 1 14489
* 2924 252
s 14491
= 2698 14492
imp 14493 89
all 14494
imp 14495 89
* 1 14492
+ 14497 576
= 569 14498
imp 14499 89
all 14500
imp 14501 89
imp 14502 89
imp 14496 14503
imp 14504 89
= 3224 2924
imp 14506 89
all 14507
imp 14508 89
= 11899 3003
imp 14510 89
all 14511
imp 14512 89
* 3003 569
s 14514
= 7 14515
imp 14516 89
all 14517
imp 14518 89
* 1 14515
+ 14520 5
= 576 14521
imp 14522 89
all 14523
imp 14524 89
imp 14525 89
imp 14519 14526
imp 14527 89
imp 14528 14455
imp 14513 14529
spec 14180 576 2510
spec 14530 569 14531
spec 92 2525 2510
mp 14509 14532 14533
mp 14505 14534 2510
mp 14428 14490 14535
= 169 482
imp 14537 89
all 14538
imp 14539 89
+ 5983 17
= 252 14541
imp 14542 89
all 14543
imp 14544 89
imp 14545 89
imp 14540 14546
imp 14547 89
subst 14548 5 576 2510 2510
mp 14416 14536 14549
subst 14401 569 1 14550 2510
subst 14385 576 5 14386 14551
mp 1497 2510 14552
intro 14553
mp 14122 14373 14554
intro 14555
dne 14556
intro 14557
intro 14558
gen 14559
gen 14560
mp 10269 2510 14561
mp 13916 14562 2510
intro 14563
mp 13919 14120 14564
intro 14565
mp 13922 14080 14566
intro 14567
mp 14078 14079 14568
intro 14569
intro 14570
mp 13932 2510 2510
intro 14572
intro 14573
mp 13934 2510 14574
intro 14575
dne 14576
mp 13932 14571 14577
intro 14578
mp 13916 2510 2510
intro 14580
intro 14581
mp 13934 2510 14582
intro 14583
dne 14584
mp 13916 14579 14585
intro 14586
mp 13935 14587 2510
mp 14044 2510 14588
intro 14589
gen 14590
mp 13937 2510 14591
intro 14592
dne 14593
mp 14007 2510 14594
intro 14595
gen 14596
mp 13940 13980 14597
intro 14598
dne 14599
intro 14600
mp 736 2510 2510
intro 14602
intro 14603
mp 835 2510 14604
intro 14605
dne 14606
mp 736 14601 14607
intro 14608
mp 833 2510 2510
intro 14610
intro 14611
mp 835 2510 14612
intro 14613
dne 14614
mp 833 14609 14615
intro 14616
mp 836 2510 2510
intro 14618
intro 14619
mp 838 2510 14620
intro 14621
dne 14622
mp 836 14617 14623
intro 14624
mp 838 2510 10964
intro 14626
dne 14627
mp 232 14625 14628
intro 14629
mp 839 14630 2510
mp 13928 2510 14631
intro 14632
gen 14633
mp 841 2510 14634
intro 14635
dne 14636
mp 13901 2510 14637
intro 14638
gen 14639
mp 844 2510 14640
intro 14641
dne 14642
intro 14643
gen 14644
gen 14645
gen 14646
mp 888 13874 14647
intro 14648
= 169 5457
imp 14650 89
all 14651
imp 14652 89
+ 5462 17
= 747 14654
imp 14655 89
all 14656
imp 14657 89
imp 14658 89
imp 14653 14659
imp 14660 89
* 618 569
s 14662
= 169 14663
imp 14664 89
all 14665
imp 14666 89
* 1 14663
+ 14668 17
= 576 14669
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
imp 14667 14674
imp 14675 89
= 7 14663
imp 14677 89
all 14678
imp 14679 89
+ 14668 5
= 576 14681
imp 14682 89
all 14683
imp 14684 89
imp 14685 89
imp 14680 14686
imp 14687 89
imp 14688 104
imp 14676 14689
* 620 576
s 14691
= 169 14692
imp 14693 89
all 14694
imp 14695 89
* 1 14692
+ 14697 17
= 747 14698
imp 14699 89
all 14700
imp 14701 89
imp 14702 89
imp 14696 14703
imp 14704 89
= 7 14692
imp 14706 89
all 14707
imp 14708 89
+ 14697 5
= 747 14710
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
imp 14709 14715
imp 14716 89
imp 14717 104
imp 14705 14718
all 14719
spec 5422 17 5443
spec 14720 1 14721
spec 14690 5 14722
imp 5535 14688
imp 8301 14724
imp 740 14247
all 14726
spec 14727 17 2510
spec 14725 1 14728
mp 8293 14729 2510
mp 5470 14730 2510
mp 10690 14723 14731
mp 10852 14732 2510
subst 5535 1 5 14733 2510
mp 14661 2510 14734
intro 14735
gen 14736
mp 5472 5489 14737
intro 14738
dne 14739
intro 14740
intro 14741
intro 14742
gen 14743
gen 14744
gen 14745
gen 14746
gen 14747
gen 14748
gen 14749
mp 814 14649 14750
intro 14751
imp 421 341
imp 302 14753
all 14754
+ 252 17
+ 14756 1
= 14757 5
imp 14758 89
all 14759
imp 14760 89
imp 14761 89
imp 14755 14762
imp 14763 89
imp 14764 89
imp 302 14765
imp 14766 89
imp 14767 89
all 14768
+ 569 112
+ 14770 1
= 14771 5
imp 14772 89
all 14773
imp 14774 89
imp 14775 89
imp 344 14776
imp 14777 89
imp 14778 89
imp 302 14779
imp 14780 89
imp 14781 89
all 14782
imp 14783 89
spec 354 113 2510
spec 14784 5 14785
imp 789 251
imp 1395 14787
all 14788
all 14789
imp 14790 89
imp 1464 14791
imp 14792 89
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
imp 756 707
imp 740 14800
all 14801
all 14802
imp 14803 89
all 14804
imp 6193 341
imp 302 14806
all 14807
imp 789 707
imp 1395 14809
all 14810
all 14811
imp 14812 89
all 14813
imp 14814 89
imp 5798 14815
imp 14808 14816
imp 302 14817
imp 5577 707
imp 568 14819
all 14820
all 14821
imp 14822 89
all 14823
imp 14824 89
imp 13665 14825
imp 344 14826
imp 302 14827
all 14828
= 976 578
imp 14830 89
all 14831
imp 14832 89
imp 14833 89
imp 575 14834
imp 14835 89
imp 14836 707
imp 568 14837
all 14838
all 14839
imp 14840 89
all 14841
imp 14842 89
imp 7320 14843
imp 344 14844
imp 302 14845
all 14846
all 14847
spec 720 127 2510
spec 14848 112 14849
spec 14829 17 14850
spec 14818 1 14851
mp 302 14852 2510
mp 14755 14853 2510
= 2865 14756
imp 14855 89
all 14856
imp 14857 89
= 2912 14770
imp 14859 89
all 14860
imp 14861 89
imp 14775 5798
imp 14862 14863
= 2975 17
imp 14865 89
all 14866
imp 14867 89
imp 108 13665
imp 14868 14869
all 14870
spec 125 127 2510
spec 14871 9939 14872
spec 14864 1 14873
= 9939 9939
spec 14856 5 2510
refl 9939
law 14877
mp 14875 14876 14878
intro 14879
mp 14858 14874 14880
mp 14761 14881 2510
mp 3253 14854 14882
imp 5577 251
imp 1563 14884
all 14885
all 14886
imp 14887 89
imp 3271 14888
imp 14889 89
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
all 14894
imp 14895 89
* 620 112
s 14897
= 619 14898
imp 14899 89
all 14900
imp 14901 89
* 1 14898
+ 14903 127
= 5 14904
imp 14905 89
all 14906
imp 14907 89
imp 14908 89
imp 14902 14909
imp 14910 89
= 127 1964
imp 14912 89
all 14913
imp 14914 89
imp 14915 89
imp 1962 14916
imp 14917 89
= 112 1964
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
imp 1962 14923
imp 14924 89
imp 14918 14925
imp 1395 14926
all 14927
all 14928
imp 14929 89
imp 14911 14930
imp 14931 89
imp 14932 89
all 14933
imp 6193 473
imp 302 14935
all 14936
imp 2456 554
imp 302 14938
all 14939
* 846 127
s 14941
= 169 14942
imp 14943 89
all 14944
imp 14945 89
* 1 14942
+ 14947 17
= 5 14948
imp 14949 89
all 14950
imp 14951 89
imp 14952 89
imp 14946 14953
imp 14954 89
= 252 578
imp 14956 89
all 14957
imp 14958 89
imp 14959 89
imp 575 14960
imp 14961 89
imp 14962 592
imp 1563 14963
all 14964
all 14965
imp 14966 89
imp 14955 14967
imp 14968 89
imp 14969 89
all 14970
imp 14971 89
imp 337 14972
imp 14940 14973
imp 550 14974
imp 337 425
imp 302 14976
all 14977
= 5 10845
imp 14979 89
all 14980
imp 14981 89
imp 14982 89
imp 10844 14983
imp 14984 89
= 569 749
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
imp 746 14990
imp 14991 89
= 112 749
imp 14993 89
all 14994
imp 14995 89
imp 14996 89
imp 746 14997
imp 14998 89
imp 14992 14999
imp 568 15000
all 15001
all 15002
imp 15003 89
imp 14985 15004
imp 15005 89
imp 15006 89
all 15007
imp 15008 89
imp 421 15009
imp 14978 15010
imp 417 15011
all 15012
spec 608 1 2510
spec 607 5 15014
spec 15013 112 15015
spec 14975 17 15016
mp 298 15017 2510
mp 14937 15018 2510
= 14771 17
imp 15020 89
all 15021
imp 15022 89
= 113 14770
imp 15024 89
all 15025
imp 15026 89
+ 576 127
= 128 15028
imp 15029 89
all 15030
imp 15031 89
+ 15028 1
= 15033 5
imp 15034 89
all 15035
imp 15036 89
imp 15037 692
imp 15032 15038
spec 3256 14756 3257
spec 15039 5 15040
+ 17 252
= 15042 14756
spec 15025 252 2510
spec 9887 252 9888
mp 15043 15044 15045
intro 15046
mp 15027 15041 15047
mp 15023 15048 2510
mp 117 15019 15049
imp 14269 251
imp 2716 15051
all 15052
all 15053
imp 15054 89
imp 3299 15055
imp 15056 89
imp 15057 89
all 15058
imp 15059 89
imp 15060 89
all 15061
imp 15062 89
spec 15061 1 2510
imp 789 14925
imp 1395 15065
all 15066
all 15067
imp 15068 89
imp 14911 15069
imp 15070 89
spec 14891 17 2510
mp 14911 2510 2510
= 252 5902
imp 15074 89
all 15075
imp 15076 89
imp 15077 89
imp 5900 15078
imp 15079 89
= 127 5902
imp 15081 89
all 15082
imp 15083 89
imp 15084 89
imp 5900 15085
imp 15086 89
imp 15080 15087
imp 7799 15088
= 252 749
imp 15090 89
all 15091
imp 15092 89
imp 15093 89
imp 746 15094
imp 15095 89
imp 14992 15096
imp 2716 15097
all 15098
spec 15099 5 2510
spec 15089 1 15100
mp 1395 15101 2510
s 13417
= 7 15103
imp 15104 89
all 15105
imp 15106 89
* 1 15103
+ 15108 5
= 969 15109
imp 15110 89
all 15111
imp 15112 89
imp 15113 89
imp 15107 15114
imp 15115 89
imp 15116 15080
imp 7799 15117
imp 14269 14992
imp 2716 15119
all 15120
spec 15121 5 2510
spec 15118 1 15122
mp 1395 15123 2510
mp 789 15124 2510
mp 14918 15102 15125
intro 15126
intro 15127
gen 15128
gen 15129
mp 15068 15073 15130
intro 15131
mp 15071 15072 15132
intro 15133
mp 14893 15064 15134
intro 15135
intro 15136
mp 14929 2510 2510
intro 15138
intro 15139
mp 14931 2510 15140
intro 15141
dne 15142
mp 14929 15137 15143
intro 15144
intro 15073
intro 15146
mp 14931 2510 15147
intro 15148
dne 15149
mp 14911 15145 15150
intro 15151
mp 14932 15152 2510
mp 15063 2510 15153
intro 15154
gen 15155
mp 14934 15050 15156
intro 15157
dne 15158
mp 14896 2510 15159
intro 15160
gen 15161
mp 14805 14883 15162
intro 15163
dne 15164
intro 15165
mp 14761 2510 2510
intro 15167
intro 15168
mp 14763 2510 15169
intro 15170
dne 15171
mp 14761 15166 15172
intro 15173
mp 14755 2510 2510
intro 15175
intro 15176
mp 14763 2510 15177
intro 15178
dne 15179
mp 14755 15174 15180
intro 15181
mp 14764 2510 2510
intro 15183
intro 15184
mp 14766 2510 15185
intro 15186
dne 15187
mp 14764 15182 15188
intro 15189
mp 302 2510 2510
intro 15191
intro 15192
mp 14766 2510 15193
intro 15194
dne 15195
mp 302 15190 15196
intro 15197
mp 14767 15198 2510
mp 14799 2510 15199
intro 15200
gen 15201
mp 14769 14786 15202
intro 15203
dne 15204
gen 15205
gen 15206
gen 15207
gen 15208
mp 773 14752 15209
intro 15210
imp 756 14925
imp 1958 15212
all 15213
all 15214
imp 15215 89
all 15216
imp 15217 89
imp 337 15218
all 15219
spec 15219 5 2510
mp 6065 15221 6067
intro 15222
= 169 618
imp 15224 89
all 15225
imp 15226 89
imp 15227 15212
all 15228
all 15229
imp 15230 89
all 15231
imp 15232 89
imp 480 15233
imp 15219 15234
all 15235
imp 236 708
all 15237
all 15238
imp 15239 89
all 15240
imp 15241 89
imp 6094 15242
ind 15219
= 0 244
imp 15245 89
all 15246
imp 15247 89
imp 15248 89
imp 242 15249
imp 15250 89
imp 1971 15251
imp 236 15252
all 15253
all 15254
spec 15240 0 2510
= 169 17
imp 15257 89
all 15258
imp 15259 89
spec 181 5 2510
= 722 0
imp 15262 89
all 15263
imp 15264 89
imp 97 3158
imp 15265 15266
spec 10733 0 10734
spec 15267 5 15268
mp 236 15269 2510
mp 6094 15270 3622
mp 15260 15261 15271
intro 15272
dne 15273
intro 15274
intro 15275
gen 15276
gen 15277
mp 15255 15256 15278
intro 15279
intro 15280
mp 15243 15244 15281
mp 337 2510 2510
= 169 620
imp 15284 89
all 15285
imp 15286 89
imp 789 592
imp 15287 15288
all 15289
all 15290
imp 15291 89
all 15292
imp 15293 89
imp 5909 89
all 15295
imp 756 89
all 15297
imp 15298 89
= 780 244
imp 15300 89
all 15301
imp 15302 89
imp 15303 89
imp 242 15304
imp 15305 89
imp 15306 89
all 15307
imp 15308 89
all 15309
spec 393 252 2510
spec 15310 127 15311
spec 15299 5 15312
imp 5577 14999
imp 850 15314
all 15315
all 15316
imp 15317 89
all 15318
imp 15319 89
= 5 6010
imp 15321 89
all 15322
imp 15323 89
imp 15324 89
imp 6009 15325
imp 15326 89
imp 15096 14999
imp 740 15328
all 15329
all 15330
imp 15331 89
imp 15327 15332
imp 15333 89
imp 15334 89
all 15335
= 59 569
imp 15337 89
all 15338
imp 15339 89
imp 6193 15340
imp 302 15341
all 15342
= 169 2165
imp 15344 89
all 15345
imp 15346 89
+ 2170 17
= 5 15348
imp 15349 89
all 15350
imp 15351 89
imp 15352 89
imp 15347 15353
imp 15354 89
= 569 782
imp 15356 89
all 15357
imp 15358 89
imp 15359 89
imp 779 15360
imp 15361 89
= 112 782
imp 15363 89
all 15364
imp 15365 89
imp 15366 89
imp 779 15367
imp 15368 89
imp 15362 15369
imp 1395 15370
all 15371
all 15372
imp 15373 89
imp 15355 15374
imp 15375 89
imp 15376 89
all 15377
imp 15378 89
imp 6193 15379
imp 15343 15380
imp 1624 15381
= 59 576
imp 15383 89
all 15384
imp 15385 89
imp 337 15386
imp 302 15387
all 15388
= 5 14654
imp 15390 89
all 15391
imp 15392 89
imp 15393 89
imp 14653 15394
imp 15395 89
= 576 5570
imp 15397 89
all 15398
imp 15399 89
imp 15400 89
imp 5568 15401
imp 15402 89
= 112 5570
imp 15404 89
all 15405
imp 15406 89
imp 15407 89
imp 5568 15408
imp 15409 89
imp 15403 15410
imp 568 15411
all 15412
all 15413
imp 15414 89
imp 15396 15415
imp 15416 89
imp 15417 89
all 15418
imp 15419 89
imp 2456 15420
imp 15389 15421
imp 1766 15422
all 15423
= 747 578
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
imp 575 15429
imp 15430 89
imp 15431 592
imp 568 15432
all 15433
all 15434
imp 15435 89
imp 564 15436
imp 15437 89
imp 15438 89
all 15439
imp 15440 89
imp 337 15441
imp 557 15442
imp 550 15443
all 15444
all 15445
spec 608 5 2510
spec 15446 112 15447
spec 15424 17 15448
spec 15382 1 15449
mp 417 15450 2510
imp 2784 15340
imp 302 15452
spec 15453 1 2510
mp 302 15454 2510
= 128 569
imp 15456 89
all 15457
imp 15458 89
= 25 252
imp 15460 89
all 15461
imp 15462 89
imp 3253 108
imp 15463 15464
spec 124 112 6167
spec 15465 252 15466
mp 421 15467 2510
mp 15459 15468 2510
mp 2456 15455 15469
intro 15470
intro 15471
gen 15472
mp 428 15451 15473
= 2975 127
imp 15475 89
all 15476
imp 15477 89
imp 7320 108
imp 14356 15479
spec 124 569 6167
spec 15480 112 15481
= 7 936
imp 15483 89
all 15484
imp 15485 89
+ 941 5
= 747 15487
imp 15488 89
all 15489
imp 15490 89
imp 15491 89
imp 15486 15492
imp 15493 89
imp 15494 3495
= 8 780
imp 15496 89
all 15497
imp 15498 89
imp 789 15499
all 15500
= 8 969
imp 15502 89
all 15503
imp 15504 89
imp 5482 15505
all 15506
all 15507
spec 613 569 2510
spec 15508 252 15509
spec 15501 17 15510
spec 15495 1 15511
mp 5909 15512 2510
mp 2784 15482 15513
mp 15478 15514 2510
mp 421 15474 15515
imp 14269 15369
imp 2529 15517
all 15518
all 15519
imp 15520 89
all 15521
imp 15522 89
spec 15521 1 2510
imp 8180 89
= 569 993
imp 15526 89
all 15527
imp 15528 89
imp 15529 89
imp 991 15530
imp 15531 89
= 127 993
imp 15533 89
all 15534
imp 15535 89
imp 15536 89
imp 991 15537
imp 15538 89
imp 15532 15539
imp 968 15540
= 252 5570
imp 15542 89
all 15543
imp 15544 89
imp 15545 89
imp 5568 15546
imp 15547 89
imp 15403 15548
imp 1563 15549
all 15550
spec 15551 5 2510
spec 15541 1 15552
mp 740 15553 2510
imp 6335 15532
imp 968 15555
imp 6546 15403
imp 1563 15557
all 15558
spec 15559 5 2510
spec 15556 1 15560
mp 740 15561 2510
mp 5577 15562 2510
mp 15096 15554 15563
intro 15564
= 25 569
imp 15566 89
all 15567
imp 15568 89
spec 14358 252 14359
spec 14365 252 14366
mp 850 15571 2510
mp 15569 15570 15572
mp 15525 15573 2510
mp 740 15565 15574
mp 14999 2510 15575
intro 15576
* 6 747
s 15578
= 169 15579
imp 15580 89
all 15581
imp 15582 89
* 1 15579
+ 15584 17
= 127 15585
imp 15586 89
all 15587
imp 15588 89
imp 15589 89
imp 15583 15590
imp 15591 89
subst 1780 5 252 2510 5812
= 7 1129
imp 15594 89
all 15595
imp 15596 89
+ 1134 5
= 969 15598
imp 15599 89
all 15600
imp 15601 89
imp 15602 89
imp 15597 15603
imp 15604 89
= 127 3790
imp 15606 89
all 15607
imp 15608 89
imp 15609 89
imp 3788 15610
imp 15611 89
= 619 1129
imp 15613 89
all 15614
imp 15615 89
+ 1134 127
= 969 15617
imp 15618 89
all 15619
imp 15620 89
imp 15621 89
imp 15616 15622
imp 15623 89
= 1754 3769
imp 15625 89
all 15626
imp 15627 89
+ 3774 252
= 976 15629
imp 15630 89
all 15631
imp 15632 89
imp 15633 89
imp 15628 15634
imp 15635 89
= 7 3769
imp 15637 89
all 15638
imp 15639 89
+ 3774 5
= 976 15641
imp 15642 89
all 15643
imp 15644 89
imp 15645 89
imp 15640 15646
imp 15647 89
imp 15648 7271
imp 15636 15649
= 7 3961
imp 15651 89
all 15652
imp 15653 89
+ 3966 5
= 1015 15655
imp 15656 89
all 15657
imp 15658 89
imp 15659 89
imp 15654 15660
imp 15661 89
imp 15662 104
imp 3974 15663
all 15664
spec 6450 252 6471
spec 15665 112 15666
spec 15650 1 15667
mp 15624 15668 2510
mp 15605 15669 2510
subst 15612 112 1 15670 2510
intro 15671
* 6 969
s 15673
= 169 15674
imp 15675 89
all 15676
imp 15677 89
* 1 15674
+ 15679 17
= 976 15680
imp 15681 89
all 15682
imp 15683 89
imp 15684 89
imp 15678 15685
imp 15686 89
refl 252
law 15688
subst 7642 252 5 15593 15689
subst 15687 5 252 15690 2510
mp 15605 15672 15691
subst 15592 252 5 15593 15692
mp 14999 2510 15693
intro 15694
mp 15525 15577 15695
intro 15696
dne 15697
intro 15698
intro 15699
gen 15700
gen 15701
mp 15317 15524 15702
intro 15703
intro 15704
mp 15331 2510 2510
intro 15706
intro 15707
mp 15333 2510 15708
intro 15709
dne 15710
mp 15331 15705 15711
intro 15712
mp 15327 2510 2510
intro 15714
intro 15715
mp 15333 2510 15716
intro 15717
dne 15718
mp 15327 15713 15719
intro 15720
mp 15334 15721 2510
mp 15523 2510 15722
intro 15723
gen 15724
mp 15336 15516 15725
intro 15726
dne 15727
mp 15320 2510 15728
intro 15729
gen 15730
mp 15296 15313 15731
intro 15732
dne 15733
mp 15294 2510 15734
intro 15735
gen 15736
mp 15217 15283 15737
intro 15738
dne 15739
intro 15740
mp 337 15741 6172
intro 15742
intro 15743
gen 15744
mp 15236 15282 15745
mp 15220 15223 15746
intro 15747
intro 15748
intro 15749
gen 15750
gen 15751
gen 15752
gen 15753
mp 721 15211 15754
intro 15755
+ 527 5
= 15757 252
imp 15758 89
all 15759
imp 15760 89
imp 15761 89
imp 673 15762
imp 15763 89
+ 527 17
= 15765 252
imp 15766 89
all 15767
imp 15768 89
imp 15769 89
imp 517 15770
imp 15771 89
= 722 951
imp 15773 89
all 15774
imp 15775 89
* 951 1
+ 15777 112
= 15778 569
imp 15779 89
all 15780
imp 15781 89
imp 15782 89
imp 15776 15783
imp 15784 89
+ 15777 5
= 15786 569
imp 15787 89
all 15788
imp 15789 89
imp 15790 89
imp 955 15791
imp 15792 89
imp 15793 1655
imp 15785 15794
* 2165 1
+ 15796 17
= 15797 576
imp 15798 89
all 15799
imp 15800 89
imp 15801 89
imp 15347 15802
imp 15803 89
+ 15796 5
= 15805 576
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
imp 2169 15810
imp 15811 89
imp 15812 104
imp 15804 15813
all 15814
= 644 747
imp 15816 89
all 15817
imp 15818 89
imp 15819 89
imp 643 15820
imp 15821 89
= 362 747
imp 15823 89
all 15824
imp 15825 89
imp 15826 89
imp 360 15827
imp 15828 89
imp 15829 104
imp 15822 15830
all 15831
all 15832
spec 663 127 2510
spec 15833 237 15834
spec 15815 5 15835
spec 15795 1 15836
imp 964 15793
* 571 1
+ 15839 5
= 15840 576
imp 15841 89
all 15842
imp 15843 89
imp 15844 89
imp 575 15845
imp 15846 89
imp 585 15847
all 15848
= 747 244
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
imp 242 15854
imp 15855 89
= 376 747
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
imp 242 15861
imp 15862 89
imp 15856 15863
all 15864
all 15865
spec 668 127 2510
spec 15866 112 15867
spec 15849 17 15868
spec 15838 5 15869
mp 526 15870 2510
mp 15772 15837 15871
spec 15838 1 15869
mp 681 15873 2510
mp 15764 15872 15874
intro 15875
intro 15876
gen 15877
gen 15878
gen 15879
gen 15880
gen 15881
mp 688 15756 15882
intro 15883
mp 242 2510 2510
intro 15885
intro 15886
mp 250 2510 15887
intro 15888
dne 15889
mp 242 2510 15890
mp 248 2510 2510
intro 15892
intro 15893
mp 250 2510 15894
intro 15895
dne 15896
spec 15767 1 2510
* 485 5
+ 15899 17
= 15900 1
subst 3587 127 244 2510 3589
= 15900 42
= 527 518
spec 66 238 2510
spec 15904 1 15905
refl 376
law 15907
subst 15903 375 243 15906 15908
subst 15901 244 127 15902 15909
mp 377 15898 15910
intro 15911
mp 15769 2510 15912
intro 15913
gen 15914
mp 247 15897 15915
intro 15916
dne 15917
mp 380 15891 15918
intro 15919
intro 15920
gen 15921
gen 15922
gen 15923
gen 15924
mp 669 15884 15925
intro 15926
imp 630 89
all 15928
+ 625 17
= 626 15930
= 8721 9886
imp 15932 7031
spec 8726 17 8727
spec 15933 625 15934
+ 10547 127
= 15936 1
* 620 1
+ 15938 112
+ 10547 112
= 15939 15940
imp 337 1655
imp 121 15942
spec 214 5 2510
spec 15943 1 15944
= 722 620
imp 15946 89
all 15947
imp 15948 89
= 619 846
imp 15950 89
all 15951
imp 15952 89
+ 1415 112
= 15954 569
+ 15938 127
= 15956 569
imp 15957 204
imp 15955 15958
imp 15953 15959
= 1754 2525
imp 15961 89
all 15962
imp 15963 89
+ 1567 127
= 15965 576
* 846 1
+ 15967 252
= 15968 576
imp 15969 204
imp 15966 15970
imp 15964 15971
all 15972
= 2687 2924
imp 15974 89
all 15975
imp 15976 89
+ 2720 252
= 15978 747
* 2525 1
+ 15980 17
= 15981 747
imp 15982 204
imp 15979 15983
imp 15977 15984
all 15985
all 15986
= 619 3003
imp 15988 89
all 15989
imp 15990 89
+ 2925 112
= 15992 780
* 2924 1
+ 15994 17
= 15995 780
imp 15996 204
imp 15993 15997
imp 15991 15998
all 15999
all 16000
all 16001
all 8656
spec 638 252 2510
spec 16003 127 16004
spec 16002 17 16005
spec 15987 112 16006
spec 15973 1 16007
spec 15960 5 16008
mp 15949 16009 2510
mp 630 16010 2510
mp 627 16011 2510
mp 108 15945 16012
= 1754 846
imp 16014 89
all 16015
imp 16016 89
= 15936 569
= 15939 569
imp 16019 337
imp 16018 16020
imp 16017 16021
= 2687 2525
imp 16023 89
all 16024
imp 16025 89
+ 1567 252
= 16027 576
+ 15967 127
= 16029 576
imp 16030 204
imp 16028 16031
imp 16026 16032
all 16033
= 2698 2924
imp 16035 89
all 16036
imp 16037 89
+ 2720 569
= 16039 747
imp 16040 15983
imp 16038 16041
all 16042
all 16043
spec 16002 112 16005
spec 16044 17 16045
spec 16034 5 16046
spec 16022 1 16047
mp 624 16048 2510
mp 627 16049 2510
mp 630 16050 2510
mp 204 16013 16051
subst 1780 5 1 16052 5812
subst 1994 1 5 16053 5745
refl 15930
law 16055
subst 15941 5 1 16054 16056
= 1 15954
refl 629
law 16059
subst 16058 629 252 2510 16060
subst 7033 629 15930 16057 16061
subst 15937 252 15930 16062 2510
mp 15931 15935 16063
mp 6564 2510 16064
intro 16065
gen 16066
mp 15929 2510 16067
intro 16068
dne 16069
mp 37 2510 16070
intro 16071
gen 16072
mp 647 2510 16073
intro 16074
dne 16075
intro 16076
mp 655 2510 2510
intro 16078
intro 16079
mp 657 2510 16080
intro 16081
dne 16082
mp 655 16077 16083
intro 16084
mp 360 2510 2510
intro 16086
intro 16087
mp 657 2510 16088
intro 16089
dne 16090
mp 360 16085 16091
intro 16092
mp 658 16093 2510
intro 16094
mp 648 2510 2510
intro 16096
intro 16097
mp 650 2510 16098
intro 16099
dne 16100
mp 648 16095 16101
intro 16102
mp 643 2510 2510
intro 16104
intro 16105
mp 650 2510 16106
intro 16107
dne 16108
mp 643 16103 16109
intro 16110
mp 651 16111 2510
intro 16112
intro 16113
gen 16114
gen 16115
gen 16116
gen 16117
mp 664 15927 16118
intro 16119
s 15936
+ 16121 1
= 16122 15936
imp 16123 89
all 16124
imp 16125 89
spec 181 626 2510
+ 15954 1
= 16128 15936
imp 16129 89
all 16130
imp 16131 89
= 16122 15954
imp 16133 89
all 16134
imp 16135 89
+ 10890 252
s 16137
+ 16138 1
+ 13623 127
= 16139 16140
imp 16141 89
all 16142
imp 16143 89
+ 16140 1
= 16145 5
imp 16146 89
all 16147
imp 16148 89
= 16139 5
imp 16150 89
all 16151
imp 16152 89
imp 16149 16153
imp 16144 16154
* 2525 127
+ 16156 569
s 16157
+ 16158 1
= 16159 17
imp 16160 89
all 16161
imp 16162 89
= 16159 5
imp 16164 89
all 16165
imp 16166 89
imp 108 16167
imp 16163 16168
all 16169
s 626
spec 125 16171 2510
spec 16170 629 16172
spec 16155 626 16173
+ 10547 620
+ 16175 1
= 16176 15954
imp 16177 89
all 16178
imp 16179 89
= 16122 16175
imp 16181 89
all 16182
imp 16183 89
+ 10890 846
= 16139 16185
imp 16186 89
all 16187
imp 16188 89
+ 16185 1
= 16190 5
imp 16191 89
all 16192
imp 16193 89
imp 16194 16153
imp 16189 16195
+ 625 618
spec 16170 16197 16172
spec 16196 629 16198
+ 10547 618
+ 16200 1
= 16201 16175
imp 16202 89
all 16203
imp 16204 89
= 16122 16200
imp 16206 89
all 16207
imp 16208 89
+ 10890 620
= 16139 16210
imp 16211 89
all 16212
imp 16213 89
+ 16210 1
= 16215 5
imp 16216 89
all 16217
imp 16218 89
imp 16219 16153
imp 16214 16220
+ 625 356
spec 16170 16222 16172
spec 16221 16197 16223
= 16171 16222
= 16121 1
imp 16226 16153
spec 110 16171 2510
spec 16227 16222 16228
= 1 16200
addS 625 112
law 16231
refl 16222
law 16233
subst 16230 16222 16171 16232 16234
mp 16225 16229 16235
mp 16209 16224 16236
= 13615 10547
imp 16238 89
all 16239
imp 16240 89
+ 10890 1
= 16242 10890
imp 16243 89
all 16244
imp 16245 89
+ 10890 5
= 16215 16247
imp 16248 89
all 16249
imp 16250 89
imp 2419 16251
imp 16246 16252
+ 16156 1
= 16254 16156
imp 16255 89
all 16256
imp 16257 89
+ 16156 17
+ 16259 1
+ 16156 5
= 16260 16261
imp 16262 89
all 16263
imp 16264 89
imp 108 16265
imp 16258 16266
all 16267
+ 14491 1
= 16269 112
imp 16270 89
all 16271
imp 16272 89
+ 14491 17
+ 16274 1
= 16275 135
imp 16276 89
all 16277
imp 16278 89
imp 108 16279
imp 16273 16280
all 16281
all 16282
spec 144 625 2510
spec 16283 625 16284
spec 16268 356 16285
spec 16253 618 16286
spec 92 625 2510
mp 16241 16287 16288
mp 624 16289 2510
mp 16205 16237 16290
mp 16184 16199 16291
+ 1415 1
= 16293 15954
imp 16294 89
all 16295
imp 16296 89
= 16176 1415
imp 16298 89
all 16299
imp 16300 89
= 16190 13623
imp 16302 89
all 16303
imp 16304 89
= 13624 5
imp 16306 89
all 16307
imp 16308 89
imp 16309 16194
imp 16305 16310
+ 16156 2525
+ 16312 1
= 16313 17
imp 16314 89
all 16315
imp 16316 89
= 16313 5
imp 16318 89
all 16319
imp 16320 89
imp 108 16321
imp 16317 16322
all 16323
spec 125 16197 2510
spec 16324 628 16325
spec 16311 629 16326
* 620 168
+ 16328 1
= 16329 1415
imp 16330 89
all 16331
imp 16332 89
= 16176 16328
imp 16334 89
all 16335
imp 16336 89
* 846 356
= 16190 16338
imp 16339 89
all 16340
imp 16341 89
+ 16338 1
= 16343 5
imp 16344 89
all 16345
imp 16346 89
imp 16347 16194
imp 16342 16348
* 618 6
spec 16324 16350 16325
spec 16349 628 16351
= 16197 16350
= 16175 1
imp 16354 16194
spec 110 16197 2510
spec 16355 16350 16356
= 1 16328
mulS 618 5
law 16359
refl 16350
law 16361
subst 16358 16350 16197 16360 16362
mp 16353 16357 16363
mp 16337 16352 16364
= 16343 1567
imp 16366 89
all 16367
imp 16368 89
imp 3158 16369
imp 10889 16370
= 2698 2525
imp 16372 89
all 16373
imp 16374 89
* 2525 17
+ 16376 1
= 16377 2720
imp 16378 89
all 16379
imp 16380 89
imp 108 16381
imp 16375 16382
all 16383
= 3224 112
imp 16385 89
all 16386
imp 16387 89
* 2924 17
+ 16389 1
= 16390 148
imp 16391 89
all 16392
imp 16393 89
imp 108 16394
imp 16388 16395
all 16396
all 16397
spec 157 618 2510
spec 16398 618 16399
spec 16384 6 16400
spec 16371 1 16401
mp 10885 16402 10923
mp 186 16403 2510
mp 16333 16365 16404
mp 16301 16327 16405
= 629 629
spec 16295 17 2510
mp 16407 16408 16060
intro 16409
mp 16297 16406 16410
mp 16180 16292 16411
mp 16136 16174 16412
= 629 626
= 15954 1
imp 16415 16149
spec 110 629 2510
spec 16416 626 16417
= 1 15936
refl 626
law 16420
subst 16419 626 252 2510 16421
subst 16415 252 626 16422 2510
mp 16414 16418 16423
mp 16132 16413 16424
mp 16126 16127 16425
intro 16426
mp 186 16427 3656
intro 16428
dne 16429
intro 16430
intro 16431
intro 16432
gen 16433
gen 16434
gen 16435
gen 16436
gen 16437
gen 16438
mp 639 16120 16439
intro 16440
imp 1994 89
spec 210 1 2510
spec 209 5 16443
imp 345 337
spec 206 5 2510
spec 16445 1 16446
mp 200 16447 2510
mp 204 16444 16448
imp 1655 121
spec 110 5 2510
spec 16450 1 16451
subst 1994 1 5 2510 5745
mp 104 16452 16453
mp 108 2510 16454
intro 16455
mp 16442 16449 16456
intro 16457
gen 16458
gen 16459
mp 617 16441 16460
intro 16461
+ 5 243
= 16463 127
spec 15461 243 2510
* 5 485
+ 17 16466
= 16467 1
= 25 42
spec 15 5 2510
spec 16469 243 16470
subst 16468 244 127 15902 16471
mp 16464 16465 16472
intro 16473
mp 15463 2510 16474
intro 16475
gen 16476
mp 247 15897 16477
intro 16478
dne 16479
intro 16480
gen 16481
gen 16482
gen 16483
gen 16484
mp 614 16462 16485
intro 16486
s 8680
* 16488 1
* 951 17
s 16490
= 16489 16491
imp 16492 89
all 16493
imp 16494 89
imp 1673 16495
all 16496
imp 16497 89
all 16498
imp 204 425
imp 302 16500
all 16501
* 6 569
s 16503
* 16504 1
* 5896 17
s 16506
= 16505 16507
imp 16508 89
all 16509
imp 16510 89
imp 480 16511
all 16512
imp 16513 89
all 16514
imp 16515 89
imp 16502 16516
imp 417 16517
spec 499 17 2510
spec 16518 5 16519
mp 550 16520 2510
mp 557 16521 2510
+ 956 112
= 5 16523
imp 16524 89
all 16525
imp 16526 89
imp 16527 89
imp 15776 16528
imp 16529 89
imp 756 14999
imp 740 16531
all 16532
all 16533
imp 16534 89
imp 16530 16535
imp 16536 89
imp 16537 89
all 16538
imp 16539 89
s 15899
* 484 252
+ 16542 17
* 16541 16543
+ 252 16544
= 16545 519
imp 16546 89
all 16547
imp 16548 89
imp 16549 89
imp 517 16550
imp 16551 89
* 2165 112
s 16553
* 2164 576
+ 16555 127
* 16554 16556
+ 576 16557
= 16558 578
imp 16559 89
all 16560
imp 16561 89
imp 16562 89
imp 575 16563
imp 16564 89
imp 585 16565
imp 568 16566
all 16567
all 16568
imp 16569 89
imp 16552 16570
imp 16571 89
s 375
* 237 127
+ 16574 5
* 16573 16575
+ 127 16576
spec 16538 16577 2510
= 25 484
imp 16579 89
all 16580
imp 16581 89
imp 121 14364
spec 175 5 2510
spec 16583 237 16584
= 128 484
imp 16586 89
all 16587
imp 16588 89
= 25 127
imp 16590 89
all 16591
imp 16592 89
imp 3253 121
imp 8605 16594
all 3245
spec 125 5 2510
spec 16596 112 16597
spec 16595 237 16598
mp 16593 16599 2510
+ 2036 1
= 16601 484
imp 16602 89
all 16603
imp 16604 89
= 128 2036
imp 16606 89
all 16607
imp 16608 89
= 2865 920
imp 16610 89
all 16611
imp 16612 89
+ 920 1
= 16614 5
imp 16615 89
all 16616
imp 16617 89
imp 16618 3253
imp 16613 16619
spec 5801 1940 5802
spec 16620 237 16621
= 112 1940
imp 7271 3253
spec 110 112 2510
spec 16624 1940 16625
= 1 2036
spec 56 112 2510
refl 1940
law 16629
subst 16627 1940 112 16628 16630
mp 16623 16626 16631
mp 16609 16622 16632
= 16614 625
imp 16634 89
all 16635
imp 16636 89
imp 3253 16637
imp 8568 16638
= 289 620
imp 16640 89
all 16641
imp 16642 89
+ 10633 1
= 16644 1415
imp 16645 89
all 16646
imp 16647 89
imp 108 16648
imp 16643 16649
all 16650
= 16644 148
imp 16652 89
all 16653
imp 16654 89
imp 108 16655
imp 550 16656
all 16657
all 16658
spec 157 51 2510
spec 16659 168 16660
spec 16651 112 16661
spec 16639 112 16662
spec 293 17 2510
mp 8564 16663 16664
mp 6219 16665 6221
mp 16605 16633 16666
mp 16589 16600 16667
mp 16582 16585 16668
mp 517 2510 16669
* 1 16575
+ 16671 127
* 16672 238
+ 16673 5
= 16577 16674
spec 16547 16672 2510
s 527
* 16677 16543
+ 252 16678
* 1 16543
+ 16680 252
* 16681 485
+ 16682 17
= 16679 16683
s 15777
* 950 569
+ 16686 5
* 16685 16687
+ 569 16688
* 1 16687
+ 16690 569
* 16691 951
+ 16692 5
= 16689 16693
all 16694
s 15796
* 2164 17
+ 16697 5
* 16696 16698
+ 17 16699
* 1 16698
+ 16701 17
* 16702 2165
+ 16703 5
= 16700 16704
all 16705
all 16706
spec 512 237 2510
spec 16707 127 16708
spec 16695 5 16709
spec 16684 1 16710
mp 16675 16676 16711
intro 16712
mp 16549 16670 16713
intro 16714
mp 16552 2510 16715
= 15839 16557
imp 16717 89
all 16718
imp 16719 89
* 5457 1
= 16721 5
imp 16722 89
all 16723
imp 16724 89
+ 747 5
= 16726 14654
imp 16727 89
all 16728
imp 16729 89
imp 16730 89
imp 14653 16731
imp 16732 89
imp 16725 16733
imp 14661 16734
+ 16686 112
* 16491 16736
* 5522 1
= 16738 5
imp 16739 89
all 16740
imp 16741 89
+ 780 5
= 16743 5753
imp 16744 89
all 16745
imp 16746 89
imp 16747 89
imp 5752 16748
imp 16749 89
imp 16742 16750
imp 5760 16751
all 16752
= 169 15103
imp 16754 89
all 16755
imp 16756 89
+ 15108 17
= 969 16758
imp 16759 89
all 16760
imp 16761 89
imp 16762 89
imp 16757 16763
imp 16764 89
* 15103 1
= 16766 5
imp 16767 89
all 16768
imp 16769 89
= 13516 16758
imp 16771 89
all 16772
imp 16773 89
imp 16774 89
imp 16757 16775
imp 16776 89
imp 16770 16777
imp 16765 16778
all 16779
all 16780
= 976 519
imp 16782 89
all 16783
imp 16784 89
imp 16785 89
imp 517 16786
imp 16787 89
= 13530 519
imp 16789 89
all 16790
imp 16791 89
imp 16792 89
imp 517 16793
imp 16794 89
imp 531 16795
imp 16788 16796
all 16797
all 16798
all 16799
spec 545 569 2510
spec 16800 252 16801
spec 16781 5 16802
spec 16753 1 16803
spec 16735 16737 16804
mp 585 16805 2510
= 15839 16554
imp 16807 89
all 16808
imp 16809 89
* 1144 127
s 16811
= 16721 16812
imp 16813 89
all 16814
imp 16815 89
* 16812 5
= 16721 16817
imp 16818 89
all 16819
imp 16820 89
imp 16816 16821
= 16738 17
imp 16823 89
all 16824
imp 16825 89
= 16738 69
imp 16827 89
all 16828
imp 16829 89
imp 16826 16830
all 16831
spec 322 16488 2510
spec 16832 16491 16833
spec 16822 16736 16834
* 6 576
s 16836
* 16837 1
= 16838 16812
imp 16839 89
all 16840
imp 16841 89
imp 1785 16842
spec 16843 5 2510
mp 568 16844 2510
mp 16810 16835 16845
mp 16720 16806 16846
intro 16847
intro 16848
gen 16849
gen 16850
mp 16569 16716 16851
intro 16852
mp 16572 16578 16853
intro 16854
mp 16540 2510 16855
intro 16856
gen 16857
mp 16499 16522 16858
intro 16859
dne 16860
intro 16861
intro 16862
intro 16863
gen 16864
gen 16865
gen 16866
gen 16867
mp 609 16487 16868
intro 16869
mp 517 2510 2510
intro 16871
intro 16872
mp 525 2510 16873
intro 16874
dne 16875
mp 517 2510 16876
mp 523 2510 2510
intro 16878
intro 16879
mp 525 2510 16880
intro 16881
dne 16882
+ 569 17
= 16884 16523
imp 16885 89
all 16886
imp 16887 89
= 15777 17
imp 16889 89
all 16890
+ 576 112
+ 2170 127
= 16892 16893
imp 16894 89
all 16895
imp 16896 89
* 8 951
+ 16898 112
= 16884 16899
spec 16895 8 2510
* 18 2165
+ 16902 127
= 9886 16903
* 5 951
+ 16905 112
= 1 576
refl 569
law 16908
subst 16907 569 16906 2510 16909
* 17 2165
+ 16911 127
+ 16912 1
= 16913 16903
* 2165 5
= 1 16915
refl 15777
law 16917
subst 16916 15777 17 2510 16918
subst 1729 17 15777 16919 3620
+ 16912 16915
= 16921 1
* 127 252
* 1 16923
* 5 16923
+ 253 112
+ 16925 16926
+ 5 16927
+ 8785 16928
+ 16924 16929
+ 1 16930
= 1 16903
= 16903 1
+ 16925 253
+ 5 16934
+ 8785 16935
+ 16924 16936
+ 1 16937
+ 16938 112
* 252 569
* 5 16940
* 17 16940
+ 16942 10437
+ 17 16943
+ 1321 16944
+ 16941 16945
+ 5 16946
+ 16947 127
= 16948 1
+ 16937 112
+ 1 16950
+ 16946 127
+ 5 16952
= 16953 8
= 16952 1
+ 16936 112
+ 16924 16956
+ 16945 127
+ 16941 16958
+ 16941 1
= 16959 16960
= 16958 1
+ 16935 112
+ 8785 16963
+ 16944 127
+ 1321 16965
+ 1321 1
= 16966 16967
= 16965 1
+ 16934 112
+ 5 16970
+ 16943 127
+ 17 16972
= 16973 25
+ 16943 1
+ 10437 1
+ 16942 16976
= 16975 16977
* 569 576
* 112 16979
+ 16980 5
+ 16981 1
+ 16980 8
= 16982 16983
all 16984
spec 23 16925 2510
spec 16985 253 16986
spec 16978 112 16987
refl 16971
law 16989
subst 16974 16970 16927 16988 16990
+ 16944 1
+ 17 16975
= 16992 16993
+ 112 8
= 159 16995
all 16996
spec 23 5 2510
spec 16997 16934 16998
spec 16994 112 16999
subst 16969 16971 16928 16991 17000
refl 16964
law 17002
subst 16968 16963 16928 17001 17003
+ 16945 1
+ 1321 16992
= 17005 17006
+ 1025 5
+ 17008 1
+ 1025 8
= 17009 17010
all 17011
spec 23 8785 2510
spec 17012 16935 17013
spec 17007 112 17014
subst 16962 16964 16929 17004 17015
refl 16957
law 17017
subst 16961 16956 16929 17016 17018
+ 16946 1
+ 16941 17005
= 17020 17021
* 17 16979
+ 17023 5
+ 17024 1
+ 17023 8
= 17025 17026
all 17027
spec 23 16924 2510
spec 17028 16936 17029
spec 17022 112 17030
subst 16955 16957 16930 17019 17031
refl 16951
law 17033
subst 16954 16950 16930 17032 17034
+ 16947 1
+ 5 17020
= 17036 17037
spec 22 16937 12785
spec 17038 112 17039
subst 16949 16951 16931 17035 17040
= 16903 8721
= 16902 1
+ 16923 252
+ 51 17044
* 13 17045
+ 5 17
+ 16940 569
+ 51 17048
* 17047 17049
= 17050 1
+ 16924 8785
+ 1 17052
+ 17053 16935
+ 16941 1321
+ 5 17055
+ 17056 16944
= 17057 1
+ 17052 16935
+ 1 17059
+ 17055 16944
+ 5 17061
= 17062 8
+ 17055 1
+ 16941 16967
= 17064 17065
spec 17028 8785 17029
spec 17066 16935 17067
refl 17060
law 17069
subst 17063 17059 16937 17068 17070
+ 17056 1
+ 5 17064
= 17072 17073
spec 22 17052 12785
spec 17074 16935 17075
subst 17058 17060 16938 17071 17076
* 1 17045
* 5 17045
+ 17078 17079
* 5 17049
* 17 17049
+ 17081 17082
= 17083 1
+ 17053 17079
+ 17056 17082
= 17086 17072
= 17082 1
* 5 51
* 5 17044
+ 17089 17090
* 17 51
* 17 17048
+ 17092 17093
= 17094 1
+ 5 17090
+ 17 17093
= 17097 25
+ 16940 1
* 17 17099
+ 16942 70
= 17100 17101
* 112 8
+ 148 311
= 17103 17104
all 17105
spec 74 5 2510
spec 17106 16923 17107
spec 17102 252 17108
refl 17096
law 17110
subst 17098 17090 16934 17109 17111
+ 1 17093
= 17094 17113
refl 17091
law 17115
subst 17114 17089 5 9605 17116
subst 17095 17096 16935 17112 17117
* 17 289
+ 17092 70
= 17119 17120
spec 17106 51 17107
spec 17121 17044 17122
subst 17088 17091 16935 17118 17123
refl 17085
law 17125
subst 17087 17079 16935 17124 17126
+ 1 17082
= 17083 17128
= 17081 1
* 1 17044
+ 52 17131
* 5 17048
+ 17089 17133
= 17134 1
+ 1 17131
+ 5 17133
= 17137 8
* 5 17099
+ 16941 59
= 17139 17140
spec 74 1 2510
spec 73 16923 17142
spec 17141 252 17143
refl 17136
law 17145
subst 17138 17131 17052 17144 17146
+ 1 17133
= 17134 17148
spec 53 1 2510
refl 17132
law 17151
subst 17149 52 1 17150 17152
subst 17135 17136 17053 17147 17153
* 5 289
+ 17089 59
= 17155 17156
spec 73 51 17142
spec 17157 17044 17158
subst 17130 17132 17053 17154 17159
refl 17080
law 17161
subst 17129 17078 17053 17160 17162
subst 17084 17085 17054 17127 17163
* 17047 1
+ 59 70
= 17165 17166
spec 80 1 2510
spec 79 5 17168
spec 17167 17045 17169
subst 17051 17080 17054 17164 17170
subst 17051 17054 16938 17077 17171
* 13 951
* 17047 2165
= 17174 17165
= 2165 1
+ 17044 51
+ 17048 51
= 17178 1
+ 51 252
+ 16923 17180
+ 16940 289
+ 51 17099
= 17182 17183
+ 16979 8
+ 16979 1
+ 5 17186
= 17185 17187
all 17188
spec 34 16923 2510
spec 17189 51 17190
spec 17184 252 17191
+ 16923 9929
+ 569 51
+ 16940 17194
= 17195 17099
+ 1 569
= 2912 17197
spec 15 252 2510
spec 17198 51 17199
refl 17193
law 17201
subst 17196 9929 17180 17200 17202
+ 17048 1
+ 16940 2912
= 17204 17205
+ 16979 5
+ 17207 1
= 17208 17185
all 17209
spec 23 16923 2510
spec 17210 252 17211
spec 17206 51 17212
subst 17179 17193 17181 17203 17213
subst 17179 17181 17045 17192 17214
s 17044
= 1 17178
+ 17044 0
s 17218
+ 17048 0
s 17220
= 17221 193
add0 17044
law 17223
refl 17219
law 17225
subst 17222 17218 17044 17224 17226
addS 17044 0
law 17228
subst 17179 17219 17216 17227 17229
refl 17177
law 17231
subst 17217 17177 17216 17230 17232
= 2165 193
= 2164 1
* 9915 252
* 17180 569
= 17237 1
+ 252 16923
spec 17198 16923 17199
+ 920 16923
+ 2119 16940
+ 1 16940
= 17242 17243
spec 56 252 2510
refl 17241
law 17246
subst 17244 920 252 17245 17247
* 17180 1
+ 55 5911
= 17249 17250
spec 13578 127 13579
spec 17251 252 17252
subst 17238 17241 17239 17248 17253
subst 17238 17239 17044 17240 17254
= 2164 8089
= 620 1
= 1 9929
= 9929 1
+ 127 0
s 17260
= 9516 193
add0 127
law 17263
refl 17261
law 17265
subst 17262 17260 127 17264 17266
addS 127 0
law 17268
subst 17259 17261 618 17267 17269
refl 9927
law 17271
subst 17258 9927 618 17270 17272
subst 17257 9927 9915 9932 17273
refl 950
law 17275
subst 17256 618 9915 17274 17276
subst 17235 17236 17044 17255 17277
refl 951
law 17279
subst 17234 950 17044 17278 17280
subst 17176 17216 17177 17233 17281
subst 17176 17177 17045 17215 17282
refl 17173
law 17284
subst 17175 951 17045 17283 17285
= 16902 2170
spec 16469 1 16470
refl 16898
law 17289
subst 17287 8 13 17288 17290
subst 17043 17173 17046 17286 17291
subst 17043 17046 16938 17172 17292
refl 16899
law 17294
subst 17042 16898 16938 17293 17295
subst 16933 16939 16931 17041 17296
subst 16932 16899 16931 17297 17295
+ 16928 17053
+ 10437 127
+ 16942 17300
+ 17 17301
+ 17302 17056
= 17303 1
+ 8785 16927
+ 16924 17305
+ 1 17306
+ 5 17307
+ 1321 17301
+ 16941 17309
+ 5 17310
+ 17 17311
= 17312 1
+ 5 17306
+ 1 17314
+ 17 17310
+ 5 17316
= 17317 8
= 17316 1
+ 5 17305
+ 16924 17320
+ 17 17309
+ 16941 17322
= 17323 16960
+ 17 16967
+ 1321 25
= 17325 17326
+ 5 113
= 16995 17328
all 17329
spec 34 5 2510
spec 17330 8785 17331
spec 17327 16927 17332
refl 17321
law 17334
subst 17324 17320 16929 17333 17335
+ 17 16960
+ 16941 25
= 17337 17338
spec 17330 16924 17331
spec 17339 17305 17340
subst 17319 17321 16930 17336 17341
refl 17315
law 17343
subst 17318 17314 16930 17342 17344
spec 17330 1 17331
spec 32 17306 17346
subst 17313 17315 16931 17345 17347
+ 16927 17053
+ 5 17349
+ 17301 17056
+ 17 17351
= 17352 25
= 17351 1
+ 8785 16926
+ 16924 17355
+ 1 17356
+ 16925 17357
+ 1321 17300
+ 16941 17359
+ 5 17360
+ 16942 17361
= 17362 1
+ 16925 17356
+ 1 17364
+ 16942 17360
+ 5 17366
= 17367 8
= 17366 1
+ 16925 17355
+ 16924 17370
+ 16942 17359
+ 16941 17372
= 17373 16960
+ 16942 16967
+ 16942 1
+ 1321 17376
= 17375 17377
+ 16980 1
+ 5 17379
= 16983 17380
all 17381
spec 34 16925 2510
spec 17382 8785 17383
spec 17378 16926 17384
refl 17371
law 17386
subst 17374 17370 17305 17385 17387
+ 16942 16960
+ 16941 17376
= 17389 17390
spec 17382 16924 17383
spec 17391 17355 17392
subst 17369 17371 17306 17388 17393
refl 17365
law 17395
subst 17368 17364 17306 17394 17396
+ 16942 8
+ 5 17376
= 17398 17399
spec 17382 1 17383
spec 17400 17356 17401
subst 17363 17365 17307 17397 17402
+ 16926 17053
+ 16925 17404
+ 17300 17056
+ 16942 17406
= 17407 17376
= 17406 1
+ 8785 112
+ 16924 17410
+ 1 17411
+ 253 17412
+ 1321 127
+ 16941 17414
+ 5 17415
+ 10437 17416
= 17417 1
+ 253 17411
+ 1 17419
+ 10437 17415
+ 5 17421
= 17422 8
= 17421 1
+ 253 17410
+ 16924 17425
+ 10437 17414
+ 16941 17427
= 17428 16960
+ 10437 16967
+ 1321 16976
= 17430 17431
+ 2596 8
+ 2596 1
+ 5 17434
= 17433 17435
all 17436
spec 34 253 2510
spec 17437 8785 17438
spec 17432 112 17439
refl 17426
law 17441
subst 17429 17425 17355 17440 17442
+ 10437 16960
+ 16941 16976
= 17444 17445
spec 17437 16924 17438
spec 17446 17410 17447
subst 17424 17426 17356 17443 17448
refl 17420
law 17450
subst 17423 17419 17356 17449 17451
+ 10437 8
+ 5 16976
= 17453 17454
spec 17437 1 17438
spec 17455 17411 17456
subst 17418 17420 17357 17452 17457
+ 112 17053
+ 253 17459
+ 127 17056
+ 10437 17461
= 17462 16976
= 17461 1
+ 112 17052
+ 1 17465
+ 127 17055
+ 5 17467
= 17468 8
= 17467 1
+ 112 8785
+ 16924 17471
+ 127 1321
+ 16941 17473
= 17474 16960
= 128 8721
spec 15 112 2510
spec 17476 8785 17477
refl 17472
law 17479
subst 17475 17471 17410 17478 17480
+ 127 16960
+ 16941 128
= 17482 17483
+ 252 8
+ 5 2865
= 17485 17486
all 17487
spec 34 112 2510
spec 17488 16924 17489
spec 17484 8785 17490
subst 17470 17472 17411 17481 17491
refl 17466
law 17493
subst 17469 17465 17411 17492 17494
spec 17488 1 17489
spec 9922 17052 17496
subst 17464 17466 17412 17495 17497
refl 17460
law 17499
subst 17463 17459 17412 17498 17500
+ 17300 1
+ 10437 128
= 17502 17503
+ 2596 5
+ 17505 1
= 17506 17433
all 17507
spec 23 253 2510
spec 17508 112 17509
spec 17504 17053 17510
subst 17409 17460 17413 17501 17511
subst 17409 17413 17357 17458 17512
refl 17405
law 17514
subst 17408 17404 17357 17513 17515
+ 17301 1
+ 16942 17502
= 17517 17518
spec 16985 16926 16986
spec 17519 17053 17520
subst 17354 17405 17358 17516 17521
subst 17354 17358 17307 17403 17522
refl 17350
law 17524
subst 17353 17349 17307 17523 17525
+ 17302 1
+ 17 17517
= 17527 17528
spec 16997 16927 16998
spec 17529 17053 17530
subst 17304 17350 17308 17526 17531
subst 17304 17308 16931 17348 17532
+ 16928 15777
+ 17302 16915
= 17535 17527
= 16915 1
* 17045 1
* 17049 5
= 17539 1
* 17044 1
+ 55 17541
* 17048 5
+ 218 17543
= 17544 1
+ 1 17541
+ 5 17543
= 17547 8
= 17543 1
* 16923 1
+ 17550 5911
* 16940 5
+ 17552 7783
= 17553 1
+ 16924 5911
+ 16941 7783
= 17556 16960
spec 8090 1 8091
refl 17555
law 17559
subst 17557 5911 8785 17558 17560
+ 1 7783
= 17553 17562
= 17552 1
* 127 8785
* 252 1321
= 17566 1
* 8976 252
* 253 1
* 5 5911
= 17569 17570
spec 85 127 9793
spec 17571 252 17572
* 5880 252
* 5610 569
= 17575 8089
= 5911 8785
spec 66 127 2510
spec 17577 1 17578
refl 17574
law 17580
subst 17576 5880 8976 17579 17581
= 1 17575
* 7783 1
* 569 59
= 17584 17585
all 17586
spec 86 127 2510
spec 17587 1 17588
spec 9809 252 17589
subst 17583 17574 17565 17590 17581
subst 17567 17574 17568 17582 17591
subst 17567 17568 16924 17573 17592
* 127 5911
* 252 7783
= 17595 5911
refl 17594
law 17597
subst 17596 5911 8785 17558 17598
* 16940 1
* 252 1786
= 17600 17601
spec 17587 252 17588
spec 17602 1 17603
subst 17564 17594 17565 17599 17604
subst 17564 17565 16924 17593 17605
refl 17551
law 17607
subst 17563 17550 16924 17606 17608
subst 17554 17555 17052 17561 17609
* 17048 1
+ 17600 1786
= 17611 17612
* 17207 1
* 16979 1
+ 17615 59
= 17614 17616
all 17617
spec 80 16923 2510
spec 17618 252 17619
spec 17613 1 17620
subst 17549 17551 17052 17610 17621
refl 17546
law 17623
subst 17548 17541 17052 17622 17624
+ 1 17543
= 17544 17626
refl 17542
law 17628
subst 17627 55 1 6138 17629
subst 17545 17546 17053 17625 17630
* 17049 1
+ 55 17611
= 17632 17633
spec 13578 17044 13579
spec 17634 1 17635
subst 17540 17542 17053 17631 17636
= 16915 64
subst 17638 951 17045 17283 16918
subst 17537 17538 17053 17637 17639
refl 17534
law 17641
subst 17536 15777 17053 17640 17642
+ 1 16915
= 16921 17644
= 16912 1
= 16912 8721
= 16911 1
= 16911 70
refl 16905
law 17650
subst 17649 951 17045 17283 17651
subst 17648 17079 16935 17124 17652
refl 16906
law 17654
subst 17647 16905 16935 17653 17655
subst 17646 16963 16928 17001 17656
+ 16906 15777
refl 17658
law 17659
subst 17645 16906 16928 17657 17660
subst 16922 17534 17299 17643 17661
subst 16922 17299 16931 17533 17662
subst 16922 16931 16899 17298 17663
subst 16914 15777 17 16920 17664
subst 16904 16906 569 16910 17665
mp 16900 16901 17666
intro 17667
mp 16897 2510 17668
intro 17669
gen 17670
mp 16891 2510 17671
intro 17672
dne 17673
mp 16888 2510 17674
intro 17675
gen 17676
mp 522 16883 17677
intro 17678
dne 17679
mp 536 16877 17680
intro 17681
intro 17682
intro 17683
gen 17684
gen 17685
gen 17686
gen 17687
gen 17688
mp 546 16870 17689
intro 17690
* 723 1639
+ 112 17692
= 17693 1
* 5 112
* 1 17695
* 17 112
* 1 17697
* 112 112
* 17 17699
* 1 17700
+ 17 17697
+ 5 17702
+ 17701 17703
+ 17698 17704
+ 17696 17705
+ 64 17706
* 5 1639
+ 17708 112
* 17709 618
+ 17710 17
= 1 17711
= 17711 1
+ 17701 17702
+ 17698 17714
+ 17696 17715
+ 64 17716
+ 17717 5
* 5 17
* 5 13954
* 112 127
* 5 17721
* 127 127
* 112 17723
* 5 17724
+ 112 17721
+ 17725 17726
+ 17722 17727
+ 17720 17728
+ 17719 17729
+ 17730 17
= 17731 1
+ 17716 5
+ 64 17733
+ 17729 17
+ 17719 17735
+ 17719 1
= 17736 17737
= 17735 1
+ 17715 5
+ 17696 17740
+ 17728 17
+ 17720 17742
+ 17720 1
= 17743 17744
= 17742 1
+ 17714 5
+ 17698 17747
+ 17727 17
+ 17722 17749
+ 17722 1
= 17750 17751
= 17749 1
+ 17702 5
+ 17701 17754
+ 17726 17
+ 17725 17756
+ 17725 1
= 17757 17758
= 17756 1
+ 5 17697
+ 17 17761
+ 112 25
+ 17 113
= 17763 17764
spec 9923 5 9924
spec 17765 17697 17766
+ 17697 5
+ 17 17768
+ 17721 17
+ 112 17770
= 17771 113
+ 17721 1
+ 1 17721
= 17773 17774
spec 15 17697 2510
spec 17775 5 17776
refl 17769
law 17778
subst 17772 17768 17761 17777 17779
+ 17726 1
+ 112 17773
= 17781 17782
spec 9942 17697 9943
spec 17783 5 17784
subst 17760 17769 17762 17780 17785
subst 17760 17762 17703 17767 17786
refl 17755
law 17788
subst 17759 17754 17703 17787 17789
+ 17727 1
+ 17725 17781
= 17791 17792
* 252 252
* 127 17794
* 17 17795
+ 17796 5
+ 17797 1
+ 17796 8
= 17798 17799
all 17800
spec 23 17701 2510
spec 17801 17702 17802
spec 17793 5 17803
subst 17753 17755 17704 17790 17804
refl 17748
law 17806
subst 17752 17747 17704 17805 17807
+ 17728 1
+ 17722 17791
= 17809 17810
* 17 16923
+ 17812 5
+ 17813 1
+ 17812 8
= 17814 17815
all 17816
spec 23 17698 2510
spec 17817 17714 17818
spec 17811 5 17819
subst 17746 17748 17705 17808 17820
refl 17741
law 17822
subst 17745 17740 17705 17821 17823
+ 17729 1
+ 17720 17809
= 17825 17826
* 17 854
+ 17828 5
+ 17829 1
+ 17828 8
= 17830 17831
all 17832
spec 23 17696 2510
spec 17833 17715 17834
spec 17827 5 17835
subst 17739 17741 17706 17824 17836
refl 17734
law 17838
subst 17738 17733 17706 17837 17839
+ 17730 1
+ 17719 17825
= 17841 17842
+ 17768 1
+ 17697 8
= 17844 17845
all 17846
spec 23 64 2510
spec 17847 17716 17848
spec 17843 5 17849
subst 17732 17734 17707 17840 17850
= 17711 42
= 17710 1
+ 17698 17
+ 64 17854
* 17855 9862
+ 17722 112
+ 17719 17857
* 17858 9915
= 17859 1
+ 64 17696
+ 17861 17715
+ 17719 17720
+ 17863 1
+ 17719 17744
= 17864 17865
spec 17847 17696 17848
spec 17866 17715 17867
* 64 9862
* 17854 9862
+ 17869 17870
* 17719 9915
* 17857 9915
+ 17872 17873
= 17874 1
+ 17861 17870
+ 17863 17873
= 17877 17864
= 17873 1
+ 17698 17701
+ 17880 17702
+ 17722 17725
+ 17882 1
+ 17722 17758
= 17883 17884
spec 17817 17701 17818
spec 17885 17702 17886
* 17698 9862
* 17 9862
+ 17888 17889
* 17722 9915
* 112 9915
+ 17891 17892
= 17893 1
+ 17880 17889
+ 17882 17892
= 17896 17883
= 17892 1
+ 17092 17697
* 112 51
+ 17900 17721
= 17901 17774
spec 53 17 2510
refl 17899
law 17904
subst 17902 17092 17 17903 17905
* 112 289
+ 17900 311
= 17907 17908
* 127 8
+ 1648 5880
= 17910 17911
all 17912
spec 74 17 2510
spec 17913 51 17914
spec 17909 112 17915
subst 17898 17899 17702 17906 17916
refl 17895
law 17918
subst 17897 17889 17702 17917 17919
+ 1 17892
= 17893 17921
= 17891 1
* 17698 51
* 17698 112
+ 17924 17925
* 17722 51
* 17722 127
+ 17927 17928
= 17929 1
+ 17698 17925
+ 17722 17928
= 17932 17751
= 17928 1
* 17697 112
* 1 17935
* 17721 127
* 5 17937
= 17938 59
* 17721 1
* 112 5880
= 17940 17941
all 9806
spec 86 17 2510
spec 17943 112 17944
spec 17942 112 17945
refl 17936
law 17947
subst 17939 17935 17700 17946 17948
* 17722 1
* 5 17940
= 17950 17951
spec 85 17697 9793
spec 17952 112 17953
subst 17934 17936 17701 17949 17954
refl 17931
law 17956
subst 17933 17925 17701 17955 17957
+ 1 17928
= 17929 17959
spec 53 17698 2510
refl 17926
law 17962
subst 17960 17924 17698 17961 17963
subst 17930 17931 17880 17958 17964
* 17722 289
+ 17927 17950
= 17966 17967
* 17812 8
* 17812 5
* 17812 1
+ 17970 17971
= 17969 17972
all 17973
spec 74 17698 2510
spec 17974 51 17975
spec 17968 112 17976
subst 17923 17926 17880 17965 17977
refl 17890
law 17979
subst 17922 17888 17880 17978 17980
subst 17894 17895 17881 17920 17981
* 17857 1
+ 17950 311
= 17983 17984
* 17813 1
+ 17971 59
= 17986 17987
all 17988
spec 80 17698 2510
spec 17989 17 17990
spec 17985 9862 17991
subst 17879 17890 17881 17982 17992
subst 17879 17881 17715 17887 17993
refl 17876
law 17995
subst 17878 17870 17715 17994 17996
+ 1 17873
= 17874 17998
= 17872 1
* 64 51
* 64 112
+ 18001 18002
* 17719 51
* 17719 127
+ 18004 18005
= 18006 1
+ 64 18002
+ 17719 18005
= 18009 17737
* 17719 1
* 5 70
= 18011 18012
spec 85 5 9793
spec 18013 112 18014
refl 18008
law 18016
subst 18010 18002 17696 18015 18017
+ 1 18005
= 18006 18019
spec 53 64 2510
refl 18003
law 18022
subst 18020 18001 64 18021 18023
subst 18007 18008 17861 18018 18024
* 17719 289
+ 18004 18011
= 18026 18027
* 17697 8
* 17697 5
* 17697 1
+ 18030 18031
= 18029 18032
all 18033
spec 74 64 2510
spec 18034 51 18035
spec 18028 112 18036
subst 18000 18003 17861 18025 18037
refl 17871
law 18039
subst 17999 17869 17861 18038 18040
subst 17875 17876 17862 17997 18041
* 17858 1
+ 18011 17983
= 18043 18044
* 17768 1
+ 18031 59
= 18046 18047
all 18048
spec 80 64 2510
spec 18049 17854 18050
spec 18045 9862 18051
subst 17860 17871 17862 18042 18052
subst 17860 17862 17717 17868 18053
* 17855 356
* 17858 618
= 18056 18043
= 618 1
spec 17476 51 17477
= 1 9927
= 9927 1
= 17261 193
add0 112
law 18063
refl 9894
law 18065
subst 18062 9638 112 18064 18066
addS 112 0
law 18068
subst 18061 9894 356 18067 18069
refl 9890
law 18071
subst 18060 9890 356 18070 18072
subst 18058 9890 9862 18059 18073
refl 18055
law 18075
subst 18057 356 9862 18074 18076
* 1 618
= 17710 18078
= 17709 1
+ 64 17698
+ 18081 17
+ 17719 17722
+ 18083 1
+ 17719 17751
= 18084 18085
spec 17847 17698 17848
spec 18086 17 18087
= 17709 9886
= 17708 1
* 1 17761
* 5 25
+ 17719 59
= 18092 18093
spec 73 5 17142
spec 18094 17697 18095
= 17708 59
= 1639 1
= 1639 42
spec 9797 17 9798
refl 502
law 18101
subst 18099 406 17697 18100 18102
subst 18098 17768 17761 17777 18103
refl 505
law 18105
subst 18097 502 17761 18104 18106
subst 18090 18091 18081 18096 18107
refl 506
law 18109
subst 18089 505 18081 18108 18110
subst 18080 18082 17855 18088 18111
refl 507
law 18113
subst 18079 506 17855 18112 18114
subst 17853 18055 17856 18077 18115
subst 17853 17856 17717 18054 18116
refl 508
law 18118
subst 17852 507 17717 18117 18119
subst 17713 17718 17707 17851 18120
subst 17712 508 17707 18121 18119
+ 17701 17761
+ 17698 18123
+ 17696 18124
+ 64 18125
+ 17 18126
+ 17 17721
+ 17725 18128
+ 17722 18129
+ 17720 18130
+ 17719 18131
+ 112 18132
= 18133 1
+ 17 18125
+ 64 18135
+ 112 18131
+ 17719 18137
= 18138 17737
= 18137 1
+ 17 18124
+ 17696 18141
+ 112 18130
+ 17720 18143
= 18144 17744
= 18143 1
+ 17 18123
+ 17698 18147
+ 112 18129
+ 17722 18149
= 18150 17751
= 18149 1
+ 17701 17762
+ 112 18128
+ 17725 18154
= 18155 17758
refl 18153
law 18157
subst 18156 17762 17703 17767 18158
+ 112 17758
+ 17725 113
= 18160 18161
spec 9923 17701 9924
spec 18162 17761 18163
subst 18152 18153 17704 18159 18164
refl 18148
law 18166
subst 18151 18147 17704 18165 18167
+ 112 17751
+ 17722 113
= 18169 18170
spec 9923 17698 9924
spec 18171 18123 18172
subst 18146 18148 17705 18168 18173
refl 18142
law 18175
subst 18145 18141 17705 18174 18176
+ 112 17744
+ 17720 113
= 18178 18179
spec 9923 17696 9924
spec 18180 18124 18181
subst 18140 18142 17706 18177 18182
refl 18136
law 18184
subst 18139 18135 17706 18183 18185
+ 112 17737
+ 17719 113
= 18187 18188
spec 9923 64 9924
spec 18189 18125 18190
subst 18134 18136 17707 18186 18191
= 17693 113
= 17692 1
+ 1 1286
+ 51 18195
* 18196 17761
+ 5 9789
+ 51 18198
* 18199 18128
= 18200 1
+ 17696 17880
+ 64 18202
+ 17761 18203
+ 17720 17882
+ 17719 18205
+ 18128 18206
= 18207 1
+ 17701 17697
+ 17698 18209
+ 17696 18210
+ 64 18211
+ 5 18212
+ 17725 17721
+ 17722 18214
+ 17720 18215
+ 17719 18216
+ 17 18217
= 18218 1
+ 5 18211
+ 64 18220
+ 17 18216
+ 17719 18222
= 18223 17737
= 18222 1
+ 5 18210
+ 17696 18226
+ 17 18215
+ 17720 18228
= 18229 17744
= 18228 1
+ 5 18209
+ 17698 18232
+ 17 18214
+ 17722 18234
= 18235 17751
+ 17 17758
+ 17725 25
= 18237 18238
spec 17330 17701 17331
spec 18239 17697 18240
refl 18233
law 18242
subst 18236 18232 18123 18241 18243
+ 17 17751
+ 17722 25
= 18245 18246
spec 17330 17698 17331
spec 18247 18209 18248
subst 18231 18233 18124 18244 18249
refl 18227
law 18251
subst 18230 18226 18124 18250 18252
+ 17 17744
+ 17720 25
= 18254 18255
spec 17330 17696 17331
spec 18256 18210 18257
subst 18225 18227 18125 18253 18258
refl 18221
law 18260
subst 18224 18220 18125 18259 18261
+ 17 17737
+ 17719 25
= 18263 18264
spec 17330 64 17331
spec 18265 18211 18266
subst 18219 18221 18126 18262 18267
+ 17697 18203
+ 5 18269
+ 17721 18206
+ 17 18271
= 18272 25
= 18271 1
+ 17697 18202
+ 64 18275
+ 17721 18205
+ 17719 18277
= 18278 17737
= 18277 1
+ 17697 17880
+ 17696 18281
+ 17721 17882
+ 17720 18283
= 18284 17744
= 18283 1
+ 17697 17701
+ 17698 18287
+ 17721 17725
+ 17722 18289
= 18290 17751
spec 17775 17701 17776
refl 18288
law 18293
subst 18291 18287 18209 18292 18294
+ 17721 17751
+ 17722 17773
= 18296 18297
+ 16923 8
+ 16923 1
+ 5 18300
= 18299 18301
all 18302
spec 34 17697 2510
spec 18303 17698 18304
spec 18298 17701 18305
subst 18286 18288 18210 18295 18306
refl 18282
law 18308
subst 18285 18281 18210 18307 18309
+ 17721 17744
+ 17720 17773
= 18311 18312
spec 18303 17696 18304
spec 18313 17880 18314
subst 18280 18282 18211 18310 18315
refl 18276
law 18317
subst 18279 18275 18211 18316 18318
+ 17721 17737
+ 17719 17773
= 18320 18321
spec 18303 64 18304
spec 18322 18202 18323
subst 18274 18276 18212 18319 18324
refl 18270
law 18326
subst 18273 18269 18212 18325 18327
+ 18128 1
+ 17 17773
= 18329 18330
spec 16997 17697 16998
spec 18331 18203 18332
subst 18208 18270 18213 18328 18333
subst 18208 18213 18126 18268 18334
* 51 17761
* 18195 17761
+ 18336 18337
* 51 18128
* 18198 18128
+ 18339 18340
= 18341 1
+ 17761 18337
+ 18128 18340
= 18344 18329
= 18340 1
+ 17696 17701
+ 18081 18347
+ 17720 17725
+ 18083 18349
= 18350 1
+ 17698 18347
+ 64 18352
+ 17722 18349
+ 17719 18354
= 18355 17737
+ 17722 17744
+ 17720 17751
= 18357 18358
+ 17812 1
+ 5 18360
= 17815 18361
all 18362
spec 34 17698 2510
spec 18363 17696 18364
spec 18359 17701 18365
refl 18353
law 18367
subst 18356 18352 18202 18366 18368
spec 18086 18347 18087
subst 18351 18353 18203 18369 18370
* 1286 17761
+ 18091 18372
* 5 18128
* 9789 18128
+ 18374 18375
= 18376 1
+ 18081 18372
+ 18083 18375
= 18379 18084
= 18375 1
* 1286 5
* 1286 17697
+ 18382 18383
* 9789 17
* 9789 17721
+ 18385 18386
= 18387 1
+ 17696 18383
+ 17720 18386
= 18390 17744
= 18386 1
* 112 17697
* 1 18393
* 127 17721
* 5 18395
= 18396 59
= 18395 1
* 406 112
* 1638 127
= 18400 8976
refl 18399
law 18402
subst 18401 406 17697 18100 18403
= 1 18400
* 1638 1
* 127 311
= 18406 18407
spec 9810 17 9811
spec 18408 112 18409
subst 18405 18399 18393 18410 18403
subst 18398 18399 17935 18404 18411
subst 18398 17935 17700 17946 18412
refl 18394
law 18414
subst 18397 18393 17700 18413 18415
spec 9792 17697 9794
subst 18392 18394 17701 18416 18417
refl 18389
law 18419
subst 18391 18383 17701 18418 18420
+ 1 18386
= 18387 18422
= 18385 1
* 1 148
* 5 146
= 18426 59
spec 9797 5 9798
refl 18425
law 18429
subst 18427 148 17695 18428 18430
spec 9792 5 9794
subst 18424 18425 17696 18431 18432
refl 18384
law 18434
subst 18423 18382 17696 18433 18435
subst 18388 18389 18347 18421 18436
* 9789 25
+ 18385 9790
= 18438 18439
* 17 252
* 18441 8
* 18441 5
* 18441 1
+ 18443 18444
= 18442 18445
all 18446
spec 74 1286 2510
spec 18447 5 18448
spec 18440 17697 18449
subst 18381 18384 18347 18437 18450
refl 18378
law 18452
subst 18380 18372 18347 18451 18453
+ 1 18375
= 18376 18455
refl 18373
law 18457
subst 18456 18091 18081 18096 18458
subst 18377 18378 18348 18454 18459
* 18198 1
+ 59 9790
= 18461 18462
spec 79 1286 17168
spec 18463 17761 18464
subst 18346 18373 18348 18460 18465
subst 18346 18348 18203 18371 18466
refl 18343
law 18468
subst 18345 18337 18203 18467 18469
+ 1 18340
= 18341 18471
= 18339 1
* 51 17697
+ 218 18474
* 51 17721
+ 10633 18476
= 18477 1
+ 5 18474
+ 17 18476
= 18480 25
spec 56 17697 2510
refl 18479
law 18483
subst 18481 18474 17697 18482 18484
+ 1 18476
= 18477 18486
spec 56 5 2510
refl 18475
law 18489
subst 18487 218 5 18488 18490
subst 18478 18479 17761 18485 18491
* 51 25
+ 10633 55
= 18493 18494
* 51 8
+ 218 55
= 18496 18497
all 18498
spec 74 51 2510
spec 18499 5 18500
spec 18495 17697 18501
subst 18473 18475 17761 18492 18502
refl 18338
law 18504
subst 18472 18336 17761 18503 18505
subst 18342 18343 18204 18470 18506
* 18199 1
+ 55 18461
= 18508 18509
spec 13578 18195 13579
spec 18510 17761 18511
subst 18201 18338 18204 18507 18512
subst 18201 18204 18126 18335 18513
* 18196 502
* 18199 1639
= 18516 18508
refl 18515
law 18518
subst 18517 502 17761 18104 18519
* 1 1639
= 17692 18521
= 723 1
+ 18195 51
+ 18198 51
= 18525 1
+ 51 1286
+ 1 18527
+ 5 289
+ 51 8
= 18529 18530
spec 34 1 2510
spec 33 51 18532
spec 18531 1286 18533
+ 1286 51
+ 1 18535
+ 9789 51
+ 5 18537
= 18538 8
+ 9789 1
+ 1 9789
= 18540 18541
spec 15 1286 2510
spec 18542 51 18543
refl 18536
law 18545
subst 18539 18535 18527 18544 18546
+ 18198 1
+ 5 18540
= 18548 18549
spec 22 1286 12785
spec 18550 51 18551
subst 18526 18536 18528 18547 18552
subst 18526 18528 18196 18534 18553
s 18195
= 1 18525
+ 18195 0
s 18557
+ 18198 0
s 18559
= 18560 193
add0 18195
law 18562
refl 18558
law 18564
subst 18561 18557 18195 18563 18565
addS 18195 0
law 18567
subst 18526 18558 18555 18566 18568
refl 18524
law 18570
subst 18556 18524 18555 18569 18571
= 723 193
= 625 1
* 9915 5
= 18575 1
+ 218 1648
= 18577 1
+ 1 311
+ 5 1648
= 18580 8
refl 18579
law 18582
subst 18581 311 1286 9799 18583
+ 1 1648
= 18577 18585
refl 13572
law 18587
subst 18586 55 1 6138 18588
subst 18578 18579 18195 18584 18589
* 9915 1
+ 55 5880
= 18591 18592
spec 13578 112 13579
spec 18593 1 18594
subst 18576 13572 18195 18590 18595
= 625 64
refl 361
law 18598
subst 18597 356 9862 18074 18599
subst 18574 13571 18195 18596 18600
refl 501
law 18602
subst 18573 361 18195 18601 18603
subst 18523 18555 18524 18572 18604
subst 18523 18524 18196 18554 18605
refl 503
law 18607
subst 18522 501 18196 18606 18608
subst 18194 18515 18197 18520 18609
subst 18194 18197 18126 18514 18610
refl 504
law 18612
subst 18193 503 18126 18611 18613
subst 17694 18127 17707 18192 18614
subst 17694 17707 508 18122 18615
gen 18616
gen 18617
gen 18618
gen 18619
mp 513 17691 18620
intro 18621
imp 480 16495
all 18623
imp 18624 89
all 18625
imp 18626 89
imp 204 18627
all 18628
spec 18628 1 2510
spec 92 1 2510
mp 92 18630 18631
intro 18632
imp 360 16495
all 18634
imp 18635 89
all 18636
imp 18637 89
imp 436 18638
imp 18628 18639
all 18640
= 7 0
imp 18642 89
all 18643
imp 18644 89
imp 18645 491
all 18646
imp 18647 89
all 18648
imp 18649 89
imp 97 18650
ind 18628
s 8614
* 18653 1
* 238 0
s 18655
= 18654 18656
imp 18657 89
all 18658
imp 18659 89
imp 18645 18660
all 18661
spec 18648 0 2510
spec 181 1 2510
imp 97 186
imp 236 18665
imp 108 3158
imp 13058 18667
all 18668
spec 125 193 2510
spec 18669 0 18670
spec 18666 1 18671
mp 18645 18672 2510
mp 97 18673 8254
mp 180 18664 18674
intro 18675
dne 18676
intro 18677
gen 18678
mp 18662 18663 18679
intro 18680
intro 18681
mp 18651 18652 18682
spec 6166 5 6168
mp 102 18684 6170
mp 436 18685 2510
mp 204 2510 18686
= 7 618
imp 18688 89
all 18689
imp 18690 89
* 2165 17
s 18692
= 16505 18693
imp 18694 89
all 18695
imp 18696 89
imp 18691 18697
all 18698
imp 18699 89
all 18700
imp 18701 89
* 441 5
= 18703 16685
imp 18704 89
all 18705
imp 18706 89
imp 18707 89
all 18708
* 571 5
= 18710 16696
imp 18711 89
all 18712
imp 18713 89
imp 18714 89
all 18715
imp 18716 89
imp 1673 18717
imp 6219 18718
imp 15343 18719
imp 1624 18720
imp 2456 15386
imp 302 18722
all 18723
* 742 5
s 16721
= 18725 18726
imp 18727 89
all 18728
imp 18729 89
imp 18730 89
all 18731
imp 18732 89
imp 436 18733
imp 15463 18734
imp 18724 18735
imp 1766 18736
all 18737
= 59 747
imp 18739 89
all 18740
imp 18741 89
imp 421 18742
imp 302 18743
all 18744
* 775 5
* 987 1
s 18747
= 18746 18748
imp 18749 89
all 18750
imp 18751 89
imp 18752 89
all 18753
imp 18754 89
imp 436 18755
imp 432 18756
imp 18745 18757
imp 2864 18758
all 18759
all 18760
spec 457 112 2510
spec 18761 17 18762
spec 18738 17 18763
spec 18721 5 18764
mp 417 18765 2510
mp 428 18766 2510
mp 5306 18767 5308
mp 797 18768 2510
= 7 620
imp 18770 89
all 18771
imp 18772 89
* 1144 17
s 18774
= 16838 18775
imp 18776 89
all 18777
imp 18778 89
imp 18773 18779
all 18780
imp 18781 89
all 18782
imp 18783 89
= 7 846
imp 18785 89
all 18786
imp 18787 89
* 15579 1
* 3784 17
s 18790
= 18789 18791
imp 18792 89
all 18793
imp 18794 89
imp 18788 18795
all 18796
imp 18797 89
all 18798
imp 18799 89
* 127 18775
+ 18801 17
* 1144 18802
s 18803
= 16838 18804
imp 18805 89
all 18806
imp 18807 89
imp 18773 18808
all 18809
* 17 16685
+ 18811 1
spec 18798 18812 2510
* 775 1
= 18814 5
imp 18815 89
all 18816
imp 18817 89
s 16915
* 16554 18819
* 112 18819
+ 18821 5
* 2165 18822
s 18823
= 1 18804
* 1144 1
s 18826
* 127 18827
+ 18828 1
* 1144 18829
s 18830
* 16812 18827
= 18831 18832
* 3784 1
s 18834
* 5 18835
+ 18836 1
* 3784 18837
s 18838
* 3784 5
s 18840
* 18841 18835
= 18839 18842
all 18843
spec 468 2165 2510
spec 18844 112 18845
spec 18833 5 18846
refl 18824
law 18848
subst 18825 18824 18820 18847 18849
* 16812 18775
= 16838 18851
imp 18852 89
all 18853
imp 18854 89
* 3784 252
s 18856
= 18814 18857
imp 18858 89
all 18859
imp 18860 89
* 18857 5
= 18814 18862
imp 18863 89
all 18864
imp 18865 89
imp 18861 18866
= 16766 17
imp 18868 89
all 18869
imp 18870 89
= 16766 69
imp 18872 89
all 18873
imp 18874 89
imp 18871 18875
all 18876
* 193 569
s 18878
spec 322 18879 2510
spec 18877 16554 18880
spec 18867 18819 18881
= 18789 18857
imp 18883 89
all 18884
imp 18885 89
imp 1785 18886
spec 18887 1 2510
spec 209 127 16443
spec 325 1 2510
spec 324 127 18890
mp 18773 18891 2510
mp 6193 18889 18892
mp 1800 18893 2510
mp 1647 18888 18894
mp 16842 18882 18895
mp 18855 2510 18896
intro 18897
* 3784 112
s 18899
* 18857 18900
= 18789 18901
imp 18902 89
all 18903
imp 18904 89
subst 1994 1 127 2510 5745
* 846 747
s 18907
* 18908 1
= 18909 5
imp 18910 89
all 18911
imp 18912 89
* 18819 16554
= 1 18851
* 16812 1
* 1 16812
= 18916 18917
spec 66 16554 2510
spec 18918 18819 18919
refl 18820
law 18921
subst 18915 18820 18914 18920 18922
* 14692 1
= 18924 18775
imp 18925 89
all 18926
imp 18927 89
= 18909 18900
imp 18929 89
all 18930
imp 18931 89
* 18900 5
= 18909 18933
imp 18934 89
all 18935
imp 18936 89
imp 18932 18937
* 2525 780
s 18939
* 18940 1
= 18941 17
imp 18942 89
all 18943
imp 18944 89
= 18941 69
imp 18946 89
all 18947
imp 18948 89
imp 18945 18949
all 18950
spec 322 14663 2510
spec 18951 18819 18952
spec 18938 16554 18953
* 14663 17
= 18955 18819
spec 18926 17 2510
mp 18956 18957 2510
intro 18958
mp 18928 18954 18959
subst 18913 18914 18820 18923 18960
subst 18905 127 1 18906 18961
mp 18855 2510 18962
intro 18963
mp 1800 18898 18964
intro 18965
dne 18966
subst 18818 18820 18824 18850 18967
intro 18968
gen 18969
mp 18810 18813 18970
intro 18971
mp 18800 2510 18972
intro 18973
gen 18974
mp 18706 2510 18975
intro 18976
dne 18977
mp 18784 2510 18978
intro 18979
gen 18980
mp 18709 18769 18981
intro 18982
dne 18983
mp 18702 2510 18984
intro 18985
gen 18986
mp 18626 18687 18987
intro 18988
dne 18989
intro 18990
intro 18991
gen 18992
mp 18641 18683 18993
mp 18629 18633 18994
intro 18995
intro 18996
gen 18997
gen 18998
mp 500 18622 18999
intro 19000
s 148
* 17 19002
+ 19003 5
* 112 19004
s 19005
= 19006 1
* 17 17
* 5 19008
* 1 19009
+ 2563 17719
+ 19010 19011
+ 51 19012
s 406
* 19014 19002
= 1 19015
= 19015 1
+ 51 17719
+ 51 2563
* 19018 19019
+ 51 17697
+ 51 17695
* 19021 19022
= 19023 1
+ 19010 17719
+ 19019 19025
* 5 17700
+ 19027 17697
+ 19022 19028
= 19029 1
+ 2563 19025
+ 51 19031
+ 17695 19028
+ 51 19033
= 19034 289
+ 19027 1
+ 17695 19036
+ 17695 1
+ 19027 19038
= 19037 19039
+ 13954 8
+ 13954 1
+ 5 19042
= 19041 19043
all 19044
spec 34 2563 2510
spec 19045 19010 19046
spec 19040 17719 19047
refl 19032
law 19049
subst 19035 19031 19012 19048 19050
+ 19022 1
+ 51 19038
= 19052 19053
+ 13574 1
= 19055 18530
all 19056
spec 23 51 2510
spec 19057 2563 19058
spec 19054 19025 19059
subst 19030 19032 19013 19051 19060
* 51 19019
* 17719 19019
+ 19062 19063
* 51 19022
* 17697 19022
+ 19065 19066
= 19067 1
+ 19019 19063
+ 19022 19066
= 19070 19052
= 19066 1
+ 17719 19010
+ 17697 1
+ 1 17697
= 19074 19075
spec 15 17719 2510
spec 19076 19010 19077
* 17719 2563
+ 18004 19079
* 17697 51
* 17697 17695
+ 19081 19082
= 19083 1
+ 17719 19079
+ 17697 19082
= 19086 19074
= 19082 1
* 1 19008
* 5 19089
* 5 17699
* 17 19091
= 19092 1
* 64 19008
spec 18013 19008 18014
* 59 19008
* 69 17699
* 1 17699
= 19097 19098
= 70 2563
spec 66 5 2510
spec 19100 1 19101
refl 19096
law 19103
subst 19099 59 64 19102 19104
= 1 19097
spec 12810 1 12811
spec 84 19008 19107
subst 19106 19096 19090 19108 19104
subst 19093 19096 19094 19105 19109
subst 19093 19094 19010 19095 19110
* 17 2563
* 5 19112
* 112 17695
* 17 19114
= 19115 70
= 19114 1
* 2563 17
* 17695 1
* 5 311
= 19119 19120
spec 85 17 9793
spec 19121 17 19122
* 70 17
* 148 112
= 19125 1286
= 311 1286
spec 66 17 2510
spec 19127 1 19128
refl 19124
law 19130
subst 19126 70 2563 19129 19131
= 1 19125
spec 17943 1 17944
spec 12809 17 19134
subst 19133 19124 19112 19135 19131
subst 19117 19124 19118 19132 19136
subst 19117 19118 19089 19123 19137
refl 19113
law 19139
subst 19116 19112 19089 19138 19140
* 17 311
= 18031 19142
spec 12810 17 12811
spec 19143 2563 19144
subst 19088 19113 19090 19141 19145
subst 19088 19090 19010 19111 19146
refl 19085
law 19148
subst 19087 19079 19010 19147 19149
+ 1 19082
= 19083 19151
spec 53 17719 2510
refl 19080
law 19154
subst 19152 18004 17719 19153 19155
subst 19084 19085 19073 19150 19156
* 17697 289
+ 19081 18031
= 19158 19159
* 17721 8
* 17721 5
+ 19162 17940
= 19161 19163
all 19164
spec 74 17719 2510
spec 19165 51 19166
spec 19160 2563 19167
subst 19072 19080 19073 19157 19168
subst 19072 19073 19025 19078 19169
refl 19069
law 19171
subst 19071 19063 19025 19170 19172
+ 1 19066
= 19067 19174
= 19065 1
* 51 51
* 51 2563
+ 19177 19178
* 51 17695
+ 19177 19180
= 19181 1
+ 51 19178
+ 51 19180
= 19184 289
spec 56 2563 2510
refl 19183
law 19187
subst 19185 19178 2563 19186 19188
+ 1 19180
= 19181 19190
spec 56 51 2510
refl 19179
law 19193
subst 19191 19177 51 19192 19194
subst 19182 19183 19019 19189 19195
* 51 289
+ 19177 55
= 19197 19198
spec 18499 51 18500
spec 19199 2563 19200
subst 19176 19179 19019 19196 19201
refl 19064
law 19203
subst 19175 19062 19019 19202 19204
subst 19068 19069 19026 19173 19205
* 19021 1
+ 55 18031
= 19207 19208
spec 13578 17719 13579
spec 19209 19019 19210
subst 19024 19064 19026 19206 19211
subst 19024 19026 19013 19061 19212
* 19018 459
* 19021 19002
= 19215 19207
= 19002 1
+ 2563 51
+ 1 17695
= 19038 19219
spec 15 2563 2510
spec 19220 51 19221
s 2563
+ 17695 51
= 1 19224
= 19224 1
+ 2563 0
s 19227
+ 17695 0
s 19229
= 19230 193
add0 2563
law 19232
refl 19228
law 19234
subst 19231 19227 2563 19233 19235
addS 2563 0
law 19237
subst 19226 19228 19223 19236 19238
refl 19218
law 19240
subst 19225 19218 19223 19239 19241
= 19002 193
refl 459
law 19244
subst 19243 70 2563 19129 19245
subst 19217 19223 19218 19242 19246
subst 19217 19218 19019 19222 19247
refl 19214
law 19249
subst 19216 459 19019 19248 19250
* 1 19002
= 19015 19252
= 19014 1
+ 17719 51
spec 19076 51 19077
s 17719
+ 17697 51
= 1 19258
= 19258 1
+ 17719 0
s 19261
+ 17697 0
s 19263
= 19264 193
add0 17719
law 19266
refl 19262
law 19268
subst 19265 19261 17719 19267 19269
addS 17719 0
law 19271
subst 19260 19262 19257 19270 19272
refl 19255
law 19274
subst 19259 19255 19257 19273 19275
= 19014 193
spec 19127 5 19128
refl 464
law 19279
subst 19277 69 17719 19278 19280
subst 19254 19257 19255 19276 19281
subst 19254 19255 19018 19256 19282
refl 465
law 19284
subst 19253 464 19018 19283 19285
subst 19017 19214 19020 19251 19286
subst 19017 19020 19013 19213 19287
subst 19016 465 19013 19288 19285
+ 19012 51
+ 17695 17697
+ 19027 19291
+ 19292 51
= 19293 1
+ 51 19011
+ 19010 19295
+ 19027 289
+ 51 19036
= 19297 19298
* 17 17724
+ 19300 8
+ 19300 1
+ 5 19302
= 19301 19303
all 19304
spec 34 19010 2510
spec 19305 51 19306
spec 19299 19011 19307
+ 19011 51
+ 19010 19309
+ 19291 51
+ 19027 19311
= 19312 19036
= 19311 1
+ 2563 19018
+ 17695 289
= 19316 19053
spec 19045 51 19046
spec 19317 17719 19318
+ 2563 19255
+ 17695 19258
= 19321 19038
refl 19320
law 19323
subst 19322 19255 19018 19256 19324
+ 19291 1
+ 17695 19074
= 19326 19327
+ 13954 5
+ 19329 1
= 19330 19041
all 19331
spec 23 2563 2510
spec 19332 17719 19333
spec 19328 51 19334
subst 19314 19320 19315 19325 19335
subst 19314 19315 19295 19319 19336
refl 19310
law 19338
subst 19313 19309 19295 19337 19339
+ 19292 1
+ 19027 19326
= 19341 19342
+ 19300 5
+ 19344 1
= 19345 19301
all 19346
spec 23 19010 2510
spec 19347 19011 19348
spec 19343 51 19349
subst 19294 19310 19296 19340 19350
subst 19294 19296 19013 19308 19351
s 19012
= 1 19293
+ 19012 0
s 19355
+ 19292 0
s 19357
= 19358 193
add0 19012
law 19360
refl 19356
law 19362
subst 19359 19355 19012 19361 19363
addS 19012 0
law 19365
subst 19294 19356 19353 19364 19366
refl 19290
law 19368
subst 19354 19290 19353 19367 19369
= 19006 193
= 19005 1
* 1 17719
+ 19373 5
+ 1 19374
* 17 19375
* 5 17697
+ 19377 17
+ 5 19378
* 112 19379
= 19380 1
* 17 19374
+ 70 19382
* 112 19378
+ 148 19384
= 19385 1
+ 2563 19382
+ 17695 19384
= 19388 19038
= 19384 1
* 17 19373
+ 19391 69
* 112 19377
+ 19393 406
= 19394 1
+ 19010 69
+ 19027 406
= 19397 19036
refl 19396
law 19399
subst 19398 69 17719 19278 19400
+ 1 406
= 19394 19402
= 19393 1
* 17 17719
* 1 19405
* 5 18393
= 19407 59
= 18393 1
* 17719 17
spec 19143 17 19144
* 69 17
= 18399 1286
refl 19412
law 19414
subst 19413 69 17719 19278 19415
= 1 18399
* 406 1
* 112 70
= 19418 19419
spec 17943 5 17944
spec 19420 17 19421
subst 19417 19412 19405 19422 19415
subst 19409 19412 19410 19416 19423
subst 19409 19410 19009 19411 19424
refl 19406
law 19426
subst 19408 19405 19009 19425 19427
* 2563 17719
spec 19121 17719 19122
* 70 17719
* 148 17697
= 19432 17698
refl 19431
law 19434
subst 19433 70 2563 19129 19435
= 1 19432
spec 12809 17719 19134
subst 19437 19431 19391 19438 19435
subst 19404 19431 19429 19436 19439
subst 19404 19429 19406 19430 19440
subst 19404 19406 19010 19428 19441
refl 19392
law 19443
subst 19403 19391 19010 19442 19444
subst 19395 19396 19025 19401 19445
+ 19377 1
* 112 19447
+ 19393 311
= 19448 19449
spec 17913 19373 17914
spec 19450 5 19451
subst 19390 19392 19025 19446 19452
refl 19387
law 19454
subst 19389 19382 19025 19453 19455
+ 1 19384
= 19385 19457
refl 19383
law 19459
subst 19458 70 2563 19129 19460
subst 19386 19387 19031 19456 19461
spec 17913 1 17914
spec 17105 19374 19463
subst 19381 19383 19031 19462 19464
subst 19381 19031 19012 19048 19465
= 19005 311
= 19004 1
+ 19374 1
+ 19378 5
= 19470 1
+ 19373 13
+ 19377 8
+ 5 19447
= 19473 19474
* 17 17721
+ 19476 8
+ 19476 1
+ 5 19478
= 19477 19479
all 19480
spec 34 19373 2510
spec 19481 1 19482
spec 19475 5 19483
+ 19373 8
+ 19377 18
= 19486 19447
refl 19485
law 19488
subst 19487 8 13 17288 19489
+ 19378 1
+ 19377 25
= 19491 19492
+ 19476 5
+ 19494 1
= 19495 19477
all 19496
spec 23 19373 2510
spec 19497 5 19498
spec 19493 1 19499
subst 19471 19485 19472 19490 19500
subst 19471 19472 19375 19484 19501
= 19004 13
= 19003 1
* 5 19019
* 17 19022
= 19506 1
+ 5 19373
spec 16469 19373 16470
* 5 2563
+ 17089 19510
* 17 17695
+ 17092 19512
= 19513 1
+ 5 19510
+ 17 19512
= 19516 25
= 19512 1
* 64 17
spec 18013 17 18014
* 59 17
* 69 112
= 19522 1286
refl 19521
law 19524
subst 19523 59 64 19102 19525
= 1 19522
spec 84 17 19107
subst 19527 19521 19510 19528 19525
subst 19518 19521 19519 19526 19529
subst 19518 19519 19373 19520 19530
refl 19515
law 19532
subst 19517 19510 19373 19531 19533
+ 1 19512
= 19513 19535
refl 19511
law 19537
subst 19536 17089 5 9605 19538
subst 19514 19515 19508 19534 19539
spec 17121 2563 17122
subst 19507 19511 19508 19540 19541
subst 19507 19508 19374 19509 19542
= 19003 70
refl 460
law 19545
subst 19544 459 19019 19248 19546
subst 19504 19505 19374 19543 19547
refl 461
law 19549
subst 19503 460 19374 19548 19550
subst 19468 19469 19375 19502 19551
refl 462
law 19553
subst 19467 461 19375 19552 19554
subst 19372 19376 19012 19466 19555
refl 463
law 19557
subst 19371 462 19012 19556 19558
subst 19007 19353 19290 19370 19559
subst 19007 19290 19013 19352 19560
subst 19007 19013 465 19289 19561
gen 19562
gen 19563
gen 19564
mp 469 19001 19565
intro 19566
* 5896 5
* 14663 1
s 19569
= 19568 19570
imp 19571 89
all 19572
imp 19573 89
imp 19574 89
all 19575
imp 19576 89
= 58 252
imp 19578 89
all 19579
spec 15342 193 2510
spec 293 1 2510
mp 293 19581 19582
= 113 127
imp 19584 89
all 19585
imp 19586 89
imp 692 186
imp 1958 19588
spec 18669 17 18670
spec 19589 112 19590
+ 193 5
= 19592 17
spec 478 5 2510
+ 6 17
= 19595 1
+ 51 13
+ 168 5
= 1 19598
= 19598 1
+ 9860 5
= 19601 1
+ 51 18
= 19603 289
refl 18530
law 19605
subst 19604 8 13 17288 19606
+ 9860 1
+ 51 25
= 19608 19609
spec 19057 5 19058
spec 19610 1 19611
subst 19602 18530 19597 19607 19612
= 19598 13
= 168 1
spec 16469 51 16470
= 1 9885
= 9885 1
= 9893 193
refl 6122
law 19620
subst 19619 3671 5 3673 19621
addS 5 0
law 19623
subst 19618 6122 6 19622 19624
refl 6118
law 19626
subst 19617 6118 6 19625 19627
subst 19615 6118 13574 19616 19628
refl 7
law 19630
subst 19614 6 13574 19629 19631
subst 19600 19055 19597 19613 19632
subst 19599 7 19597 19633 19631
+ 289 5
spec 19057 1 19058
spec 19056 5 19636
= 19595 42
refl 19592
law 19639
subst 19638 193 289 6133 19640
subst 19596 19635 19597 19637 19641
subst 19596 19597 7 19634 19642
subst 19596 7 17 2510 19643
mp 19593 19594 19644
intro 19645
mp 480 19591 19646
mp 19587 19647 2510
mp 1673 19583 19648
* 936 5
s 18924
= 19650 19651
imp 19652 89
all 19653
imp 19654 89
imp 19655 89
all 19656
imp 19657 89
* 5896 1
* 5895 5895
* 5895 19660
s 19661
= 19659 19662
imp 19663 89
all 19664
= 289 5895
imp 19666 89
all 19667
imp 19668 89
spec 404 437 2510
= 289 625
imp 19671 89
all 19672
imp 19673 89
imp 302 19674
imp 8568 19675
spec 309 168 2510
spec 19676 252 19677
mp 8564 19678 16664
mp 1766 19679 2510
mp 19669 19670 19680
* 2150 5
s 18909
= 19682 19683
imp 19684 89
all 19685
imp 19686 89
imp 19687 89
all 19688
imp 19689 89
* 618 17
* 618 935
* 19691 19692
+ 19693 5
* 936 19694
= 19695 19651
imp 19696 89
all 19697
imp 19698 89
* 356 5895
* 8640 19700
+ 19701 1
spec 19688 19702 2510
* 5896 19702
* 14663 19701
s 19705
= 19704 19706
spec 19697 19701 2510
= 19695 1
* 5896 19701
+ 19710 19659
* 936 19693
+ 19712 19650
= 19713 1
+ 19710 19662
* 935 935
* 935 19716
s 19717
+ 19712 19718
= 19719 1
* 570 19701
s 19721
+ 19710 19722
* 5456 19693
s 19724
+ 19712 19725
= 19726 1
+ 5896 570
* 19728 19701
s 19729
+ 936 5456
* 19731 19693
s 19732
* 1 19693
s 19734
= 19733 19735
= 1 14692
= 14692 1
+ 356 168
* 19739 569
s 19740
+ 618 356
* 19742 576
s 19743
= 19744 1
+ 5895 570
s 19746
= 1 19731
+ 936 1
+ 935 1
s 19750
= 19749 19751
spec 11 5895 2510
spec 19752 570 19753
refl 19728
law 19755
subst 19748 19728 19747 19754 19756
= 19744 193
* 19742 1
+ 628 361
= 19759 19760
+ 620 5
* 19762 1
+ 15938 59
= 19763 19764
all 19765
spec 80 356 2510
spec 19766 168 19767
spec 19761 569 19768
refl 19741
law 19770
subst 19758 19740 19746 19769 19771
subst 19745 19747 19728 19757 19772
s 9686
= 14692 19774
+ 356 17
s 19776
= 1 19742
addS 356 17
law 19779
refl 19739
law 19781
subst 19778 19739 19777 19780 19782
= 620 193
+ 618 112
= 1 19785
refl 19776
law 19787
subst 19786 19776 127 2510 19788
refl 618
law 19790
subst 19784 127 19776 19789 19791
subst 17257 19777 19739 19783 19792
refl 14663
law 19794
subst 19775 618 19739 19793 19795
subst 19738 19741 19728 19773 19796
subst 19737 14663 19728 19797 19795
refl 19730
law 19799
subst 19736 19728 14663 19798 19800
+ 19710 19721
s 19802
+ 19712 19724
s 19804
= 19805 193
= 1 19732
* 19731 1
* 936 1
* 5456 1
+ 19809 19810
= 19808 19811
+ 2150 5
* 19813 1
* 2150 1
+ 19815 59
= 19814 19816
all 19817
spec 80 5896 2510
spec 19818 570 19819
spec 19812 19701 19820
refl 19729
law 19822
subst 19807 19729 19802 19821 19823
refl 19803
law 19825
subst 19806 19802 19729 19824 19826
addS 19710 19721
law 19828
subst 19727 19803 19730 19827 19829
subst 19727 19730 19706 19801 19830
+ 19712 193
= 19719 19832
= 1 19724
= 19724 1
* 168 8640
* 569 19700
* 19836 19837
* 576 19692
* 1 19839
= 19840 19717
* 356 19691
= 1 19842
= 19842 1
* 356 8626
* 356 17
* 618 19846
= 19847 628
refl 19845
law 19849
subst 19848 8626 569 2510 19850
+ 19377 17695
+ 17719 19852
+ 5 19853
= 1 19847
= 19847 1
+ 5 17719
* 9862 19857
* 9915 17702
= 19859 1
+ 19857 19852
+ 17702 1
+ 17 19074
= 19862 19863
spec 16997 17719 16998
spec 19864 19852 19865
* 51 19857
* 112 19857
+ 19867 19868
* 51 17702
* 127 17702
+ 19870 19871
= 19872 1
+ 19857 19868
+ 17702 19871
= 19875 19862
= 19871 1
+ 17695 19377
+ 1 13954
= 19042 19879
spec 15 17695 2510
spec 19880 19377 19881
* 112 17719
+ 148 19883
* 127 17697
+ 146 19885
= 19886 1
+ 17695 19883
+ 13954 19885
= 19889 19042
= 19885 1
* 5 406
* 17 1638
= 19893 70
refl 19892
law 19895
subst 19894 406 17697 18100 19896
* 17695 17
* 13954 1
* 17 5880
= 19899 19900
spec 12810 112 12811
spec 19901 17 19902
* 148 17
* 146 112
= 19905 1286
refl 19904
law 19907
subst 19906 148 17695 18428 19908
= 1 19905
* 146 1
* 127 70
= 19911 19912
spec 9810 5 9811
spec 19913 17 19914
subst 19910 19904 19883 19915 19908
subst 19891 19904 19898 19909 19916
subst 19891 19898 19892 19903 19917
subst 19891 19892 19377 19897 19918
refl 19888
law 19920
subst 19890 19883 19377 19919 19921
+ 1 19885
= 19886 19923
refl 19884
law 19925
subst 19924 148 17695 18428 19926
subst 19887 19888 19878 19922 19927
* 127 25
+ 146 5880
= 19929 19930
* 252 8
+ 5610 5911
= 19932 19933
all 19934
spec 74 112 2510
spec 19935 5 19936
spec 19931 17719 19937
subst 19877 19884 19878 19928 19938
subst 19877 19878 19852 19882 19939
refl 19874
law 19941
subst 19876 19868 19852 19940 19942
+ 1 19871
= 19872 19944
= 19870 1
* 51 17719
+ 218 19947
+ 10633 18474
= 19949 1
+ 5 19947
+ 17 18474
= 19952 25
spec 56 17719 2510
refl 19951
law 19955
subst 19953 19947 17719 19954 19956
+ 1 18474
= 19949 19958
refl 19948
law 19960
subst 19959 218 5 18488 19961
subst 19950 19951 19857 19957 19962
spec 18495 17719 18501
subst 19946 19948 19857 19963 19964
refl 19869
law 19966
subst 19945 19867 19857 19965 19967
subst 19873 19874 19861 19943 19968
spec 18593 19857 18594
subst 19860 19869 19861 19969 19970
subst 19860 19861 19854 19866 19971
* 9862 8626
* 9915 19846
= 19974 18591
= 19846 1
* 9860 5
* 9862 17
= 19978 1
+ 218 69
+ 10633 406
= 19981 1
+ 5 69
+ 17 406
= 19984 25
refl 19983
law 19986
subst 19985 69 17719 19278 19987
= 19981 19402
refl 19980
law 19990
subst 19989 218 5 18488 19991
subst 19982 19983 19857 19988 19992
spec 13573 5 13580
subst 19979 19980 19857 19993 19994
= 19846 2563
refl 8626
law 19997
subst 19996 168 9860 9905 19998
subst 19976 19977 19857 19995 19999
refl 19973
law 20001
subst 19975 8626 19857 20000 20002
* 1 19846
= 19847 20004
subst 20005 356 9862 18074 19850
subst 19856 19973 19858 20003 20006
subst 19856 19858 19854 19972 20007
subst 19855 19845 19854 20008 19850
+ 5 17695
* 9860 20010
+ 17 13954
* 9862 20012
= 20013 1
+ 17719 19377
+ 20010 20015
+ 17697 19476
+ 20012 20017
= 20018 1
+ 17695 20015
+ 5 20020
+ 13954 20017
+ 17 20022
= 20023 25
= 20022 1
+ 17719 19878
+ 13954 19476
+ 17697 20027
= 20028 19074
refl 20026
law 20030
subst 20029 19878 19852 19882 20031
+ 13954 19074
+ 17697 19042
= 20033 20034
+ 854 8
+ 854 1
+ 5 20037
= 20036 20038
all 20039
spec 34 17695 2510
spec 20040 17719 20041
spec 20035 19377 20042
subst 20025 20026 19853 20032 20043
refl 20021
law 20045
subst 20024 20020 19853 20044 20046
+ 20012 1
+ 17 19042
= 20048 20049
spec 16997 17695 16998
spec 20050 20015 20051
subst 20019 20021 19854 20047 20052
* 51 20010
* 17 20010
+ 20054 20055
* 51 20012
* 112 20012
+ 20057 20058
= 20059 1
+ 20010 20055
+ 20012 20058
= 20062 20048
= 20058 1
+ 69 19512
* 112 13954
+ 406 20066
= 20067 1
+ 17719 19512
+ 17697 20066
= 20070 19074
= 20066 1
* 17719 112
spec 19143 112 19144
* 406 127
= 20075 8976
refl 19522
law 20077
subst 20076 69 17719 19278 20078
= 1 20075
spec 19420 112 19421
subst 20080 19522 19512 20081 20078
subst 20072 19522 20073 20079 20082
subst 20072 20073 19377 20074 20083
refl 20069
law 20085
subst 20071 19512 19377 20084 20086
+ 1 20066
= 20067 20088
refl 20065
law 20090
subst 20089 69 17719 19278 20091
subst 20068 20069 20015 20087 20092
* 112 25
+ 406 311
= 20094 20095
spec 17913 5 17914
spec 20096 17695 20097
subst 20064 20065 20015 20093 20098
refl 20061
law 20100
subst 20063 20055 20015 20099 20101
+ 1 20058
= 20059 20103
= 20057 1
+ 218 19180
* 51 13954
+ 10633 20107
= 20108 1
+ 5 19180
+ 17 20107
= 20111 25
spec 56 17695 2510
refl 20110
law 20114
subst 20112 19180 17695 20113 20115
+ 1 20107
= 20108 20117
refl 20106
law 20119
subst 20118 218 5 18488 20120
subst 20109 20110 20010 20116 20121
spec 18495 17695 18501
subst 20105 20106 20010 20122 20123
refl 20056
law 20125
subst 20104 20054 20010 20124 20126
subst 20060 20061 20016 20102 20127
spec 13573 20010 13580
subst 20014 20056 20016 20128 20129
subst 20014 20016 19854 20053 20130
* 9860 8640
* 9862 19691
= 20133 13571
= 19691 1
* 9862 5
* 9915 17
= 20137 1
+ 218 148
+ 10633 146
= 20140 1
+ 5 148
+ 17 146
= 20143 25
refl 20142
law 20145
subst 20144 148 17695 18428 20146
+ 1 146
= 20140 20148
refl 20139
law 20150
subst 20149 218 5 18488 20151
subst 20141 20142 20010 20147 20152
spec 18593 5 18594
subst 20138 20139 20010 20153 20154
= 19691 2563
refl 8640
law 20157
subst 20156 356 9862 18074 20158
subst 20135 20136 20010 20155 20159
refl 20132
law 20161
subst 20134 8640 20010 20160 20162
* 1 19691
= 19842 20164
refl 19836
law 20166
subst 20165 168 9860 9905 20167
subst 19844 20132 20011 20163 20168
subst 19844 20011 19854 20131 20169
subst 19844 19854 19845 20009 20170
subst 19844 19845 5895 19851 20171
subst 19843 19836 5895 20172 20167
* 935 1
= 20174 19717
= 1 19839
= 19839 1
* 569 356
* 20178 5895
* 576 618
* 20180 935
* 1 935
= 20181 20182
= 8124 9686
spec 66 569 2510
spec 20184 356 20185
refl 20179
law 20187
subst 20183 20178 5895 20186 20188
= 1 20181
* 20180 1
* 576 628
= 20191 20192
* 7832 1
* 747 59
= 20194 20195
all 20196
spec 86 569 2510
spec 20197 356 20198
spec 20193 5895 20199
subst 20190 20179 19837 20200 20188
subst 20177 20179 19660 20189 20201
refl 19837
law 20203
subst 20176 19837 19660 20202 20204
refl 19661
law 20206
subst 20175 19660 19837 20205 20207
subst 19841 5895 19836 20173 20208
* 19691 1
* 5456 20210
* 19842 8124
= 20211 20212
* 5521 59
* 625 1862
= 20214 20215
all 20216
* 10547 59
* 1415 70
= 20218 20219
all 20220
all 20221
spec 412 168 2510
spec 20222 569 20223
spec 20217 8640 20224
spec 20213 19700 20225
subst 19835 19838 19661 20209 20226
refl 19721
law 20228
subst 19834 19721 19661 20227 20229
refl 19715
law 20231
subst 19833 19661 19721 20230 20232
subst 19720 19723 19706 19831 20233
+ 19712 1
= 19713 20235
refl 19711
law 20237
subst 20236 19659 19662 2510 20238
subst 19714 19715 19706 20234 20239
+ 19693 1
* 936 20241
+ 19712 19809
= 20242 20243
* 2150 8
+ 19682 19815
= 20245 20246
all 20247
spec 74 5896 2510
spec 20248 19701 20249
spec 20244 1 20250
subst 19709 19711 19706 20240 20251
mp 19707 19708 20252
intro 20253
mp 19699 19703 20254
intro 20255
mp 19690 2510 20256
intro 20257
gen 20258
mp 19665 19681 20259
intro 20260
dne 20261
mp 19658 2510 20262
intro 20263
gen 20264
mp 19580 19649 20265
intro 20266
dne 20267
mp 19577 2510 20268
intro 20269
gen 20270
mp 435 2510 20271
intro 20272
dne 20273
intro 20274
intro 20275
intro 20276
intro 20277
gen 20278
gen 20279
gen 20280
gen 20281
mp 458 19567 20282
intro 20283
* 1638 69
= 20285 1
* 112 83
* 112 69
* 127 20288
= 20289 1
* 112 18012
* 146 148
= 1 20292
spec 19913 70 19914
refl 408
law 20295
subst 20293 408 20291 20294 20296
= 20289 5880
= 20288 1
* 17 148
= 1 20300
= 20300 1
= 20300 70
refl 18012
law 20304
subst 20303 70 2563 19129 20305
subst 20302 19510 19373 19531 20306
subst 20301 18012 19373 20307 20305
* 17 64
= 19883 1
* 1 69
= 19892 59
refl 20311
law 20313
subst 20312 69 17719 19278 20314
* 2563 5
spec 19121 5 19122
* 70 5
= 19904 2563
refl 20318
law 20320
subst 20319 70 2563 19129 20321
= 1 19904
spec 12809 5 19134
subst 20323 20318 20309 20324 20321
subst 20310 20318 20316 20322 20325
subst 20310 20316 20311 20317 20326
subst 20310 20311 19373 20315 20327
= 20288 311
refl 83
law 20330
subst 20329 59 64 19102 20331
subst 20299 20309 19373 20328 20332
subst 20299 19373 18012 20308 20333
refl 20287
law 20335
subst 20298 83 18012 20334 20336
subst 20290 20291 408 20297 20337
spec 18408 59 18409
subst 20286 20287 408 20338 20339
gen 20340
gen 20341
gen 20342
gen 20343
mp 413 20284 20344
intro 20345
spec 395 1 2510
mp 302 20347 2510
* 17 19008
s 20349
= 8629 20350
imp 20351 89
all 20352
imp 20353 89
s 59
* 6 20355
= 20356 399
spec 20352 20355 2510
s 64
* 193 20359
* 1 1
* 1 20361
s 20362
= 20360 20363
subst 1780 5 193 2510 5812
* 6 5
s 20366
* 6071 20367
= 20368 1
+ 20361 20362
+ 20361 20370
+ 20361 20371
+ 1 20372
+ 1 20373
+ 1 20374
+ 51 20375
+ 51 20376
* 193 193
* 193 20378
s 20379
* 6 6
* 6 20381
s 20382
= 1 20383
= 20383 1
+ 20376 51
+ 397 398
+ 397 20387
+ 397 20388
+ 5 20389
+ 5 20390
+ 5 20391
+ 51 20392
+ 20393 51
= 20394 1
+ 20375 51
+ 51 20396
+ 20392 51
+ 51 20398
= 20399 289
= 20398 1
+ 51 20374
+ 1 20402
spec 18531 20374 18533
+ 20374 51
+ 1 20405
+ 20391 51
+ 5 20407
= 20408 8
= 20407 1
+ 51 20373
+ 1 20411
spec 18531 20373 18533
+ 20373 51
+ 1 20414
+ 20390 51
+ 5 20416
= 20417 8
= 20416 1
+ 51 20372
+ 1 20420
spec 18531 20372 18533
+ 20372 51
+ 1 20423
+ 20389 51
+ 5 20425
= 20426 8
= 20425 1
+ 51 20371
+ 20361 20429
+ 397 289
+ 397 1
+ 51 20432
= 20431 20433
+ 19008 8
+ 19008 1
+ 5 20436
= 20435 20437
all 20438
spec 34 20361 2510
spec 20439 51 20440
spec 20434 20371 20441
+ 20371 51
+ 20361 20443
+ 20388 51
+ 397 20445
= 20446 20432
= 20445 1
+ 51 20370
+ 20361 20449
spec 20434 20370 20441
+ 20370 51
+ 20361 20452
+ 20387 51
+ 397 20454
= 20455 20432
= 20454 1
+ 51 20362
+ 20361 20458
spec 20434 20362 20441
+ 20362 51
+ 20361 20461
+ 398 51
+ 397 20463
= 20464 20432
+ 398 1
+ 1 398
= 20466 20467
spec 15 20362 2510
spec 20468 51 20469
refl 20462
law 20471
subst 20465 20461 20458 20470 20472
+ 20387 1
+ 397 20466
= 20474 20475
+ 19008 5
+ 20477 1
= 20478 20435
all 20479
spec 23 20361 2510
spec 20480 20362 20481
spec 20476 51 20482
subst 20457 20462 20459 20473 20483
subst 20457 20459 20449 20460 20484
refl 20453
law 20486
subst 20456 20452 20449 20485 20487
+ 20388 1
+ 397 20474
= 20489 20490
spec 20480 20370 20481
spec 20491 51 20492
subst 20448 20453 20450 20488 20493
subst 20448 20450 20429 20451 20494
refl 20444
law 20496
subst 20447 20443 20429 20495 20497
+ 20389 1
+ 397 20489
= 20499 20500
spec 20480 20371 20481
spec 20501 51 20502
subst 20428 20444 20430 20498 20503
subst 20428 20430 20420 20442 20504
refl 20424
law 20506
subst 20427 20423 20420 20505 20507
+ 20390 1
+ 5 20499
= 20509 20510
spec 22 20372 12785
spec 20511 51 20512
subst 20419 20424 20421 20508 20513
subst 20419 20421 20411 20422 20514
refl 20415
law 20516
subst 20418 20414 20411 20515 20517
+ 20391 1
+ 5 20509
= 20519 20520
spec 22 20373 12785
spec 20521 51 20522
subst 20410 20415 20412 20518 20523
subst 20410 20412 20402 20413 20524
refl 20406
law 20526
subst 20409 20405 20402 20525 20527
+ 20392 1
+ 5 20519
= 20529 20530
spec 22 20374 12785
spec 20531 51 20532
subst 20401 20406 20403 20528 20533
subst 20401 20403 20376 20404 20534
refl 20397
law 20536
subst 20400 20396 20376 20535 20537
+ 20393 1
+ 51 20529
= 20539 20540
spec 19057 20375 19058
spec 20541 51 20542
subst 20395 20397 20377 20538 20543
s 20376
= 1 20394
+ 20376 0
s 20547
+ 20393 0
s 20549
= 20550 193
add0 20376
law 20552
refl 20548
law 20554
subst 20551 20547 20376 20553 20555
addS 20376 0
law 20557
subst 20395 20548 20545 20556 20558
refl 20386
law 20560
subst 20546 20386 20545 20559 20561
= 20383 193
= 20382 1
+ 1 20361
+ 1 20565
+ 51 20566
* 289 20567
+ 5 397
+ 5 20569
+ 51 20570
* 13574 20571
= 20572 1
+ 1 20371
+ 20567 20574
+ 5 20388
+ 20571 20576
= 20577 1
+ 20566 20574
+ 51 20579
+ 20570 20576
+ 51 20581
= 20582 289
= 20581 1
+ 20565 20574
+ 1 20585
+ 20569 20576
+ 5 20587
= 20588 8
= 20587 1
+ 20361 20574
+ 1 20591
+ 397 20576
+ 5 20593
= 20594 8
+ 397 8
+ 5 20432
= 20596 20597
spec 20439 1 20440
spec 20598 20371 20599
refl 20592
law 20601
subst 20595 20591 20373 20600 20602
+ 20569 1
= 20604 20597
spec 22 20361 12785
spec 20605 20574 20606
subst 20590 20592 20374 20603 20607
refl 20586
law 20609
subst 20589 20585 20374 20608 20610
+ 20570 1
+ 5 20604
= 20612 20613
spec 22 20565 12785
spec 20614 20574 20615
subst 20584 20586 20375 20611 20616
refl 20580
law 20618
subst 20583 20579 20375 20617 20619
+ 20571 1
+ 51 20612
= 20621 20622
spec 19057 20566 19058
spec 20623 20574 20624
subst 20578 20580 20376 20620 20625
* 51 20567
* 1 20567
+ 20627 20628
* 51 20571
* 5 20571
+ 20630 20631
= 20632 1
+ 20567 20628
+ 20571 20631
= 20635 20621
= 20631 1
* 1 20566
+ 52 20638
* 5 20570
+ 17089 20640
= 20641 1
+ 1 20638
+ 5 20640
= 20644 8
= 20640 1
* 1 20565
+ 20361 20647
* 5 20569
+ 397 20649
= 20650 20432
* 5 8
+ 397 59
= 20652 20653
spec 73 1 17142
spec 20654 20361 20655
refl 20648
law 20657
subst 20651 20647 20370 20656 20658
spec 20654 20565 20655
subst 20646 20648 20371 20659 20660
refl 20643
law 20662
subst 20645 20638 20371 20661 20663
+ 1 20640
= 20641 20665
refl 20639
law 20667
subst 20666 52 1 17150 20668
subst 20642 20643 20574 20664 20669
spec 17157 20566 17158
subst 20637 20639 20574 20670 20671
refl 20634
law 20673
subst 20636 20628 20574 20672 20674
+ 1 20631
= 20632 20676
= 20630 1
* 51 20566
+ 19177 20679
* 51 20570
+ 19177 20681
= 20682 1
+ 51 20679
+ 51 20681
= 20685 289
= 20681 1
* 51 20565
+ 55 20688
* 51 20569
+ 218 20690
= 20691 1
+ 1 20688
+ 5 20690
= 20694 8
= 20690 1
* 51 20361
+ 55 20697
* 51 397
+ 218 20699
= 20700 1
+ 1 20697
+ 5 20699
= 20703 8
spec 56 20361 2510
refl 20702
law 20706
subst 20704 20697 20361 20705 20707
+ 1 20699
= 20700 20709
refl 20698
law 20711
subst 20710 55 1 6138 20712
subst 20701 20702 20565 20708 20713
spec 18499 1 18500
spec 18498 20361 20715
subst 20696 20698 20565 20714 20716
refl 20693
law 20718
subst 20695 20688 20565 20717 20719
+ 1 20690
= 20691 20721
refl 20689
law 20723
subst 20722 55 1 6138 20724
subst 20692 20693 20566 20720 20725
spec 18498 20565 20715
subst 20687 20689 20566 20726 20727
refl 20684
law 20729
subst 20686 20679 20566 20728 20730
+ 1 20681
= 20682 20732
refl 20680
law 20734
subst 20733 19177 51 19192 20735
subst 20683 20684 20567 20731 20736
spec 19199 20566 19200
subst 20678 20680 20567 20737 20738
refl 20629
law 20740
subst 20677 20627 20567 20739 20741
subst 20633 20634 20575 20675 20742
spec 13578 1 13579
spec 13577 20567 20744
subst 20573 20629 20575 20743 20745
subst 20573 20575 20376 20626 20746
* 289 20378
* 13574 20381
= 20749 13575
= 20381 1
* 289 289
* 13574 13574
= 20753 1
+ 289 20565
spec 19056 20565 19636
* 1 289
+ 19197 20757
* 51 13574
* 5 13574
+ 20759 20760
= 20761 1
+ 289 20757
+ 13574 20760
= 20764 19055
= 20760 1
+ 52 20361
+ 17089 397
+ 1 397
= 20768 20769
refl 20767
law 20771
subst 20770 52 1 17150 20772
spec 17157 1 17158
subst 20766 20767 20565 20773 20774
refl 20763
law 20776
subst 20765 20757 20565 20775 20777
+ 1 20760
= 20761 20779
= 20759 1
+ 19177 218
= 20782 1
+ 1 218
= 20782 20784
refl 19198
law 20786
subst 20785 19177 51 19192 20787
subst 20783 6111 289 6141 20788
spec 19199 1 19200
subst 20781 19198 289 20789 20790
refl 20758
law 20792
subst 20780 19197 289 20791 20793
subst 20762 20763 20755 20778 20794
spec 13577 289 20744
subst 20754 20758 20755 20795 20796
subst 20754 20755 20567 20756 20797
* 289 193
* 13574 6
= 20800 13575
refl 20799
law 20802
subst 20801 193 289 6133 20803
* 1 6
= 20381 20805
refl 20378
law 20807
subst 20806 193 289 6133 20808
subst 20751 20799 20752 20804 20809
subst 20751 20752 20567 20798 20810
refl 20748
law 20812
subst 20750 20378 20567 20811 20813
* 1 20381
= 20382 20815
refl 20379
law 20817
subst 20816 193 289 6133 20818
subst 20564 20748 20568 20814 20819
subst 20564 20568 20376 20747 20820
refl 20380
law 20822
subst 20563 20379 20376 20821 20823
subst 20385 20545 20386 20562 20824
subst 20385 20386 20377 20544 20825
subst 20384 20380 20377 20826 20823
+ 51 289
+ 51 20565
* 20828 20829
+ 51 13574
+ 51 20569
* 20831 20832
= 20833 1
+ 1 20574
+ 51 20835
+ 20829 20836
+ 5 20576
+ 51 20838
+ 20832 20839
= 20840 1
+ 20565 20836
+ 51 20842
+ 20569 20839
+ 51 20844
= 20845 289
= 20844 1
+ 20361 20836
+ 1 20848
+ 397 20839
+ 5 20850
= 20851 8
= 20850 1
+ 20361 20835
+ 51 20854
+ 397 20838
+ 51 20856
= 20857 289
= 20856 1
spec 20598 20574 20599
subst 20859 20592 20374 20603 20860
refl 20855
law 20862
subst 20858 20854 20374 20861 20863
spec 20434 20835 20441
subst 20853 20855 20402 20864 20865
refl 20849
law 20867
subst 20852 20848 20402 20866 20868
spec 20605 20836 20606
subst 20847 20849 20403 20869 20870
subst 20847 20403 20376 20404 20871
refl 20843
law 20873
subst 20846 20842 20376 20872 20874
+ 20832 1
+ 51 20604
= 20876 20877
spec 19057 20565 19058
spec 20878 20836 20879
subst 20841 20843 20377 20875 20880
* 51 20829
* 289 20829
+ 20882 20883
* 51 20832
* 13574 20832
+ 20885 20886
= 20887 1
+ 20829 20883
+ 20832 20886
= 20890 20876
= 20886 1
+ 1 20370
+ 20829 20893
+ 5 20387
+ 20832 20895
= 20896 1
+ 20565 20893
+ 51 20898
+ 20569 20895
+ 51 20900
= 20901 289
= 20900 1
+ 20361 20893
+ 1 20904
+ 397 20895
+ 5 20906
= 20907 8
spec 20598 20370 20599
refl 20905
law 20910
subst 20908 20904 20574 20909 20911
spec 20605 20893 20606
subst 20903 20905 20835 20912 20913
refl 20899
law 20915
subst 20902 20898 20835 20914 20916
spec 20878 20893 20879
subst 20897 20899 20836 20917 20918
* 1 20829
+ 20882 20920
* 5 20832
+ 20885 20922
= 20923 1
+ 20829 20920
+ 20832 20922
= 20926 20876
= 20922 1
+ 52 20647
+ 17089 20649
= 20930 1
+ 1 20647
+ 5 20649
= 20933 8
refl 20932
law 20935
subst 20934 20647 20370 20656 20936
+ 1 20649
= 20930 20938
refl 20929
law 20940
subst 20939 52 1 17150 20941
subst 20931 20932 20893 20937 20942
spec 17157 20565 17158
subst 20928 20929 20893 20943 20944
refl 20925
law 20946
subst 20927 20920 20893 20945 20947
+ 1 20922
= 20923 20949
= 20885 1
+ 19177 20688
+ 19177 20690
= 20953 1
+ 51 20688
+ 51 20690
= 20956 289
refl 20955
law 20958
subst 20957 20688 20565 20717 20959
= 20953 20721
refl 20952
law 20962
subst 20961 19177 51 19192 20963
subst 20954 20955 20829 20960 20964
spec 19199 20565 19200
subst 20951 20952 20829 20965 20966
refl 20921
law 20968
subst 20950 20882 20829 20967 20969
subst 20924 20925 20894 20948 20970
spec 13577 20829 20744
subst 20892 20921 20894 20971 20972
subst 20892 20894 20836 20919 20973
refl 20889
law 20975
subst 20891 20883 20836 20974 20976
+ 1 20886
= 20887 20978
refl 20884
law 20980
subst 20979 20882 20829 20967 20981
subst 20888 20889 20837 20977 20982
* 20831 1
+ 55 13575
= 20984 20985
spec 13578 289 13579
spec 20986 20829 20987
subst 20834 20884 20837 20983 20988
subst 20834 20837 20377 20881 20989
* 193 1
s 20991
* 20828 20992
* 20831 20367
= 20994 20984
= 20367 1
+ 20565 51
+ 20569 51
= 20998 1
+ 51 20361
+ 1 21000
spec 18531 20361 18533
+ 20361 51
+ 1 21003
+ 397 51
+ 5 21005
= 21006 8
= 20432 20769
spec 15 20361 2510
spec 21008 51 21009
refl 21004
law 21011
subst 21007 21003 21000 21010 21012
spec 20605 51 20606
subst 20999 21004 21001 21013 21014
subst 20999 21001 20829 21002 21015
s 20565
= 1 20998
+ 20565 0
s 21019
+ 20569 0
s 21021
= 21022 193
add0 20565
law 21024
refl 21020
law 21026
subst 21023 21019 20565 21025 21027
addS 20565 0
law 21029
subst 20999 21020 21017 21028 21030
refl 20997
law 21032
subst 21018 20997 21017 21031 21033
= 20367 193
= 20366 1
* 289 1
* 13574 5
= 21038 1
+ 55 20361
+ 218 397
= 21041 20769
refl 21040
law 21043
subst 21042 55 1 6138 21044
spec 13577 1 20744
subst 21039 21040 20565 21045 21046
= 20366 64
refl 20991
law 21049
subst 21048 193 289 6133 21050
subst 21036 21037 20565 21047 21051
refl 20992
law 21053
subst 21035 20991 20565 21052 21054
subst 20996 21017 20997 21034 21055
subst 20996 20997 20829 21016 21056
refl 20993
law 21058
subst 20995 20992 20829 21057 21059
* 1 20367
= 20368 21061
s 193
= 6071 1
+ 289 51
+ 13574 51
= 21066 1
+ 51 6115
+ 51 6118
= 21069 289
refl 21068
law 21071
subst 21070 6115 289 6117 21072
spec 19056 51 19636
subst 21067 21068 20828 21073 21074
s 289
= 1 21066
+ 289 0
s 21078
+ 13574 0
s 21080
= 21081 193
add0 289
law 21083
refl 21079
law 21085
subst 21082 21078 289 21084 21086
addS 289 0
law 21088
subst 21067 21079 21076 21087 21089
refl 21065
law 21091
subst 21077 21065 21076 21090 21092
= 6071 193
refl 21063
law 21095
subst 21094 193 289 6133 21096
subst 21064 21076 21065 21093 21097
subst 21064 21065 20828 21075 21098
* 21063 20992
refl 21100
law 21101
subst 21062 21063 20828 21099 21102
subst 20369 20993 20830 21060 21103
subst 20369 20830 20377 20990 21104
subst 20369 20377 20380 20827 21105
subst 20364 193 5 20365 21106
mp 20357 20358 21107
intro 21108
mp 20354 2510 21109
intro 21110
gen 21111
mp 196 20348 21112
intro 21113
dne 21114
intro 21115
gen 21116
mp 405 20346 21117
intro 21118
spec 198 1 2510
mp 302 8910 2510
mp 5377 21121 5746
intro 21122
mp 192 21120 21123
intro 21124
gen 21125
mp 396 21119 21126
intro 21127
imp 383 89
all 21129
= 15757 17
imp 21131 89
all 21132
imp 21133 89
imp 21134 89
imp 673 21135
imp 21136 89
imp 21137 89
all 21138
imp 21139 89
* 193 5
spec 373 21141 2510
spec 21140 17 21142
imp 681 89
all 21144
imp 21145 89
spec 21144 1 2510
imp 15764 681
* 438 1
+ 21149 5
= 21150 569
imp 21151 89
all 21152
imp 21153 89
imp 21154 89
imp 1962 21155
imp 21156 89
imp 21157 1971
all 21158
= 376 576
imp 21160 89
all 21161
imp 21162 89
imp 21163 89
imp 242 21164
imp 21165 89
= 576 244
imp 21167 89
all 21168
imp 21169 89
imp 21170 89
imp 242 21171
imp 21172 89
imp 21166 21173
all 21174
all 21175
spec 387 112 2510
spec 21176 17 21177
spec 21159 5 21178
spec 21148 1 21179
mp 383 21180 2510
mp 251 21147 21181
intro 21182
mp 21146 2510 21183
intro 21184
gen 21185
mp 21130 21143 21186
intro 21187
dne 21188
gen 21189
gen 21190
gen 21191
mp 394 21128 21192
intro 21193
mp 382 2510 15887
intro 21195
dne 21196
mp 242 2510 21197
mp 380 2510 2510
intro 21199
intro 21200
mp 382 2510 21201
intro 21202
dne 21203
spec 521 1 2510
= 1 15900
subst 21206 376 127 2510 15908
subst 8327 376 244 15909 21207
mp 245 21205 21208
intro 21209
mp 523 2510 21210
intro 21211
gen 21212
mp 379 21204 21213
intro 21214
dne 21215
mp 248 21198 21216
intro 21217
intro 21218
gen 21219
gen 21220
gen 21221
gen 21222
mp 388 21194 21223
intro 21224
= 362 168
imp 21226 89
all 21227
imp 21228 89
imp 21229 89
imp 360 21230
imp 21231 89
imp 21232 89
all 21233
imp 21234 89
imp 372 21235
all 21236
= 7 168
imp 21238 89
all 21239
imp 21240 89
+ 8629 5
= 21242 0
imp 21243 89
all 21244
imp 21245 89
imp 21246 89
imp 21241 21247
imp 21248 89
imp 21249 89
all 21250
imp 21251 89
ind 372
+ 58 0
= 21254 0
imp 21255 89
all 21256
imp 21257 89
imp 21258 89
imp 293 21259
imp 21260 89
spec 21250 0 2510
mp 293 2510 19582
* 193 0
+ 21264 0
= 21265 0
spec 21256 0 2510
* 6 0
+ 21268 0
= 21269 1
mul0 193
law 21271
add0 21264
law 21273
subst 21270 21264 0 21272 21274
mp 21266 21267 21275
intro 21276
mp 21258 21263 21277
intro 21278
mp 21261 21262 21279
intro 21280
mp 21252 21253 21281
+ 628 5
= 21283 356
imp 21284 89
all 21285
imp 21286 89
imp 21287 89
imp 18691 21288
imp 21289 89
imp 21290 89
all 21291
imp 21292 89
mp 366 2510 2510
intro 21294
intro 21295
mp 368 2510 21296
intro 21297
dne 21298
+ 15938 5
= 21300 618
imp 21301 89
all 21302
imp 21303 89
imp 21304 89
imp 18773 21305
imp 21306 89
imp 21307 89
all 21308
imp 21309 89
= 6 356
imp 21311 89
= 14135 618
imp 21313 89
all 21314
imp 21315 89
+ 628 168
= 21317 356
imp 21318 89
all 21319
imp 21320 89
imp 21321 89
imp 21316 21322
imp 21323 89
spec 21308 6 2510
imp 19615 89
= 14140 5
imp 21327 89
all 21328
imp 21329 89
imp 21326 21330
imp 3158 21331
spec 210 6 2510
spec 21332 356 21333
mp 15227 21334 2510
mp 21312 21335 2510
mp 21316 2510 21336
+ 361 6
= 21338 168
spec 21319 1 2510
+ 625 168
= 21341 1
s 362
s 15930
= 21344 193
refl 21343
law 21346
subst 21345 362 17 2510 21347
addS 361 5
law 21349
subst 21342 21343 168 21348 21350
mp 21339 21340 21351
intro 21352
mp 21321 21337 21353
intro 21354
mp 21324 21325 21355
intro 21356
mp 21310 2510 21357
intro 21358
+ 628 0
= 21360 356
imp 21361 89
all 21362
imp 21363 89
imp 21364 89
imp 8568 21365
imp 21366 89
spec 21308 0 2510
spec 293 112 2510
mp 8568 2510 21369
* 356 193
+ 21371 0
= 21372 168
spec 21362 193 2510
+ 16350 0
= 21375 1
+ 361 356
= 16197 1
+ 64 1
+ 64 168
= 21379 21380
= 1 618
= 1 168
refl 6
law 21384
subst 21383 6 356 2510 21385
refl 356
law 21387
subst 21382 356 6 21386 21388
+ 58 6
refl 21390
law 21391
subst 21381 6 356 21389 21392
subst 21378 21338 168 21351 21393
mulS 356 1
law 21395
add0 21371
law 21397
subst 21376 21371 21377 21396 21398
subst 21376 21377 168 21394 21399
mp 21373 21374 21400
intro 21401
mp 21364 21370 21402
intro 21403
mp 21367 21368 21404
intro 21405
mp 21310 2510 21406
intro 21407
mp 21312 21359 21408
intro 21409
dne 21410
mp 21310 2510 21411
intro 21412
gen 21413
mp 365 21299 21414
intro 21415
dne 21416
intro 21417
mp 368 2510 16088
intro 21419
dne 21420
mp 360 21418 21421
mp 21293 2510 21422
intro 21423
gen 21424
mp 371 2510 21425
intro 21426
dne 21427
intro 21428
gen 21429
mp 21237 21282 21430
gen 21431
mp 374 21225 21432
intro 21433
= 8 356
imp 21435 89
all 21436
imp 21437 89
imp 21438 341
imp 302 21439
all 21440
imp 21441 345
imp 21442 89
imp 21443 89
imp 302 21444
imp 21445 89
imp 21446 89
all 21447
imp 21448 89
imp 353 21449
all 21450
= 8 0
imp 21452 89
all 21453
imp 21454 89
imp 21455 341
imp 302 21456
all 21457
imp 21458 200
imp 21459 89
imp 21460 89
imp 302 21461
imp 21462 89
imp 21463 89
all 21464
imp 21465 89
ind 353
= 59 168
imp 21468 89
all 21469
imp 21470 89
imp 21455 21471
imp 302 21472
all 21473
imp 102 89
imp 21474 21475
imp 21476 89
imp 21477 89
imp 293 21478
imp 21479 89
spec 21464 193 2510
= 289 0
imp 21482 89
all 21483
imp 21484 89
spec 181 0 2510
spec 3119 1 3120
spec 3118 0 21487
mp 302 21488 2510
mp 21455 21489 2510
mp 21485 21486 21490
intro 21491
dne 21492
intro 21493
intro 21494
gen 21495
mp 21474 2510 21496
mp 102 21497 6170
intro 21498
mp 21477 21263 21499
intro 21500
mp 21480 21481 21501
intro 21502
mp 21466 21467 21503
= 8 618
imp 21505 89
all 21506
imp 21507 89
imp 21508 341
imp 302 21509
all 21510
imp 692 89
imp 21511 21512
imp 21513 89
imp 21514 89
imp 302 21515
imp 21516 89
imp 21517 89
all 21518
imp 21519 89
* 5 168
= 289 21521
imp 21522 89
all 21523
imp 21524 89
* 17 356
= 59 21526
imp 21527 89
all 21528
imp 21529 89
imp 21438 21530
imp 302 21531
all 21532
= 113 21521
imp 21534 89
all 21535
imp 21536 89
imp 21537 89
imp 21533 21538
imp 21539 89
imp 21540 89
imp 21525 21541
imp 21542 89
spec 21518 20805 2510
spec 308 6 9027
mp 302 21545 2510
spec 293 5 2510
mp 8246 21546 21547
mp 21525 2510 21548
imp 21383 89
= 70 112
imp 21551 89
all 21552
imp 21553 89
= 70 148
imp 21555 89
all 21556
imp 21557 89
imp 21554 21558
spec 322 1 2510
spec 321 5 21560
spec 21559 168 21561
imp 421 473
imp 302 21563
spec 21564 1 2510
mp 302 21565 2510
spec 324 17 18890
spec 209 168 16443
mp 21438 21568 2510
mp 21550 21569 2510
mp 360 21567 21570
mp 337 21566 21571
mp 341 21562 21572
mp 21530 2510 21573
intro 21574
= 64 21521
spec 21528 5 2510
= 2563 21526
subst 1994 1 168 2510 5745
* 1 356
= 361 21580
spec 66 168 2510
spec 21581 5 21582
subst 21578 168 1 21579 21583
mp 21576 21577 21584
intro 21585
mp 21530 2510 21586
intro 21587
mp 21550 21575 21588
intro 21589
dne 21590
intro 21591
intro 21592
gen 21593
mp 21533 2510 21594
= 8 21521
imp 21596 89
all 21597
imp 21598 89
spec 3245 20805 3258
mp 121 21600 2510
spec 332 1 2510
spec 331 6 21602
mp 8246 21603 21547
mp 21599 21601 21604
mp 21537 21595 21605
intro 21606
mp 21540 21549 21607
intro 21608
mp 21543 21544 21609
intro 21610
intro 21611
mp 121 2510 2510
intro 21613
intro 21614
mp 346 2510 21615
intro 21616
dne 21617
mp 121 21612 21618
intro 21619
mp 344 2510 2510
intro 21621
intro 21622
mp 346 2510 21623
intro 21624
dne 21625
mp 344 21620 21626
intro 21627
mp 347 2510 2510
intro 21629
intro 21630
mp 349 2510 21631
intro 21632
dne 21633
mp 347 21628 21634
intro 21635
mp 349 2510 15193
intro 21637
dne 21638
mp 302 21636 21639
intro 21640
mp 350 21641 2510
mp 21520 2510 21642
intro 21643
gen 21644
mp 352 2510 21645
intro 21646
dne 21647
intro 21648
gen 21649
mp 21451 21504 21650
gen 21651
mp 355 21434 21652
intro 21653
+ 17092 1
= 21655 69
imp 21656 89
all 21657
imp 21658 89
= 25 17092
imp 21660 89
all 21661
imp 21662 89
= 113 17900
imp 21664 89
all 21665
imp 21666 89
+ 17900 1
= 21668 5
imp 21669 89
all 21670
imp 21671 89
imp 21672 121
imp 21667 21673
spec 16596 17089 16597
spec 21674 59 21675
= 5 17089
spec 16450 17089 16451
= 1 17092
refl 17089
law 21680
subst 21679 17089 5 9605 21681
mp 21677 21678 21682
mp 21663 21676 21683
= 21668 148
imp 21685 89
all 21686
imp 21687 89
imp 302 21688
imp 5306 21689
= 147 1648
imp 21691 89
all 21692
imp 21693 89
imp 108 21694
imp 6219 21695
all 21696
= 7602 148
imp 21698 89
all 21699
imp 21700 89
imp 108 21701
imp 3287 21702
all 21703
all 21704
spec 157 5 2510
spec 21705 5 21706
spec 21697 51 21707
spec 21690 1 21708
mp 6065 21709 6067
mp 302 21710 2510
mp 21659 21684 21711
intro 21712
gen 21713
gen 21714
mp 333 21654 21715
intro 21716
+ 9885 1
= 21718 6118
imp 21719 89
all 21720
imp 21721 89
= 9940 18
imp 21723 89
all 21724
imp 21725 89
imp 21726 3243
all 21727
spec 166 5 2510
spec 21728 1 21729
spec 164 51 21730
= 169 6118
imp 21732 89
all 21733
imp 21734 89
= 21718 168
imp 21736 89
all 21737
imp 21738 89
+ 9890 1
= 21740 356
imp 21741 89
all 21742
imp 21743 89
= 21740 5
imp 21745 89
all 21746
imp 21747 89
imp 3158 21748
imp 21744 21749
+ 9927 1
= 21751 17
imp 21752 89
all 21753
imp 21754 89
= 21751 5
imp 21756 89
all 21757
imp 21758 89
imp 108 21759
imp 21755 21760
all 21761
spec 125 6118 2510
spec 21762 6 21763
spec 21750 6115 21764
= 6118 6
imp 19618 21748
spec 110 6118 2510
spec 21767 6 21768
subst 21383 6 13574 19629 21385
subst 19618 13574 6 21770 19616
mp 21766 21769 21771
mp 21739 21765 21772
= 7 6118
imp 21774 89
all 21775
imp 21776 89
imp 186 3158
imp 8613 21778
spec 10733 193 10734
spec 21779 6115 21780
mp 173 21781 2510
= 193 6115
imp 6114 186
spec 110 193 2510
spec 21784 6115 21785
subst 6119 6115 289 6117 6131
subst 6114 289 6115 21787 6133
mp 21783 21786 21788
mp 21777 21782 21789
mp 21735 21773 21790
mp 21722 21731 21791
intro 21792
gen 21793
gen 21794
mp 326 21717 21795
intro 21796
= 5880 406
imp 21798 89
all 21799
imp 21800 89
* 112 64
= 21802 69
spec 21799 64 2510
* 127 17719
= 21805 1
* 311 5
* 1648 17
= 21808 2563
refl 21807
law 21810
subst 21809 311 17 2510 21811
= 1 21808
spec 9806 5 9812
subst 21813 21807 21802 21814 21811
subst 21806 21807 69 21812 21815
mp 21803 21804 21816
intro 21817
mp 21801 2510 21818
intro 21819
gen 21820
mp 314 2510 21821
intro 21822
dne 21823
intro 21824
gen 21825
gen 21826
gen 21827
mp 323 21797 21828
intro 21829
+ 19177 1
= 21831 69
imp 21832 89
all 21833
imp 21834 89
= 289 19177
imp 21836 89
all 21837
imp 21838 89
= 21831 5
imp 21840 89
all 21841
imp 21842 89
imp 21843 302
imp 21839 21844
spec 3119 19177 3120
spec 21845 59 21846
= 51 19177
imp 11354 302
spec 110 51 2510
spec 21849 19177 21850
= 1 19177
refl 19177
law 21853
subst 21852 19177 51 19192 21854
mp 21848 21851 21855
mp 21839 21847 21856
= 21831 148
imp 21858 89
all 21859
imp 21860 89
imp 302 21861
imp 550 21862
= 16644 1648
imp 21864 89
all 21865
imp 21866 89
imp 108 21867
imp 417 21868
all 21869
spec 16659 5 16660
spec 21870 51 21871
spec 21863 1 21872
mp 298 21873 2510
mp 302 21874 2510
mp 21835 21857 21875
intro 21876
intro 21877
gen 21878
gen 21879
mp 310 21830 21880
intro 21881
gen 8255
mp 294 21882 21883
intro 21884
= 51 225
imp 21886 89
all 21887
imp 21888 89
imp 21889 89
imp 223 21890
imp 21891 89
= 51 244
imp 21893 89
all 21894
imp 21895 89
imp 21896 89
imp 242 21897
imp 21898 89
s 9789
+ 21900 1
= 21901 258
imp 21902 89
all 21903
imp 21904 89
+ 263 9789
= 51 21906
imp 21907 89
all 21908
imp 21909 89
imp 21910 89
imp 21905 21911
imp 21912 89
imp 21899 21913
imp 236 21914
all 21915
all 21916
imp 21892 89
imp 21917 21918
imp 21919 89
imp 21920 89
imp 21892 21921
imp 21922 89
imp 21923 89
all 21924
imp 21925 89
spec 285 51 2510
s 19177
= 217 21928
imp 21929 89
all 21930
imp 21931 89
* 1 21928
+ 21933 51
= 51 21934
imp 21935 89
all 21936
imp 21937 89
imp 21938 89
imp 21932 21939
imp 21940 89
* 168 51
s 21942
= 7 21943
imp 21944 89
all 21945
imp 21946 89
* 1 21943
+ 21948 5
= 51 21949
imp 21950 89
all 21951
imp 21952 89
imp 21953 89
imp 21947 21954
imp 21955 89
s 17695
+ 21957 1
* 256 51
s 21959
= 21958 21960
imp 21961 89
all 21962
imp 21963 89
* 1 21960
+ 21965 17695
= 51 21966
imp 21967 89
all 21968
imp 21969 89
imp 21970 89
imp 21964 21971
imp 21972 89
imp 21956 21973
imp 236 21974
all 21975
all 21976
imp 21941 89
imp 21977 21978
imp 21979 89
imp 21980 89
imp 21941 21981
imp 21982 89
spec 21924 51 2510
+ 216 0
= 21985 21928
spec 21930 0 2510
= 21985 1
+ 51 51
= 1 21928
= 21928 1
= 1 21989
= 21989 1
+ 51 0
s 21994
= 21995 193
add0 51
law 21997
refl 21995
law 21999
subst 21996 21994 51 21998 22000
addS 51 0
law 22002
subst 21993 21995 216 22001 22003
refl 21989
law 22005
subst 21992 21989 216 22004 22006
= 21928 193
refl 21928
law 22009
subst 22008 19177 51 19192 22010
subst 21991 216 21989 22007 22011
subst 21990 21928 21989 22012 22010
+ 21989 0
add0 21989
law 22015
= 21985 5966
refl 21985
law 22018
subst 22017 216 21989 22007 22019
subst 21988 22014 21989 22016 22020
subst 21988 21989 21928 22013 22021
mp 21986 21987 22022
intro 22023
mp 21932 2510 22024
* 0 21928
+ 22026 51
= 51 22027
spec 21936 0 2510
= 1 22027
= 22027 1
+ 0 51
spec 3 51 2510
= 22027 6115
= 22026 1
* 0 21989
spec 49 21989 2510
= 22026 48
refl 22026
law 22039
subst 22038 21928 21989 22012 22040
subst 22035 22036 0 22037 22041
refl 22027
law 22043
subst 22034 22026 0 22042 22044
subst 22031 22032 51 22033 22045
subst 22030 22027 51 22046 22044
mp 22028 22029 22047
intro 22048
mp 21938 22025 22049
intro 22050
mp 21941 2510 22051
mp 21977 2510 15278
mp 21941 22053 22051
intro 22054
mp 21980 22052 22055
intro 22056
mp 21983 21984 22057
intro 22058
mp 21926 21927 22059
intro 22060
gen 22061
mp 288 21885 22062
intro 22063
spec 10733 1 10734
spec 18668 5 22065
spec 14358 1 14359
mp 108 22067 2510
mp 187 22068 2510
mp 186 22066 22069
mp 204 22070 2510
mp 15260 15261 22071
intro 22072
dne 22073
intro 22074
intro 22075
gen 22076
gen 22077
mp 215 22064 22078
intro 22079
mp 192 21120 2510
spec 890 1 2510
+ 618 5
= 22083 1
= 1 133
refl 135
law 22086
subst 22085 135 17 2510 22087
subst 1729 17 135 22088 3620
= 22083 128
+ 51 9886
+ 112 193
+ 127 6
= 1 22093
= 22093 1
+ 127 13574
= 22096 1
+ 51 9939
= 22098 289
spec 17476 1 17477
refl 9918
law 22101
subst 22099 113 9886 22100 22102
+ 127 289
+ 51 128
= 22104 22105
spec 17488 51 17489
spec 22106 1 22107
subst 22097 9918 22091 22103 22108
= 22093 128
refl 22092
law 22111
subst 22110 193 289 6133 22112
subst 22095 9917 22091 22109 22113
subst 22094 22092 22091 22114 22112
+ 9862 1
+ 9915 5
= 22117 1
+ 9915 1
= 22119 22105
spec 19057 112 19058
spec 22120 1 22121
subst 22118 9918 22091 22103 22122
= 22083 13
refl 722
law 22125
subst 22124 356 9862 18074 22126
subst 22084 22116 22091 22123 22127
subst 22084 22091 22092 22115 22128
subst 22090 193 5 20365 22129
subst 22084 135 17 22089 22130
mp 13055 22082 22131
intro 22132
mp 892 2510 22133
intro 22134
gen 22135
mp 196 22081 22136
intro 22137
dne 22138
mp 13058 2510 22139
intro 22140
= 112 113
subst 22142 0 1 5746 9644
subst 3665 25 5 2510 22143
mp 37 2510 22144
intro 22145
dne 22146
mp 13058 2510 22147
intro 22148
mp 192 22141 22149
intro 22150
dne 22151
mp 13058 2510 22152
intro 22153
gen 22154
mp 107 2510 22155
intro 22156
dne 22157
intro 22158
intro 22159
gen 22160
gen 22161
mp 211 22080 22162
intro 22163
= 8 168
imp 22165 89
all 22166
imp 22167 89
imp 2319 22168
all 22169
imp 206 22170
all 22171
imp 97 89
imp 22173 21455
all 22174
ind 206
mp 97 2510 8254
intro 22177
dne 22178
intro 22179
gen 22180
mp 22175 22176 22181
= 25 356
imp 22183 89
all 22184
imp 22185 89
spec 175 1 2510
spec 174 17 22187
imp 21512 421
spec 22189 1 2510
imp 692 8589
spec 175 17 2510
spec 22191 1 22192
mp 121 22193 2510
subst 2481 193 5 20365 22194
mp 13058 2510 22195
intro 22196
mp 345 22190 22197
mp 337 22188 22198
subst 21508 193 5 20365 22199
mp 22186 2510 22200
intro 22201
gen 22202
mp 196 22081 22203
intro 22204
dne 22205
mp 22168 2510 22206
intro 22207
spec 97 6 2510
subst 21438 0 1 5746 22209
mp 22168 2510 22210
intro 22211
mp 192 22208 22212
intro 22213
dne 22214
intro 22215
gen 22216
intro 22217
gen 22218
mp 22172 22182 22219
mp 207 22164 22220
intro 22221
= 193 0
imp 22223 89
= 6 193
imp 22225 89
all 22226
imp 22227 89
imp 22224 22228
imp 198 22229
all 22230
= 0 0
imp 22232 89
= 0 193
imp 22234 89
all 22235
imp 22236 89
imp 22233 22237
ind 198
mp 22232 2510 5450
intro 22240
dne 22241
intro 22242
mp 22238 22239 22243
= 193 193
spec 22226 1 2510
mp 22245 22246 6135
intro 22247
intro 22248
intro 22249
gen 22250
mp 22231 22244 22251
mp 199 22222 22252
intro 22253
mp 186 22066 2510
spec 110 1 2510
spec 109 5 22256
subst 1780 5 1 2510 5812
mp 1994 22257 22258
mp 204 22255 22259
mp 15260 15261 22260
intro 22261
intro 22262
gen 22263
gen 22264
mp 190 22254 22265
intro 22266
nz 1
law 22268
+ 5 193
= 22270 3671
+ 1 6
= 22272 5966
= 6 0
imp 22273 22274
+ 1 168
= 22276 13
= 168 5
imp 22277 22278
all 22279
spec 46 193 2510
spec 22280 0 22281
spec 22275 5 22282
+ 17 6
= 22284 1
= 1 9637
refl 3671
law 22287
subst 22286 3671 5 3673 22288
subst 19600 5 3671 22289 2510
+ 17 13574
= 22291 1
+ 17 289
= 22293 19609
spec 17330 51 17331
spec 22294 1 22295
subst 22292 18530 19597 19607 22296
= 22284 25
refl 22270
law 22299
subst 22298 193 289 6133 22300
subst 22285 18529 19597 22297 22301
subst 22285 19597 7 19634 22302
subst 22285 7 3671 22290 22303
mp 22271 22283 22304
mp 22223 22269 22305
mp 89 2510 22306
intro 22307
gen 22308
mp 179 2510 22309
intro 22310
dne 22311
intro 22312
gen 22313
mp 182 22267 22314
intro 22315
spec 8611 1 2510
= 13807 193
= 1 135
refl 25
law 22320
subst 22319 25 5 2510 22321
subst 1780 5 25 22322 5812
= 13807 1
+ 51 42
s 25
= 1 13808
= 13808 1
+ 42 51
+ 5 112
+ 22330 51
= 22331 1
+ 1 9860
spec 18531 17 18533
+ 1 9885
+ 5 9890
= 22336 8
refl 22335
law 22338
subst 22337 9885 9860 9889 22339
+ 22330 1
= 22341 17328
spec 22 17 12785
spec 22342 51 22343
subst 22332 22335 22333 22340 22344
subst 22332 22333 22325 22334 22345
s 42
= 1 22331
+ 42 0
s 22349
+ 22330 0
s 22351
= 22352 193
add0 42
law 22354
refl 22350
law 22356
subst 22353 22349 42 22355 22357
addS 42 0
law 22359
subst 22332 22350 22347 22358 22360
refl 22329
law 22362
subst 22348 22329 22347 22361 22363
= 13808 193
spec 9887 1 9888
refl 22326
law 22367
subst 22365 25 42 22366 22368
subst 22328 22347 22329 22364 22369
subst 22328 22329 22325 22346 22370
subst 22327 22326 22325 22371 22368
+ 9862 5
= 22373 1
+ 51 135
= 22375 289
refl 19609
law 22377
subst 22376 25 42 22366 22378
= 22116 9918
spec 19057 17 19058
spec 22380 1 22381
subst 22374 19609 22325 22379 22382
= 13807 13
refl 169
law 22385
subst 22384 168 9860 9905 22386
subst 22324 19608 22325 22383 22387
subst 22324 22325 22326 22372 22388
subst 22318 25 5 22323 22389
mp 170 22317 22390
intro 22391
mp 8613 2510 22392
intro 22393
gen 22394
mp 107 2510 22395
intro 22396
dne 22397
intro 22398
gen 22399
gen 22400
mp 176 22316 22401
intro 22402
spec 130 1 2510
+ 113 5
= 22405 18
= 9940 113
= 9939 112
imp 22407 22408
= 14757 8
= 14756 5
imp 22410 22411
all 22412
spec 40 113 2510
spec 22413 17 22414
spec 22409 5 22415
+ 9939 17
= 22417 1
+ 1 22330
+ 133 5
= 1 22420
= 22420 1
+ 9855 5
= 22423 1
+ 5 9886
spec 32 112 17346
+ 17 9939
= 22427 25
refl 17328
law 22429
subst 22428 113 9886 22100 22430
+ 9855 1
+ 17 128
= 22432 22433
spec 16997 112 16998
spec 22434 1 22435
subst 22424 17328 22425 22431 22436
subst 22424 22425 22419 22426 22437
= 22420 13
spec 17476 5 17477
refl 159
law 22441
subst 22439 135 22330 22440 22442
subst 22422 22341 22419 22438 22443
subst 22421 159 22419 22444 22442
+ 9886 5
+ 5 127
+ 22447 17
= 22448 1
+ 1 135
+ 5 133
= 22451 8
refl 22450
law 22453
subst 22452 135 22330 22440 22454
+ 22447 1
= 22456 9921
spec 22 112 12785
spec 22457 5 22458
subst 22449 22450 22419 22455 22459
= 22417 42
refl 22405
law 22462
subst 22461 113 9886 22100 22463
subst 22418 22446 22419 22460 22464
subst 22418 22419 159 22445 22465
subst 22418 159 18 2510 22466
mp 22406 22416 22467
mp 114 22404 22468
intro 22469
mp 132 2510 22470
intro 22471
gen 22472
mp 162 2510 22473
intro 22474
dne 22475
intro 22476
gen 22477
gen 22478
gen 22479
mp 167 22403 22480
intro 22481
= 8474 146
imp 22483 89
all 22484
imp 22485 89
= 7945 1521
imp 22487 89
all 22488
imp 22489 89
+ 17695 5880
+ 1521 22491
= 22492 146
spec 22488 22491 2510
+ 13954 64
+ 7944 22495
= 22496 1286
= 1 16884
refl 532
law 22499
subst 22498 532 127 2510 22500
subst 3587 127 532 22501 3589
* 16884 5
+ 13954 22503
+ 7944 22504
* 16884 1
= 22505 22506
= 1 9939
refl 113
law 22509
subst 22508 113 17 2510 22510
subst 1729 17 113 22511 3620
= 22505 1
+ 17695 854
+ 8785 22514
+ 64 22515
* 532 113
* 16884 9939
= 1 22518
= 22518 1
+ 5 252
* 22521 9886
+ 17 569
* 22523 22447
= 22524 1
+ 64 17695
+ 8785 854
+ 22526 22527
+ 17719 13954
+ 1321 13875
+ 22529 22530
= 22531 1
+ 17695 22527
+ 64 22533
+ 13954 22530
+ 17719 22535
= 22536 17737
+ 13954 16967
+ 1321 19042
= 22538 22539
spec 20040 8785 20041
spec 22540 854 22541
refl 22534
law 22543
subst 22537 22533 22515 22542 22544
+ 22529 1
+ 17719 19042
= 22546 22547
spec 17847 17695 17848
spec 22548 22527 22549
subst 22532 22534 22516 22545 22550
* 5 9886
* 252 9886
+ 22552 22553
* 17 22447
* 569 22447
+ 22555 22556
= 22557 1
+ 22526 22553
+ 22529 22556
= 22560 22546
= 22556 1
+ 5911 1521
+ 7783 7944
= 22564 1
+ 8785 1521
+ 1321 7944
= 22567 16967
refl 22566
law 22569
subst 22568 1521 854 8092 22570
+ 1 7944
= 22564 22572
refl 22563
law 22574
subst 22573 5911 8785 17558 22575
subst 22565 22566 22527 22571 22576
* 569 8
+ 7783 1786
= 22578 22579
* 576 8
+ 7810 8124
= 22581 22582
all 22583
spec 74 252 2510
spec 22584 1 22585
spec 22580 112 22586
subst 22562 22563 22527 22577 22587
refl 22559
law 22589
subst 22561 22553 22527 22588 22590
+ 1 22556
= 22557 22592
= 22555 1
+ 59 17695
+ 69 13954
= 22596 19879
refl 22595
law 22598
subst 22597 59 64 19102 22599
spec 17106 1 17107
spec 72 112 22601
subst 22594 22595 22526 22600 22602
refl 22554
law 22604
subst 22593 22552 22526 22603 22605
subst 22558 22559 22528 22591 22606
* 22523 1
+ 70 1786
= 22608 22609
* 135 1
+ 311 59
= 22611 22612
all 22613
spec 80 5 2510
spec 22614 252 22615
spec 22610 9886 22616
subst 22525 22554 22528 22607 22617
subst 22525 22528 22516 22551 22618
* 22521 113
* 22523 9939
= 22621 22608
refl 22620
law 22623
subst 22622 113 9886 22100 22624
* 1 9939
= 22518 22626
spec 17198 5 17199
refl 22517
law 22629
subst 22627 532 22521 22628 22630
subst 22520 22620 22522 22625 22631
subst 22520 22522 22516 22619 22632
subst 22519 22517 22516 22633 22630
+ 8785 17695
+ 64 22635
+ 854 22636
+ 1321 13954
+ 17719 22638
+ 13875 22639
= 22640 1
+ 854 22635
+ 64 22642
+ 13875 22638
+ 17719 22644
= 22645 17737
= 22644 1
+ 854 17695
+ 8785 22648
+ 13875 13954
+ 1321 22650
= 22651 16967
+ 13875 1
+ 1 13875
= 22653 22654
spec 15 854 2510
spec 22655 17695 22656
refl 22649
law 22658
subst 22652 22648 22514 22657 22659
+ 13875 16967
+ 1321 22653
= 22661 22662
+ 13902 8
+ 13902 1
+ 5 22665
= 22664 22666
all 22667
spec 34 854 2510
spec 22668 8785 22669
spec 22663 17695 22670
subst 22647 22649 22515 22660 22671
refl 22643
law 22673
subst 22646 22642 22515 22672 22674
+ 13875 17737
+ 17719 22653
= 22676 22677
spec 22668 64 22669
spec 22678 22635 22679
subst 22641 22643 22516 22675 22680
* 532 1
+ 17695 22682
+ 854 22683
+ 13875 22504
= 22685 22653
= 22504 1
+ 64 8785
+ 17695 22688
+ 17719 1321
+ 13954 22690
= 22691 1
+ 17695 8785
+ 64 22693
+ 13954 1321
+ 17719 22695
= 22696 17737
spec 19880 8785 19881
refl 22694
law 22699
subst 22697 22693 22635 22698 22700
+ 13954 17737
= 22702 22547
spec 20040 64 20041
spec 22703 8785 22704
subst 22692 22694 22636 22701 22705
= 22504 19042
= 22503 1
* 22521 1
* 22523 5
= 22710 1
+ 59 5911
+ 69 7783
= 22713 1
+ 64 5911
+ 17719 7783
= 22716 17737
refl 22715
law 22718
subst 22717 5911 8785 17558 22719
= 22713 17562
refl 22712
law 22722
subst 22721 59 64 19102 22723
subst 22714 22715 22688 22720 22724
spec 22610 1 22616
subst 22711 22712 22688 22725 22726
= 22503 64
refl 22682
law 22729
subst 22728 532 22521 22628 22730
subst 22708 22709 22688 22727 22731
refl 22683
law 22733
subst 22707 22682 22688 22732 22734
subst 22687 22689 22636 22706 22735
refl 22684
law 22737
subst 22686 22683 22636 22736 22738
+ 1 22504
= 22505 22740
+ 1521 22683
refl 22742
law 22743
subst 22741 1521 854 8092 22744
subst 22513 22684 22637 22739 22745
subst 22513 22637 22516 22681 22746
subst 22513 22516 22517 22634 22747
subst 22507 113 17 22512 22748
subst 22497 532 127 22502 22749
mp 22493 22494 22750
intro 22751
mp 22490 2510 22752
intro 22753
gen 22754
mp 116 2510 22755
intro 22756
dne 22757
mp 22486 2510 22758
intro 22759
gen 22760
mp 131 2510 22761
intro 22762
dne 22763
intro 22764
intro 22765
gen 22766
gen 22767
gen 22768
gen 22769
mp 158 22482 22770
intro 22771
+ 9852 1
= 22773 133
imp 22774 89
all 22775
imp 22776 89
+ 1524 1
= 22778 9852
imp 22779 89
all 22780
imp 22781 89
+ 9852 8
= 22783 133
spec 22780 8 2510
+ 1524 18
= 22786 9886
+ 16884 1
= 22786 22788
= 22786 1
+ 5 9912
+ 1 22791
+ 532 113
+ 16884 9939
= 1 22794
= 22794 1
+ 22521 9886
+ 22523 22447
= 22798 1
+ 1 9912
+ 5 22800
spec 32 9912 17346
+ 252 9886
+ 5 22803
+ 569 22447
+ 17 22805
= 22806 25
= 22805 1
+ 1 9852
+ 5 1524
= 22810 8
spec 17198 112 17199
refl 22809
law 22813
subst 22811 9852 9912 22812 22814
+ 576 8
+ 5 2975
= 22816 22817
all 22818
spec 34 252 2510
spec 22819 1 22820
spec 9877 112 22821
subst 22808 22809 22800 22815 22822
refl 22804
law 22824
subst 22807 22803 22800 22823 22825
+ 22523 1
+ 17 2912
= 22827 22828
spec 16997 252 16998
spec 22829 9886 22830
subst 22799 22804 22801 22826 22831
subst 22799 22801 22792 22802 22832
+ 22521 113
+ 22523 9939
= 22835 22827
refl 22834
law 22837
subst 22836 113 9886 22100 22838
+ 1 9939
= 22794 22840
refl 22793
law 22842
subst 22841 532 22521 22628 22843
subst 22796 22834 22797 22839 22844
subst 22796 22797 22792 22833 22845
subst 22795 22793 22792 22846 22843
+ 9912 13
+ 127 569
+ 22849 17047
= 22850 1
+ 1 22521
+ 112 22852
+ 5 22523
+ 127 22854
= 22855 1
+ 112 22521
+ 1 22857
+ 127 22523
+ 5 22859
= 22860 8
+ 127 25
= 22862 22433
spec 17488 5 17489
spec 22863 252 22864
refl 22858
law 22866
subst 22861 22857 22791 22865 22867
spec 9922 22521 17496
subst 22856 22858 22792 22868 22869
+ 252 13
+ 112 22871
+ 569 17047
+ 127 22873
= 22874 128
= 22873 1
+ 1 532
+ 5 16884
= 22878 8
refl 22877
law 22880
subst 22879 532 22521 22628 22881
spec 9877 5 22821
subst 22876 22877 22852 22882 22883
refl 22872
law 22885
subst 22875 22871 22852 22884 22886
+ 22849 1
+ 127 2912
= 22888 22889
+ 532 1
= 22891 17485
all 22892
spec 23 112 2510
spec 22893 252 22894
spec 22890 13 22895
subst 22851 22872 22853 22887 22896
subst 22851 22853 22792 22870 22897
+ 9912 8
+ 22849 18
= 22900 22888
refl 22899
law 22902
subst 22901 8 13 17288 22903
+ 1 18
= 22786 22905
refl 22783
law 22907
subst 22906 9852 9912 22812 22908
subst 22790 22899 22848 22904 22909
subst 22790 22848 22792 22898 22910
subst 22790 22792 22793 22847 22911
subst 22789 113 17 22512 22912
subst 22787 532 127 22502 22913
mp 22784 22785 22914
intro 22915
mp 22782 2510 22916
intro 22917
gen 22918
mp 116 2510 22919
intro 22920
dne 22921
mp 22777 2510 22922
intro 22923
gen 22924
mp 131 2510 22925
intro 22926
dne 22927
intro 22928
intro 22929
gen 22930
gen 22931
gen 22932
gen 22933
mp 145 22772 22934
intro 22935
= 9920 17
spec 3285 8 2510
+ 252 18
= 22939 1
= 22939 13
= 1 14756
subst 22942 9939 112 2510 14878
subst 1799 112 9939 22943 7347
+ 1 22447
+ 14756 5
= 1 22946
= 22946 1
+ 15042 5
= 22949 1
+ 5 8721
spec 32 127 17346
+ 17 532
= 22953 25
spec 8085 1 8086
refl 9921
law 22956
subst 22954 128 8721 22955 22957
+ 15042 1
+ 17 2865
= 22959 22960
spec 16997 127 16998
spec 22961 1 22962
subst 22950 9921 22951 22958 22963
subst 22950 22951 22945 22952 22964
= 22946 13
spec 8085 5 8086
refl 9940
law 22968
subst 22966 9939 22447 22967 22969
subst 22948 22456 22945 22965 22970
subst 22947 9940 22945 22971 22969
+ 127 13
+ 252 17047
= 22974 1
+ 5 14756
= 22976 8
refl 22840
law 22978
subst 22977 9939 22447 22967 22979
spec 9878 1 9879
spec 17487 5 22981
subst 22975 22840 22945 22980 22982
= 22939 2865
refl 9920
law 22985
subst 22984 8 13 17288 22986
subst 22940 22973 22945 22983 22987
subst 22940 22945 9940 22972 22988
subst 22941 9939 112 22944 22989
subst 22940 113 17 22512 22990
mp 22937 22938 22991
intro 22992
mp 3287 2510 22993
intro 22994
gen 22995
mp 116 2510 22996
intro 22997
dne 22998
mp 3243 2510 22999
intro 23000
gen 23001
mp 116 2510 23002
intro 23003
dne 23004
intro 23005
intro 23006
gen 23007
gen 23008
gen 23009
mp 126 22936 23010
intro 23011
= 3671 1
spec 106 0 2510
= 9637 1
subst 23015 5 1 2510 3673
mp 23013 23014 23016
intro 23017
intro 23018
gen 23019
gen 23020
mp 111 23012 23021
intro 23022
= 6115 193
spec 100 51 2510
subst 6120 289 193 6136 6117
mp 23024 23025 23026
intro 23027
gen 23028
mp 103 23023 23029
intro 23030
spec 95 1 2510
mp 3 23032 7700
intro 23033
gen 23034
mp 98 23031 23035
intro 23036
= 5966 1
spec 90 0 2510
mp 23038 23039 5968
intro 23040
gen 23041
mp 93 23037 23042
intro 23043
* 69 193
* 5 193
* 17 23046
= 23045 23047
imp 84 23048
all 23049
* 59 0
* 5 3666
= 23051 23052
ind 84
* 69 0
= 23055 1
= 11161 70
= 1 3668
refl 3666
law 23059
subst 23058 3666 0 3676 23060
refl 3668
law 23062
subst 23057 0 3666 23061 23063
= 1 11161
mul0 5
law 23066
subst 23065 3668 0 23067 23063
subst 5377 3668 23052 23064 23068
mul0 59
law 23070
subst 23056 0 23052 23069 23071
mp 23053 23054 23072
* 406 6
= 23074 1
+ 82 69
* 406 5
+ 23077 406
= 23078 1
+ 83 69
+ 20288 406
= 23081 1
+ 59 5
* 17 23083
+ 69 17
* 112 23085
= 23086 311
* 17 6
= 1 23088
mulS 5 1
law 23090
refl 23046
law 23092
subst 23089 23046 23083 23091 23093
refl 23084
law 23095
subst 23087 23083 23046 23094 23096
= 1 23086
* 112 1705
+ 20288 311
= 23099 23100
spec 17913 59 17914
spec 23101 5 23102
subst 23098 23084 23080 23103 23096
subst 23082 23084 23047 23097 23104
= 23078 19402
refl 23076
law 23107
subst 23106 82 83 2510 23108
subst 23079 23080 23047 23105 23109
mulS 69 1
law 23111
subst 23075 23076 23047 23110 23112
intro 23113
gen 23114
mp 23050 23073 23115
gen 23116
gen 23117
mp 87 23044 23118
intro 23119
* 13527 5
= 23121 1
* 1 18
* 5 13527
= 23124 1
+ 2563 64
+ 17695 17719
= 23127 1
+ 70 64
+ 148 17719
= 23130 1687
spec 66 1 2510
spec 65 5 23132
refl 23129
law 23134
subst 23131 64 59 23133 23135
+ 1 17719
= 23127 23137
spec 65 17 23132
refl 23126
law 23140
subst 23138 2563 70 23139 23141
subst 23128 23129 77 23136 23142
* 5 113
+ 17695 59
= 23144 23145
spec 73 17 17142
spec 23146 5 23147
subst 23125 23126 77 23143 23148
* 13527 1
* 1 13527
= 23150 23151
spec 66 18 2510
spec 23152 1 23153
subst 23122 23123 77 23149 23154
gen 23155
gen 23156
gen 23157
mp 81 23120 23158
intro 23159
* 17 22270
* 17 193
+ 69 23162
= 23161 23163
imp 72 23164
all 23165
* 5 5966
+ 59 3668
= 23167 23168
ind 72
* 17 3671
= 23171 1
= 69 1
+ 59 0
+ 69 0
= 23175 1705
refl 23174
law 23177
subst 23176 0 3668 23068 23178
= 1 23175
add0 59
law 23181
subst 23180 23174 59 23182 23178
subst 23173 23174 23168 23179 23183
= 23171 70
refl 23167
law 23186
subst 23185 5966 1 5968 23187
subst 23172 59 23168 23184 23188
mp 23169 23170 23189
* 112 22284
= 23191 1
* 17 9
s 18
* 112 23194
= 23195 1
+ 68 17
* 112 18
+ 23198 112
= 23199 1
+ 71 17
+ 406 148
+ 23202 112
= 23203 1
+ 70 17
+ 69 23205
+ 148 112
+ 406 23207
= 23208 1674
* 112 6
= 1 23210
mulS 17 1
law 23212
refl 23162
law 23214
subst 23211 23162 23205 23213 23215
refl 23206
law 23217
subst 23209 23205 23162 23216 23218
+ 23202 1
+ 406 1687
= 23220 23221
+ 7757 1
+ 1638 8
= 23223 23224
all 23225
spec 23 69 2510
spec 23226 70 23227
spec 23222 17 23228
subst 23204 23206 23163 23219 23229
= 23199 9886
refl 23197
law 23232
subst 23231 68 71 2510 23233
subst 23200 23201 23163 23230 23234
mulS 17 8
law 23236
subst 23196 23197 23163 23235 23237
= 23191 311
addS 5 1
law 23240
refl 23161
law 23242
subst 23239 22270 9 23241 23243
subst 23192 23193 23163 23238 23244
intro 23245
gen 23246
mp 23166 23190 23247
gen 23248
gen 23249
mp 75 23160 23250
intro 23251
= 23046 21141
imp 65 23253
all 23254
= 3666 48
ind 65
= 3668 1
= 1 7703
spec 49 1 2510
refl 48
law 23261
subst 23259 48 0 23260 23262
subst 23258 0 48 23263 3676
mp 23256 23257 23264
= 23088 1
= 23085 1
+ 64 5
* 6 17
= 1 23269
spec 62 1 2510
spec 61 5 23271
refl 21141
law 23273
subst 23270 21141 23268 23272 23274
= 23085 42
refl 23083
law 23277
subst 23276 59 64 2510 23278
subst 23267 23268 21141 23275 23279
subst 23266 23083 21141 23280 23091
intro 23281
gen 23282
mp 23255 23265 23283
gen 23284
mp 67 23252 23285
intro 23286
* 6 193
+ 23046 193
= 23288 23289
imp 61 23290
all 23291
+ 3666 0
= 21264 23293
ind 61
= 21268 1
+ 3668 0
= 1 23297
add0 3666
law 23299
refl 23293
law 23301
subst 23298 23293 3666 23300 23302
subst 5377 3666 23293 23303 23061
subst 23296 0 23293 23304 21272
mp 23294 23295 23305
* 168 6
= 23307 1
+ 8626 168
= 23309 1
+ 60 6
+ 69 5
+ 23312 168
= 23313 1
+ 60 5
s 23315
+ 23312 17
s 23317
= 23318 1
+ 23083 1
s 23320
+ 23085 5
s 23322
= 23323 1
+ 23083 193
+ 23085 6
= 23326 22272
refl 23325
law 23328
subst 23327 23083 23046 23094 23329
= 1 23326
addS 23083 1
law 23332
subst 23331 23325 23321 23333 23329
subst 23324 23325 23289 23330 23334
= 23318 193
+ 23312 1
+ 1705 5
= 23337 23338
+ 502 1
+ 1674 5
= 23340 23341
all 23342
spec 29 59 2510
spec 23343 1 23344
spec 23339 5 23345
refl 23316
law 23347
subst 23336 23315 23320 23346 23348
subst 23319 23321 23289 23335 23349
addS 60 5
law 23351
subst 23314 23316 23289 23350 23352
= 23309 22276
subst 23354 58 60 2510 21392
subst 23310 23311 23289 23353 23355
mulS 6 1
law 23357
subst 23308 21390 23289 23356 23358
intro 23359
gen 23360
mp 23292 23306 23361
gen 23362
mp 63 23287 23363
intro 23364
* 51 193
= 23366 193
imp 56 23367
all 23368
* 51 0
= 23370 0
ind 56
mul0 51
law 23373
mp 23371 23372 23374
* 51 6
= 23376 1
+ 55 51
+ 218 51
= 23379 1
+ 55 0
s 23381
+ 218 0
s 23383
= 23384 1
s 55
= 219 193
refl 23386
law 23388
subst 23387 55 1 2510 23389
= 23384 193
add0 55
law 23392
refl 23382
law 23394
subst 23391 23381 55 23393 23395
subst 23385 23386 193 23390 23396
addS 55 0
law 23398
subst 23380 23382 193 23397 23399
mulS 51 1
law 23401
subst 23377 23378 193 23400 23402
intro 23403
gen 23404
mp 23369 23375 23405
mp 57 23365 23406
intro 23407
= 17089 1
+ 3666 1
+ 3668 5
= 23411 1
= 23411 13
refl 23410
law 23414
subst 23413 3666 0 3676 23415
subst 23412 2 1 7700 23416
mulS 1 0
law 23418
subst 23409 23410 1 23417 23419
gen 23420
mp 54 23408 23421
intro 23422
* 0 193
= 23424 0
imp 49 23425
all 23426
= 2002 0
ind 49
mp 23428 23429 5971
* 0 6
= 23431 1
+ 48 0
+ 7703 0
= 23434 1
add0 48
law 23436
subst 23435 48 0 2510 23437
mulS 0 1
law 23439
subst 23432 23433 0 23438 23440
intro 23441
gen 23442
mp 23427 23430 23443
mp 50 23423 23444
intro 23445
= 113 25
imp 23447 6564
= 128 8
imp 23449 7772
all 23450
spec 40 17 2510
spec 23451 5 23452
spec 23448 1 23453
= 135 1
= 22330 1
spec 14 5 6116
subst 23456 13 8 23457 2510
subst 23455 42 8 23458 22366
mp 36 23454 23459
intro 23460
gen 23461
gen 23462
gen 23463
mp 47 23446 23464
intro 23465
+ 17 193
= 23467 22270
imp 23468 37
imp 38 23469
all 23470
= 3671 5966
imp 23472 104
ind 38
subst 23015 5966 1 5968 2510
subst 1655 3671 1 23475 22289
intro 23476
mp 23473 23474 23477
= 22326 9
inj 25 8
law 23480
+ 112 6
= 23482 1
subst 23483 22270 9 23241 2510
= 1 23482
addS 17 1
law 23486
refl 23467
law 23488
subst 23485 23467 22326 23487 23489
subst 22328 23467 9 23484 23490
mp 23479 23481 23491
mp 36 2510 23492
intro 23493
intro 23494
gen 23495
mp 23471 23478 23496
gen 23497
gen 23498
mp 41 23466 23499
intro 23500
+ 112 18
= 23502 1
+ 13527 5
= 23504 1
+ 17047 1
+ 17 112
+ 23507 1
= 23508 17764
spec 16997 17 16998
spec 23509 1 23510
= 23504 13
spec 9887 5 9888
refl 19
law 23514
subst 23512 18 17047 23513 23515
subst 23505 23506 31 23511 23516
= 1 23504
+ 13527 1
= 23519 17763
spec 9942 5 9943
spec 23520 1 23521
subst 23518 19 20 23522 23515
subst 23503 19 31 23517 23523
gen 23524
gen 23525
gen 23526
mp 35 23501 23527
intro 23528
+ 17 13
+ 135 17
= 1 23531
spec 9942 1 9943
spec 16996 5 23533
refl 26
law 23535
subst 23532 26 23530 23534 23536
= 23502 113
refl 20
law 23539
subst 23538 8 13 17288 23540
subst 23503 23530 26 23537 23541
subst 23505 20 26 23542 23522
gen 23543
gen 23544
gen 23545
mp 30 23529 23546
intro 23547
+ 18 193
+ 17 22270
= 23549 23550
imp 21 23551
all 23552
+ 8 0
+ 5 5966
= 23554 23555
ind 21
+ 18 0
= 23558 1
= 18 25
= 1 3671
refl 5966
law 23562
subst 23561 5966 1 5968 23563
refl 8
law 23565
subst 23560 1 5966 23564 23566
add0 8
law 23568
subst 23559 8 23555 23567 23569
mp 23556 23557 23570
+ 13527 6
= 23572 1
s 19
s 23504
= 23575 1
s 20
s 23502
= 23578 1
+ 17 9
+ 112 23194
= 23581 113
= 1 22284
subst 23583 22270 9 23241 22300
refl 23580
law 23585
subst 23582 9 22270 23584 23586
= 1 23581
addS 17 8
law 23589
subst 23588 23580 23577 23590 23586
subst 23579 23580 23550 23587 23591
= 23575 193
refl 23574
law 23594
subst 23593 19 20 2510 23595
subst 23576 23577 23550 23592 23596
addS 18 1
law 23598
subst 23573 23574 23550 23597 23599
intro 23600
gen 23601
mp 23553 23571 23602
gen 23603
gen 23604
mp 24 23548 23605
intro 23606
= 22270 19592
imp 14 23608
all 23609
= 5966 2
ind 14
+ 0 5
= 1 23613
refl 2
law 23615
subst 23614 2 1 7700 23616
subst 23013 1 2 23617 5968
mp 23611 23612 23618
= 23194 1
s 13
= 1 19595
spec 11 1 2510
spec 10 5 23623
subst 23622 19592 23621 23624 19640
= 23194 193
refl 9
law 23627
subst 23626 8 13 2510 23628
subst 23620 23621 19592 23625 23629
subst 22285 9 19592 23630 23241
intro 23631
gen 23632
mp 23610 23619 23633
gen 23634
mp 16 23607 23635
intro 23636
+ 6 193
s 22270
= 23638 23639
imp 10 23640
all 23641
+ 193 0
= 23643 6121
ind 10
+ 6 0
= 23646 1
subst 22225 1 5966 23564 6135
add0 193
law 23649
subst 23647 193 6121 23648 23650
mp 23644 23645 23651
+ 168 6
= 23653 1
s 7
s 19598
= 23656 1
s 9
s 23194
= 23659 193
refl 23658
law 23661
subst 23660 9 22270 23584 23662
= 23656 193
refl 23655
law 23665
subst 23664 7 9 2510 23666
subst 23657 23658 23639 23663 23667
addS 6 1
law 23669
subst 23654 23655 23639 23668 23670
intro 23671
gen 23672
mp 23642 23652 23673
gen 23674
mp 12 23637 23675
intro 23676
+ 0 193
= 23678 193
imp 3 23679
all 23680
= 5817 0
ind 3
mp 23682 23683 5819
+ 0 6
= 23685 1
s 2
s 23613
= 23688 193
refl 23687
law 23690
subst 23689 2 1 2510 23691
addS 0 1
law 23693
subst 23686 23687 193 23692 23694
intro 23695
gen 23696
mp 23681 23684 23697
mp 4 23677 23698"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n5) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n11 + (n5 * n9))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 * n5)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → ((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n7) → False)) → False)))))))))))))) → False)) → False) → ((((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ 0) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n6) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n6) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n6) * n5))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n12) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n12) * n1))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n3))) → False)) → False) → (((∀ n16 : Nat, ((n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n5))) → False)) → False) → (((∀ n16 : Nat, ((n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (n16 + (n7 * n13))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) + (n16 + (n7 * n13)))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ (n16 + (n7 * n14))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n3))) → False)) → False) → (((∀ n17 : Nat, ((n2 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n3))) + (n16 + (n7 * n14)))) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 * n7)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n5))) → False)) → False) → (((∀ n17 : Nat, ((n4 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n5))) + (n15 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) → (n9 = (n10 + (n11 * n8)))))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n5) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n11 + (n5 * n9))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 * n5)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → ((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n7) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → (((n1 + (n0 * n2)) = n3) → (((((n0 = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → ((((n0 * n4) + n6) = n3) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n5 = n3)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((n0 * n6) + n5) = n3) → False)) → False) → False)) → False)) → False)) → False) → (((n4 = n2) → ((n5 = n1) → False)) → False))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((n5 = 0) → (n10 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n5) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n5) → False)) → False) → ((((n5 * n10) + n13) = n12) → False)) → False) → False)) → False)) → False)) → False) → (((((((n5 = 0) → (n11 = n12)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n5) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((∀ n13 : Nat, ((((n5 * n13) + n11) = n12) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ (n11 + (n5 * n9))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n6 = n7)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ 0) + ((Nat.succ 0) * n5))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + ((Nat.succ 0) + ((Nat.succ 0) * n5)))) → False)) → False) → False)) → False))))) → (n3 = n2)))))))) → ((∀ n0 : Nat, ((n0 + (0 * 0)) = n0)) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((((n3 = 0) → (n7 = n8)) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n3) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((∀ n9 : Nat, ((((n3 * n9) + n7) = n8) → False)) → False) → False)) → False)) → False)) → False) → False)) → False))))) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False))))))))))) → False)) → False) → ((((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, ((((n7 = 0) → (((((∀ n8 : Nat, ((((Nat.succ (n7 + (n3 * n6))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (n7 + (n3 * n6)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (n4 = 0))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n6) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n11) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n11) * n5))) → False)) → False) → (((∀ n15 : Nat, ((n4 = ((n15 * (Nat.succ ((Nat.succ n11) * n5))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (n15 + (n7 * n12))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n1))) + (n15 + (n7 * n12)))) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ (n15 + (n7 * n13))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) → False)) → False) → (((∀ n16 : Nat, ((n2 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n15 + (n7 * n13)))) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 * n7)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n5))) → False)) → False) → (((∀ n16 : Nat, ((n4 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n5))) + (n14 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) → (n8 = n9))))))))))))))))))) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((((n0 = 0) → ((((n1 = 0) → (n2 = 0)) → ((((n1 = 0) → False) → (n2 = (Nat.succ 0))) → False)) → False)) → (((((n0 = (Nat.succ 0)) → (n2 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((((n1 = 0) → (n2 = 0)) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n5) → False)) → False))) → ((((n1 = 0) → False) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((Nat.succ n5) = n2) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = n1) → False)) → False))))) → False)) → False)) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n2 + n5) = n3) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n4) → False)) → False)) → ((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((n2 + n5) = n3) → False)) → False)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (∃ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n5)) ∧ (((∃ n12 : Nat, (((Nat.succ (n11 + (n5 * n9))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 * n5)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 * n5)))))))))))))) → (∃ n8 : Nat, (((Nat.succ n6) + n8) = n7)))))))))))))))) ∧ (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ 0) * n1))) + n8)))) → (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n6) * n1))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n6) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n6) * n5))) + n11)))) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n12) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n12) * n1))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n3)))) ∧ (∃ n16 : Nat, (n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n5)))) ∧ (∃ n16 : Nat, (n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n15)))) → (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (n16 + (n7 * n13))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) + (n16 + (n7 * n13)))))) ∧ (((∃ n17 : Nat, (((Nat.succ (n16 + (n7 * n14))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n3)))) ∧ (∃ n17 : Nat, (n2 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n3))) + (n16 + (n7 * n14)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 * n7)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n5)))) ∧ (∃ n17 : Nat, (n4 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n5))) + (n15 * n7)))))))))))))))) → (n9 = (n10 + (n11 * n8)))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (∃ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n5)) ∧ (((∃ n12 : Nat, (((Nat.succ (n11 + (n5 * n9))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 * n5)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 * n5)))))))))))))) → (∃ n8 : Nat, (((Nat.succ n6) + n8) = n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, ((n1 + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n3 + n5) = n4))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → (((n1 + (n0 * n2)) = n3) → ((((n0 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) ∧ (((n0 * n4) + n6) = n3))))) → ((((n0 = 0) → (n5 = n3)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (∃ n6 : Nat, (((n0 * n6) + n5) = n3))))) → ((n4 = n2) ∧ (n5 = n1)))))))))))))))) ∧ (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (∃ n11 : Nat, (∃ n12 : Nat, ((((n5 = 0) → (n10 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n5)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n5)) ∧ (((n5 * n10) + n13) = n12))))) ∧ ((((n5 = 0) → (n11 = n12)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n5)) → ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) ∧ (∃ n13 : Nat, (((n5 * n13) + n11) = n12))))) ∧ (((∃ n13 : Nat, (((Nat.succ (n11 + (n5 * n9))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))))) ∧ ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n12))))))))))))))) → (n6 = n7)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ 0) + ((Nat.succ 0) * n5))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + ((Nat.succ 0) + ((Nat.succ 0) * n5)))))))))) → (n3 = n2)))))))) ∧ (∀ n0 : Nat, ((n0 + (0 * 0)) = n0))))) ∧ (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (∃ n8 : Nat, (((n3 = 0) → (n7 = n8)) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n3)) → ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) ∧ (∃ n9 : Nat, (((n3 * n9) + n7) = n8)))))))))) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = n3))))))))))))) ∧ (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)))) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (∃ n7 : Nat, ((n7 = 0) ∧ ((∃ n8 : Nat, (((Nat.succ (n7 + (n3 * n6))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (n7 + (n3 * n6)))))))))))) → (n4 = 0))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n6) * n1))) + n8)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n11) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n11) * n5)))) ∧ (∃ n15 : Nat, (n4 = ((n15 * (Nat.succ ((Nat.succ n11) * n5))) + n14)))) → (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (n15 + (n7 * n12))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n1))) + (n15 + (n7 * n12)))))) ∧ (((∃ n16 : Nat, (((Nat.succ (n15 + (n7 * n13))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3)))) ∧ (∃ n16 : Nat, (n2 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n15 + (n7 * n13)))))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 * n7)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n5)))) ∧ (∃ n16 : Nat, (n4 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n5))) + (n14 * n7)))))))))))))))) → (n8 = n9))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((((n0 = 0) → (((n1 = 0) → (n2 = 0)) ∧ (((n1 = 0) → False) → (n2 = (Nat.succ 0))))) ∧ (((n0 = (Nat.succ 0)) → (n2 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → (n2 = 0)) ∧ ((∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) → (∃ n6 : Nat, (((Nat.succ n1) + n6) = n5)))) ∧ (((n1 = 0) → False) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) ∧ (∀ n5 : Nat, (∀ n6 : Nat, (((Nat.succ n5) = n2) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) → (∃ n7 : Nat, ((n6 + n7) = n1))))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (((∃ n5 : Nat, ((n2 + n5) = n3)) → (∃ n5 : Nat, (((Nat.succ n1) + n5) = n4))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n4)) → (∃ n5 : Nat, ((n2 + n5) = n3)))))))))))))))))) :=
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
