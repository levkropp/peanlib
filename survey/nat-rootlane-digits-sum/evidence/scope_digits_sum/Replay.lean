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
v n11
v n9
* 83 6
+ 82 84
v n10
* 83 2
+ 86 87
= 85 88
imp 89 10
all 90
imp 91 10
imp 92 10
all 93
imp 94 10
z
s 96
+ 97 2
* 97 26
s 99
= 98 100
imp 101 10
all 102
imp 103 10
* 2 100
+ 105 96
= 33 106
imp 107 10
all 108
imp 109 10
imp 110 10
imp 104 111
imp 112 10
* 97 4
s 114
= 98 115
imp 116 10
all 117
imp 118 10
v n5
* 2 115
+ 121 96
= 120 122
imp 123 10
all 124
imp 125 10
imp 126 10
imp 119 127
imp 128 10
* 1 26
s 130
= 25 131
imp 132 10
all 133
imp 134 10
* 2 131
+ 136 14
= 33 137
imp 138 10
all 139
imp 140 10
imp 141 10
imp 135 142
imp 143 10
* 1 4
s 145
= 32 146
imp 147 10
all 148
imp 149 10
* 2 146
+ 151 6
= 120 152
imp 153 10
all 154
imp 155 10
imp 156 10
imp 150 157
imp 158 10
= 3 26
imp 160 10
all 161
imp 162 10
* 1 83
s 164
= 25 165
imp 166 10
all 167
imp 168 10
* 2 165
+ 170 14
= 86 171
imp 172 10
all 173
imp 174 10
imp 175 10
imp 169 176
imp 177 10
* 1 33
s 179
= 32 180
imp 181 10
all 182
imp 183 10
* 2 180
+ 185 6
= 40 186
imp 187 10
all 188
imp 189 10
imp 190 10
imp 184 191
imp 192 10
v n14
* 194 0
+ 6 195
s 196
+ 197 2
s 5
* 199 86
s 200
= 198 201
imp 202 10
all 203
imp 204 10
* 2 201
+ 206 196
= 82 207
imp 208 10
all 209
imp 210 10
imp 211 10
imp 205 212
imp 213 10
v n13
* 215 14
+ 6 216
s 217
+ 218 2
* 199 40
s 220
= 219 221
imp 222 10
all 223
imp 224 10
* 2 221
+ 226 217
= 83 227
imp 228 10
all 229
imp 230 10
imp 231 10
imp 225 232
imp 233 10
imp 234 10
imp 214 235
imp 236 10
imp 237 10
all 238
imp 239 10
imp 193 240
imp 178 241
imp 163 242
all 243
all 244
all 245
+ 0 84
+ 14 87
= 247 248
imp 249 10
all 250
imp 251 10
imp 252 10
all 253
imp 254 10
imp 246 255
imp 159 256
imp 144 257
imp 129 258
imp 113 259
imp 95 260
all 261
all 262
all 263
all 264
all 265
all 266
all 267
all 268
all 269
all 270
= 6 96
= 2 14
imp 272 273
= 98 14
imp 275 10
all 276
imp 277 10
= 32 14
imp 279 10
all 280
imp 281 10
* 14 2
+ 283 6
= 284 0
imp 285 10
all 286
imp 287 10
imp 288 10
imp 282 289
imp 290 10
imp 278 291
imp 292 10
imp 274 293
imp 294 10
* 0 6
+ 4 296
* 0 2
+ 14 298
= 297 299
imp 300 10
all 301
imp 302 10
imp 303 10
all 304
imp 305 10
imp 295 306
all 307
all 308
all 309
* 4 6
+ 0 311
* 4 2
+ 14 313
= 312 314
imp 315 10
all 316
imp 317 10
imp 318 10
all 319
imp 320 10
= 298 14
imp 322 10
all 323
imp 324 10
= 298 6
imp 326 10
all 327
imp 328 10
imp 325 329
imp 329 325
imp 331 10
imp 330 332
imp 333 10
imp 321 334
all 335
all 336
all 337
imp 338 10
imp 310 339
imp 340 10
imp 341 10
imp 271 342
imp 343 10
imp 344 10
imp 81 345
imp 346 10"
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
+ 51 1
= 221 6
imp 222 89
all 223
imp 224 89
all 225
= 221 17
imp 227 89
all 228
imp 229 89
= 221 5
imp 231 89
all 232
imp 233 89
= 221 69
imp 235 89
all 236
imp 237 89
imp 234 238
imp 230 239
all 240
all 241
* 117 1
= 243 17
imp 244 89
all 245
imp 246 89
= 243 69
imp 248 89
all 249
imp 250 89
imp 247 251
all 252
all 253
all 254
imp 178 113
all 256
all 257
= 25 69
imp 259 89
all 260
imp 261 89
imp 234 262
all 263
all 264
= 8 117
imp 266 89
all 267
imp 268 89
= 59 17
imp 270 89
all 271
imp 272 89
imp 269 273
imp 234 274
all 275
imp 126 89
imp 276 277
imp 278 89
imp 279 89
imp 234 280
imp 281 89
imp 282 89
all 283
imp 284 89
all 285
all 286
s 117
= 7 288
imp 289 89
all 290
imp 291 89
* 288 1
+ 293 5
= 294 17
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 301 89
all 302
imp 303 89
all 304
all 305
* 173 117
s 307
= 7 308
imp 309 89
all 310
imp 311 89
* 308 1
+ 313 5
= 314 132
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
* 1 308
+ 322 5
= 132 323
imp 324 89
all 325
imp 326 89
imp 327 89
imp 312 328
imp 329 89
imp 321 330
all 331
all 332
all 333
all 334
imp 330 89
all 336
imp 337 89
all 338
all 339
all 340
imp 234 202
all 342
* 5 5
* 5 344
s 345
= 58 346
imp 347 89
all 348
imp 349 89
imp 234 350
all 351
* 117 17
* 353 59
* 153 70
= 354 355
all 356
all 357
all 358
all 359
= 221 132
imp 361 89
all 362
imp 363 89
= 8 132
imp 365 89
all 366
imp 367 89
v n5
= 59 369
imp 370 89
all 371
imp 372 89
imp 368 373
imp 234 374
all 375
= 25 117
imp 377 89
all 378
imp 379 89
= 7 17
imp 381 89
all 382
imp 383 89
* 173 369
s 385
* 386 5
* 288 369
s 388
* 389 1
s 390
= 387 391
imp 392 89
all 393
imp 394 89
imp 395 89
all 396
imp 397 89
imp 384 398
imp 380 399
imp 376 400
imp 364 401
all 402
all 403
all 404
all 405
s 70
* 5 407
+ 408 1
* 17 409
s 410
s 69
* 412 407
= 411 413
all 414
all 415
all 416
= 59 117
imp 418 89
all 419
imp 420 89
imp 209 421
imp 234 422
all 423
= 7 117
imp 425 89
all 426
imp 427 89
* 6 132
s 429
* 430 1
* 288 132
s 432
* 433 17
s 434
= 431 435
imp 436 89
all 437
imp 438 89
imp 428 439
all 440
imp 441 89
all 442
imp 443 89
imp 424 444
imp 230 445
all 446
all 447
s 293
+ 353 5
* 449 450
+ 17 451
* 1 450
+ 453 17
* 454 288
+ 455 5
= 452 456
all 457
all 458
all 459
all 460
= 174 433
imp 462 89
all 463
imp 464 89
* 1 433
+ 466 17
= 369 467
imp 468 89
all 469
imp 470 89
imp 471 89
imp 465 472
imp 473 89
* 433 1
= 475 5
imp 476 89
all 477
imp 478 89
+ 369 5
= 480 467
imp 481 89
all 482
imp 483 89
imp 484 89
imp 465 485
imp 486 89
imp 479 487
imp 474 488
all 489
all 490
all 491
all 492
all 493
= 221 117
imp 495 89
all 496
imp 497 89
= 59 132
imp 499 89
all 500
imp 501 89
imp 269 502
imp 234 503
all 504
= 5 467
imp 506 89
all 507
imp 508 89
imp 509 89
imp 465 510
imp 511 89
= 174 369
imp 513 89
all 514
imp 515 89
v n6
* 173 517
s 518
= 7 519
imp 520 89
all 521
imp 522 89
v n7
* 1 519
+ 525 5
= 524 526
imp 527 89
all 528
imp 529 89
imp 530 89
imp 523 531
imp 532 89
= 117 526
imp 534 89
all 535
imp 536 89
imp 537 89
imp 523 538
imp 539 89
imp 533 540
imp 516 541
all 542
all 543
imp 544 89
imp 512 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 269 550
imp 505 551
imp 498 552
all 553
all 554
all 555
all 556
imp 330 368
all 558
all 559
all 560
all 561
imp 205 384
all 563
all 564
s 132
+ 566 1
s 369
= 567 568
imp 569 89
all 570
imp 571 89
* 566 5
+ 573 117
= 574 369
* 566 1
+ 576 17
= 577 369
imp 578 209
imp 575 579
imp 572 580
all 581
all 582
all 583
all 584
all 585
all 586
= 174 288
imp 588 89
all 589
imp 590 89
+ 293 17
= 592 132
imp 593 89
all 594
imp 595 89
imp 596 89
imp 591 597
imp 598 89
= 294 132
imp 600 89
all 601
imp 602 89
imp 603 89
imp 292 604
imp 605 89
imp 606 109
imp 599 607
all 608
all 609
all 610
all 611
imp 330 321
all 613
all 614
all 615
all 616
= 7 433
imp 618 89
all 619
imp 620 89
+ 466 5
= 369 622
imp 623 89
all 624
imp 625 89
imp 626 89
imp 621 627
imp 628 89
imp 629 109
imp 474 630
all 631
all 632
all 633
all 634
all 635
= 133 5
imp 637 89
all 638
imp 639 89
* 173 132
s 641
= 7 642
imp 643 89
all 644
imp 645 89
* 1 642
+ 647 5
= 117 648
imp 649 89
all 650
imp 651 89
imp 652 89
imp 646 653
imp 654 89
imp 533 655
imp 516 656
all 657
all 658
imp 659 89
all 660
imp 661 89
imp 640 662
imp 276 663
imp 234 664
all 665
all 666
all 667
all 668
+ 288 1
s 573
= 670 671
imp 672 89
all 673
imp 674 89
* 1 671
+ 676 117
= 17 677
imp 678 89
all 679
imp 680 89
imp 681 89
imp 675 682
imp 683 89
= 174 517
imp 685 89
all 686
imp 687 89
* 173 524
s 689
= 7 690
imp 691 89
all 692
imp 693 89
v n8
* 1 690
+ 696 5
= 695 697
imp 698 89
all 699
imp 700 89
imp 701 89
imp 694 702
imp 703 89
imp 704 330
imp 688 705
all 706
all 707
imp 708 89
imp 684 709
imp 710 89
imp 711 89
all 712
imp 713 89
imp 714 89
all 715
imp 716 89
all 717
all 718
all 719
all 720
+ 17 153
+ 17 243
= 722 723
imp 724 89
all 725
imp 726 89
imp 727 89
all 728
imp 729 89
all 730
all 731
* 369 5
+ 132 733
* 369 1
+ 117 735
= 734 736
imp 737 89
all 738
imp 739 89
imp 740 89
all 741
imp 742 89
+ 117 733
+ 17 735
= 744 745
imp 746 89
all 747
imp 748 89
imp 749 89
all 750
imp 751 89
= 734 745
imp 753 89
all 754
imp 755 89
imp 756 89
all 757
imp 758 89
imp 752 759
imp 743 760
all 761
all 762
all 763
all 764
+ 138 733
+ 117 17
+ 767 735
= 766 768
imp 769 89
all 770
imp 771 89
imp 772 89
all 773
imp 774 89
imp 743 775
all 776
all 777
all 778
all 779
+ 17 132
+ 781 733
+ 17 117
+ 783 735
= 782 784
imp 785 89
all 786
imp 787 89
imp 788 89
all 789
imp 790 89
imp 743 791
all 792
all 793
all 794
all 795
* 517 5
+ 369 797
* 517 1
+ 132 799
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
all 805
imp 806 89
+ 117 797
+ 17 799
= 808 809
imp 810 89
all 811
imp 812 89
imp 813 89
all 814
imp 815 89
+ 369 117
+ 817 797
+ 138 799
= 818 819
imp 820 89
all 821
imp 822 89
imp 823 89
all 824
imp 825 89
imp 816 826
imp 807 827
all 828
all 829
all 830
all 831
all 832
+ 151 733
+ 353 735
= 834 835
imp 836 89
all 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 743 842
all 843
all 844
all 845
all 846
* 17 132
+ 848 733
* 17 117
+ 850 735
= 849 851
imp 852 89
all 853
imp 854 89
imp 855 89
all 856
imp 857 89
imp 743 858
all 859
all 860
all 861
all 862
* 369 117
+ 864 797
+ 151 799
= 865 866
imp 867 89
all 868
imp 869 89
imp 870 89
all 871
imp 872 89
imp 816 873
imp 807 874
all 875
all 876
all 877
all 878
all 879
v n11
v n9
* 882 5
+ 881 883
v n10
* 882 1
+ 885 886
= 884 887
imp 888 89
all 889
imp 890 89
imp 891 89
all 892
imp 893 89
* 51 517
s 895
= 221 896
imp 897 89
all 898
imp 899 89
* 1 896
+ 901 0
= 524 902
imp 903 89
all 904
imp 905 89
imp 906 89
imp 900 907
imp 908 89
* 51 132
s 910
= 221 911
imp 912 89
all 913
imp 914 89
* 1 911
+ 916 0
= 369 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 915 922
imp 923 89
* 288 517
s 925
= 174 926
imp 927 89
all 928
imp 929 89
* 1 926
+ 931 17
= 524 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 930 937
imp 938 89
= 670 517
imp 940 89
all 941
imp 942 89
* 288 882
s 944
= 174 945
imp 946 89
all 947
imp 948 89
* 1 945
+ 950 17
= 885 951
imp 952 89
all 953
imp 954 89
imp 955 89
imp 949 956
imp 957 89
* 288 524
s 959
= 7 960
imp 961 89
all 962
imp 963 89
* 1 960
+ 965 5
= 695 966
imp 967 89
all 968
imp 969 89
imp 970 89
imp 964 971
imp 972 89
v n14
* 974 117
+ 5 975
s 976
+ 977 1
s 566
* 979 885
s 980
= 978 981
imp 982 89
all 983
imp 984 89
* 1 981
+ 986 976
= 881 987
imp 988 89
all 989
imp 990 89
imp 991 89
imp 985 992
imp 993 89
v n13
* 995 17
+ 5 996
s 997
+ 998 1
* 979 695
s 1000
= 999 1001
imp 1002 89
all 1003
imp 1004 89
* 1 1001
+ 1006 997
= 882 1007
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
imp 1005 1012
imp 1013 89
imp 1014 89
imp 994 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 973 1020
imp 958 1021
imp 943 1022
all 1023
all 1024
all 1025
+ 117 883
+ 17 886
= 1027 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 1026 1035
imp 629 1036
imp 939 1037
imp 924 1038
imp 909 1039
imp 894 1040
all 1041
all 1042
all 1043
all 1044
all 1045
all 1046
all 1047
all 1048
all 1049
all 1050
+ 69 1
= 1052 117
imp 1053 89
imp 428 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 234 1062
all 1063
all 1064
= 17 0
= 5 0
imp 1066 1067
= 7 132
imp 1069 89
all 1070
imp 1071 89
+ 353 1
= 1073 132
imp 1074 89
imp 1072 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 498 1080
imp 1081 89
imp 1068 1082
imp 1083 89
imp 1056 1084
all 1085
all 1086
all 1087
all 1088
imp 1067 196
imp 230 1059
imp 1091 89
imp 1090 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
all 1097
all 1098
= 670 369
imp 1100 89
all 1101
imp 1102 89
* 132 117
+ 1104 17
= 1105 369
imp 1106 89
imp 1103 1107
imp 1108 89
= 7 369
imp 1110 89
all 1111
imp 1112 89
* 132 5
+ 1114 1
= 1115 369
imp 1116 89
imp 1113 1117
imp 1118 89
= 117 5
= 17 1
imp 1121 89
imp 1120 1122
imp 1123 89
imp 1119 1124
imp 1109 1125
all 1126
all 1127
all 1128
all 1129
all 1130
all 1131
= 1 117
imp 1066 1133
+ 243 5
= 1135 132
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 428 1140
imp 1141 89
imp 498 1142
imp 1143 89
imp 1134 1144
imp 1145 89
imp 1146 1056
imp 1084 1147
imp 498 1148
all 1149
all 1150
all 1151
all 1152
imp 1146 1053
imp 1084 1154
all 1155
all 1156
all 1157
all 1158
= 1 17
imp 1067 1160
+ 70 5
= 1162 117
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 384 1167
imp 1168 89
imp 230 1169
imp 1170 89
imp 1161 1171
imp 1172 89
+ 132 153
= 1174 723
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1173 1181
all 1182
all 1183
all 1184
= 8 0
imp 1186 89
all 1187
imp 1188 89
imp 1189 196
all 1190
= 243 18
imp 1192 89
all 1193
imp 1194 89
= 243 5
imp 1196 89
all 1197
imp 1198 89
imp 1195 1199
imp 247 1200
all 1201
all 1202
all 1203
imp 1195 247
imp 1199 1205
all 1206
all 1207
all 1208
+ 0 243
= 722 1210
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
= 70 5
imp 1218 89
all 1219
imp 1220 89
imp 1217 1221
all 1222
all 1223
+ 117 1114
* 132 1
+ 17 1226
= 1225 1227
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
+ 17 1114
+ 117 1226
= 1235 1236
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1234 1243
all 1244
all 1245
all 1246
imp 1221 1217
all 1248
all 1249
imp 247 1199
imp 1199 247
imp 1252 89
imp 1251 1253
imp 1254 89
imp 1234 1255
all 1256
all 1257
all 1258
imp 1259 89
imp 1185 1260
imp 1261 89
imp 1262 89
imp 1051 1263
imp 1264 89
hyp
mp 721 1266 1266
mp 1051 1266 1266
mp 1185 1266 1266
mp 1259 1269 1266
intro 1270
mp 1262 1268 1271
intro 1272
mp 1265 1267 1273
intro 1274
intro 1275
+ 0 1226
= 1235 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
+ 17 733
+ 0 735
= 1285 1286
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
= 1226 5
imp 1294 89
all 1295
imp 1296 89
imp 1293 1297
spec 1223 17 1266
spec 1298 1 1299
= 1225 1277
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
+ 132 735
= 744 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 759 752
imp 1315 1316
+ 132 797
+ 117 799
= 1318 1319
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
= 1318 809
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 816 1333
imp 1326 1334
all 1335
* 524 5
+ 132 1337
* 524 1
+ 117 1339
= 1338 1340
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
+ 117 1337
+ 17 1339
= 1348 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
= 1338 1349
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 1356 1363
imp 1347 1364
all 1365
all 1366
spec 764 17 1266
spec 1367 1 1368
spec 1336 5 1369
spec 1317 0 1370
= 1285 1308
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 759 1378
+ 17 797
= 1380 1319
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 816 1387
all 1388
spec 1246 17 1266
spec 1389 5 1390
spec 1379 1 1391
mp 1234 1392 1266
mp 1243 1371 1393
imp 1297 1293
spec 1249 17 1266
spec 1395 5 1396
mp 247 1397 1266
mp 1307 1394 1398
mp 1284 1300 1399
intro 1400
mp 1251 1266 1401
spec 1298 5 1299
= 798 1319
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
= 798 809
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 816 1417
imp 1410 1418
all 1419
spec 1367 5 1368
spec 1420 1 1421
spec 761 0 1422
mp 1234 1423 1266
spec 1395 1 1396
mp 1199 1425 1266
mp 1284 1424 1426
mp 1307 1403 1427
intro 1428
mp 1252 1402 1429
intro 1430
intro 1431
gen 1432
gen 1433
gen 1434
mp 1259 1276 1435
intro 1436
* 117 0
+ 17 1438
= 1439 1210
imp 1440 89
all 1441
imp 1442 89
spec 1305 0 1266
* 17 0
+ 5 1445
+ 0 70
= 1446 1447
spec 1441 1 1266
= 1439 1
= 153 1
* 1 17
+ 0 153
= 1 1453
= 1453 1
+ 0 1452
spec 3 1452 1266
= 1453 2
* 1 117
= 243 1459
spec 66 17 1266
spec 1460 1 1461
refl 1447
law 1463
subst 1458 70 1452 1462 1464
subst 1455 1456 1452 1457 1465
subst 1454 1447 1452 1466 1464
subst 1451 1452 1447 1467 1462
= 1 153
refl 70
law 1470
subst 1469 70 5 1266 1471
subst 1121 70 1447 1468 1472
+ 5 0
add0 5
law 1475
= 1439 25
mul0 17
law 1478
refl 1446
law 1480
subst 1477 1445 0 1479 1481
subst 1450 1474 5 1476 1482
subst 1450 5 1447 1473 1483
mp 1448 1449 1484
intro 1485
mp 1443 1444 1486
intro 1487
mp 1307 1266 1488
intro 1489
gen 1490
mp 1220 1266 1491
intro 1492
dne 1493
intro 1494
gen 1495
gen 1496
mp 1250 1437 1497
intro 1498
+ 369 799
= 1318 1500
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
spec 1505 1 1266
= 1227 1225
spec 1310 5 1266
* 369 17
+ 132 1511
= 1 1512
refl 1225
law 1514
subst 1513 1225 1227 1266 1515
mp 1509 1510 1516
intro 1517
mp 1312 1508 1518
intro 1519
mp 1507 1266 1520
intro 1521
gen 1522
mp 1230 1266 1523
intro 1524
dne 1525
mp 1315 1266 1526
intro 1527
gen 1528
mp 1233 1266 1529
intro 1530
dne 1531
intro 1532
gen 1533
gen 1534
gen 1535
mp 1247 1499 1536
intro 1537
= 1226 117
imp 1539 89
all 1540
imp 1541 89
+ 117 151
= 1226 1543
imp 1544 89
all 1545
imp 1546 89
= 1226 151
imp 1548 89
all 1549
imp 1550 89
= 735 5
imp 1552 89
all 1553
imp 1554 89
+ 132 5
= 735 1556
imp 1557 89
all 1558
imp 1559 89
= 735 132
imp 1561 89
all 1562
imp 1563 89
imp 1560 1564
imp 1555 1565
= 799 5
imp 1567 89
all 1568
imp 1569 89
= 799 18
imp 1571 89
all 1572
imp 1573 89
= 799 17
imp 1575 89
all 1576
imp 1577 89
imp 1574 1578
imp 1570 1579
all 1580
spec 1208 117 1266
spec 1581 17 1582
spec 1566 153 1583
= 153 153
spec 1549 5 1266
refl 153
law 1587
mp 1585 1586 1588
intro 1589
mp 1551 1584 1590
= 243 722
spec 1545 1 1266
= 1114 1
= 1 1543
refl 722
law 1596
subst 1595 722 1210 1266 1597
+ 0 1114
= 1 1599
= 1599 1
+ 0 1459
spec 3 1459 1266
= 1599 2
* 1 132
= 1226 1605
spec 66 117 1266
spec 1606 1 1607
refl 1210
law 1609
subst 1604 243 1459 1608 1610
subst 1601 1602 1459 1603 1611
subst 1600 1210 1459 1612 1610
subst 1594 1459 1210 1613 1608
subst 1594 1210 722 1598 1614
mp 1592 1593 1615
intro 1616
mp 1547 1591 1617
mp 1542 1266 1618
intro 1619
gen 1620
mp 1213 1266 1621
intro 1622
dne 1623
mp 247 1266 1624
intro 1625
gen 1626
mp 1216 1266 1627
intro 1628
dne 1629
intro 1630
gen 1631
gen 1632
mp 1224 1538 1633
intro 1634
+ 5 17
= 243 1636
imp 1637 89
all 1638
imp 1639 89
= 1226 17
imp 1641 89
all 1642
imp 1643 89
= 1226 18
imp 1645 89
all 1646
imp 1647 89
imp 1648 1297
imp 1644 1649
= 735 17
imp 1651 89
all 1652
imp 1653 89
= 735 18
imp 1655 89
all 1656
imp 1657 89
imp 1658 1555
imp 1654 1659
all 1660
spec 1203 17 1266
spec 1661 1 1662
spec 1650 5 1663
mp 1199 1664 1266
= 25 42
spec 15 5 1266
spec 1666 1 1667
subst 1297 8 13 1668 1266
mp 1640 1665 1669
intro 1670
intro 1671
gen 1672
gen 1673
gen 1674
mp 1209 1635 1675
intro 1676
= 1226 767
imp 1678 89
all 1679
= 735 117
imp 1681 89
all 1682
imp 1683 89
+ 132 117
+ 1685 1
= 1686 132
imp 1687 89
all 1688
imp 1689 89
refl 17
law 1691
subst 1133 17 0 1266 1692
spec 92 132 1266
subst 1570 0 17 1693 1694
intro 1695
= 118 0
imp 1697 89
all 1698
imp 1699 89
spec 1190 17 1266
+ 117 132
+ 1702 1
+ 0 132
= 1703 1704
imp 1705 89
all 1706
imp 1707 89
+ 1556 1
+ 0 5
= 1709 1710
imp 1711 89
all 1712
imp 1713 89
= 133 0
imp 1715 89
all 1716
imp 1717 89
imp 1714 1718
+ 480 1
= 1720 18
imp 1721 89
all 1722
imp 1723 89
+ 369 1
= 1725 17
imp 1726 89
all 1727
imp 1728 89
imp 1724 1729
all 1730
spec 171 17 1266
spec 1731 0 1732
spec 1719 117 1733
= 1686 1704
imp 1735 89
all 1736
imp 1737 89
= 1703 1685
imp 1739 89
all 1740
imp 1741 89
+ 132 369
+ 1743 1
+ 369 132
= 1744 1745
imp 1746 89
all 1747
imp 1748 89
+ 1745 1
= 1750 5
imp 1751 89
all 1752
imp 1753 89
= 1744 5
imp 1755 89
all 1756
imp 1757 89
imp 1754 1758
imp 1749 1759
+ 0 117
+ 369 517
+ 1762 1
= 1763 17
imp 1764 89
all 1765
imp 1766 89
= 1763 5
imp 1768 89
all 1769
imp 1770 89
imp 113 1771
imp 1767 1772
all 1773
spec 130 783 1266
spec 1774 767 1775
spec 1760 1761 1776
= 783 767
= 1702 1
imp 1779 1758
spec 115 783 1266
spec 1780 767 1781
= 1 1685
+ 1 132
= 133 1784
spec 15 117 1266
spec 1785 17 1786
refl 767
law 1788
subst 1783 767 783 1787 1789
mp 1778 1782 1790
mp 1742 1777 1791
= 133 1704
imp 1793 89
all 1794
imp 1795 89
= 1750 369
imp 1797 89
all 1798
imp 1799 89
= 1725 5
imp 1801 89
all 1802
imp 1803 89
imp 1804 1754
imp 1800 1805
+ 517 369
+ 1807 1
= 1808 17
imp 1809 89
all 1810
imp 1811 89
= 1808 5
imp 1813 89
all 1814
imp 1815 89
imp 113 1816
imp 1812 1817
all 1818
spec 130 767 1266
spec 1819 117 1820
spec 1806 1761 1821
mp 1690 1822 1266
= 117 1761
= 132 1
imp 1825 1804
spec 115 117 1266
spec 1826 1761 1827
= 1 1704
spec 3 117 1266
refl 1761
law 1831
subst 1829 1761 117 1830 1832
mp 1824 1828 1833
mp 1796 1823 1834
mp 1738 1792 1835
mp 1708 1734 1836
mp 1700 1701 1837
mp 1066 1696 1838
intro 1839
+ 733 1
= 1841 132
imp 1842 89
all 1843
imp 1844 89
= 1686 733
imp 1846 89
all 1847
imp 1848 89
* 517 17
= 1750 1850
imp 1851 89
all 1852
imp 1853 89
+ 1850 1
= 1855 5
imp 1856 89
all 1857
imp 1858 89
imp 1859 1754
imp 1854 1860
spec 1819 1226 1820
spec 1861 117 1862
= 767 1226
= 1685 1
imp 1865 1754
spec 115 767 1266
spec 1866 1226 1867
= 1 733
refl 1226
law 1870
subst 1869 1226 767 1266 1871
mp 1864 1868 1872
mp 1849 1863 1873
+ 1511 1
= 1875 132
imp 1876 89
all 1877
imp 1878 89
= 1841 1511
imp 1880 89
all 1881
imp 1882 89
* 517 117
= 1855 1884
imp 1885 89
all 1886
imp 1887 89
+ 1884 1
= 1889 5
imp 1890 89
all 1891
imp 1892 89
imp 1893 1859
imp 1888 1894
* 524 117
+ 1896 1
= 1897 17
imp 1898 89
all 1899
imp 1900 89
= 1897 5
imp 1902 89
all 1903
imp 1904 89
imp 113 1905
imp 1901 1906
all 1907
spec 130 1226 1266
spec 1908 1114 1909
spec 1895 117 1910
= 1725 369
imp 1912 89
all 1913
imp 1914 89
+ 517 1
= 1916 517
imp 1917 89
all 1918
imp 1919 89
= 1855 797
imp 1921 89
all 1922
imp 1923 89
imp 113 1924
imp 1920 1925
+ 524 1
= 1927 524
imp 1928 89
all 1929
imp 1930 89
* 524 17
+ 1932 1
= 1933 1337
imp 1934 89
all 1935
imp 1936 89
imp 113 1937
imp 1931 1938
all 1939
+ 695 1
= 1941 117
imp 1942 89
all 1943
imp 1944 89
* 695 17
+ 1946 1
= 1947 153
imp 1948 89
all 1949
imp 1950 89
imp 113 1951
imp 1945 1952
all 1953
all 1954
spec 162 132 1266
spec 1955 132 1956
spec 1940 1 1957
spec 1926 5 1958
spec 97 132 1266
mp 1915 1959 1960
imp 277 269
spec 211 5 1266
spec 1962 1 1963
mp 205 1964 1266
mp 209 1961 1965
mp 1883 1911 1966
= 1114 117
= 1511 1
imp 1969 1893
spec 115 1114 1266
spec 1970 117 1971
mp 1968 1972 1266
mp 1879 1967 1973
mp 1845 1874 1974
mp 1690 1840 1975
mp 1684 1266 1976
intro 1977
= 799 132
imp 1979 89
all 1980
imp 1981 89
spec 1980 1 1266
= 1308 1685
+ 1 797
= 1985 1784
= 797 132
imp 1986 1987
+ 1 1932
= 1989 13
= 1932 5
imp 1990 1991
all 1992
spec 46 735 1266
spec 1993 117 1994
spec 1988 132 1995
= 798 1
+ 1511 735
+ 1884 797
= 1999 1
* 369 25
* 517 140
= 2002 1
= 2002 799
refl 2001
law 2005
subst 2004 25 5 1266 2006
subst 2003 733 1685 1266 2007
= 1 2002
* 517 118
+ 1884 799
= 2010 2011
* 524 8
+ 1337 1339
= 2013 2014
all 2015
spec 74 369 1266
spec 2016 17 2017
spec 2012 1 2018
subst 2009 2001 1998 2019 2006
subst 2000 2001 1685 2008 2020
= 798 1985
= 1 1884
refl 1511
law 2024
subst 2023 1511 132 1266 2025
refl 1308
law 2027
subst 2022 132 1511 2026 2028
subst 1997 1998 1685 2021 2029
mp 1984 1996 2030
mp 1681 1983 2031
intro 2032
mp 1982 1266 2033
intro 2034
gen 2035
mp 112 1266 2036
intro 2037
dne 2038
mp 1684 1266 2039
intro 2040
mp 205 1978 2041
intro 2042
dne 2043
mp 1684 1266 2044
intro 2045
gen 2046
mp 1680 1266 2047
intro 2048
dne 2049
mp 1644 1266 2050
intro 2051
gen 2052
mp 246 1266 2053
intro 2054
dne 2055
intro 2056
intro 2057
gen 2058
gen 2059
gen 2060
mp 1204 1677 2061
intro 2062
spec 219 1 1266
spec 218 0 2064
mp 1189 2065 1266
spec 102 1 1266
mp 102 2066 2067
intro 2068
gen 2069
mp 1191 2063 2070
intro 2071
imp 1066 196
+ 153 1
= 2074 132
imp 2075 89
imp 1072 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 498 2081
imp 2082 89
imp 2073 2083
imp 2084 89
imp 2085 89
all 2086
= 1052 369
imp 2088 89
imp 428 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 230 2094
imp 2095 89
imp 1090 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
spec 1098 17 1266
spec 2101 5 2102
+ 369 1114
= 2104 1236
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
+ 132 1438
= 2112 723
imp 2113 89
all 2114
imp 2115 89
spec 2109 0 1266
+ 117 1445
+ 5 70
= 2118 2119
spec 2114 1 1266
= 2112 1
+ 153 17
= 2123 1
+ 1452 5
= 1 722
= 722 1
+ 5 1452
spec 1666 1452 1667
= 722 25
refl 2119
law 2131
subst 2130 70 1452 1462 2132
subst 2127 2128 2125 2129 2133
subst 2126 2119 2125 2134 2132
= 2123 42
refl 1162
law 2137
subst 2136 70 1452 1462 2138
subst 2124 2125 2119 2135 2139
= 1 2123
= 5 117
imp 1066 2142
= 174 117
imp 2144 89
all 2145
imp 2146 89
+ 243 17
= 2148 132
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 2147 2153
imp 2154 89
imp 498 2155
imp 2156 89
imp 2143 2157
imp 2158 89
= 117 0
imp 2160 1067
= 152 369
imp 2162 89
imp 1113 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 364 2168
imp 2169 89
imp 2161 2170
imp 2171 89
= 1 132
imp 2160 2173
+ 1226 5
= 2175 369
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 1072 2180
imp 2181 89
imp 364 2182
imp 2183 89
imp 2174 2184
imp 2185 89
imp 2186 2075
imp 2172 2187
= 132 0
imp 2189 1067
= 221 369
imp 2191 89
all 2192
imp 2193 89
= 7 517
imp 2195 89
all 2196
imp 2197 89
= 1875 517
imp 2199 89
imp 2198 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2194 2205
imp 2206 89
imp 2190 2207
imp 2208 89
= 1 369
imp 2189 2210
+ 735 5
= 2212 517
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 1113 2217
imp 2218 89
imp 2194 2219
imp 2220 89
imp 2211 2221
imp 2222 89
imp 2223 1116
imp 2209 2224
all 2225
= 1073 524
imp 2227 89
imp 1072 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 498 2233
imp 2234 89
imp 1068 2235
imp 2236 89
= 1 517
imp 1066 2238
= 1135 524
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
imp 428 2244
imp 2245 89
imp 498 2246
imp 2247 89
imp 2239 2248
imp 2249 89
= 1052 517
imp 2250 2251
imp 2237 2252
all 2253
all 2254
spec 1158 117 1266
spec 2255 17 2256
spec 2226 1 2257
spec 2188 5 2258
mp 2085 2259 1266
mp 2159 2260 1266
subst 2141 1162 117 2261 2138
subst 1825 1162 2119 2140 2262
+ 117 0
add0 117
law 2265
= 2112 133
refl 2118
law 2268
subst 2267 1445 0 1479 2269
subst 2122 2264 117 2266 2270
subst 2122 117 2119 2263 2271
mp 2120 2121 2272
intro 2273
mp 2116 2117 2274
intro 2275
mp 2111 1266 2276
intro 2277
gen 2278
mp 2087 2103 2279
intro 2280
dne 2281
intro 2282
gen 2283
gen 2284
gen 2285
mp 1185 2072 2286
intro 2287
imp 1066 89
imp 2160 1066
+ 1104 1
= 2291 369
imp 2292 89
imp 1113 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 364 2298
imp 2299 89
imp 2290 2300
imp 2301 89
imp 2186 1077
imp 2302 2303
imp 364 2304
imp 2223 1119
imp 2209 2306
imp 2194 2307
all 2308
imp 2251 89
imp 428 2310
imp 2311 89
imp 2250 2312
imp 2237 2313
imp 498 2314
all 2315
all 2316
spec 1152 117 1266
spec 2317 17 2318
spec 2309 5 2319
spec 2305 1 2320
= 0 17
imp 2322 89
= 2 117
imp 2324 89
all 2325
imp 2326 89
= 0 1
imp 2328 89
imp 2329 234
imp 102 2330
spec 215 0 1266
spec 2331 17 2332
spec 102 17 1266
mp 2327 2333 2334
refl 0
law 2336
subst 196 0 17 1266 2337
mp 1066 1266 2338
intro 2339
mp 2323 2335 2340
mp 498 2321 2341
mp 1084 2342 1266
mp 1146 2343 1266
mp 1053 1266 1266
intro 2345
intro 2346
mp 1055 2344 2347
intro 2348
dne 2349
mp 1053 1266 2350
intro 2351
= 450 1
mp 1134 1266 1266
intro 2354
intro 2355
mp 1145 1266 2356
intro 2357
dne 2358
mp 1066 2359 1266
spec 3 1 1266
= 450 13
= 353 1
* 0 5
spec 49 5 1266
= 353 1452
refl 69
law 2367
subst 2366 17 0 1266 2368
subst 2363 2364 0 2365 2369
refl 1052
law 2371
subst 2362 69 0 2370 2372
subst 2353 2 1 2361 2373
subst 2353 1 117 2360 2374
mp 1053 1266 2375
intro 2376
mp 2289 2352 2377
intro 2378
dne 2379
intro 2380
intro 2381
gen 2382
gen 2383
gen 2384
gen 2385
mp 1159 2288 2386
intro 2387
mp 1081 1266 1266
intro 2389
intro 2390
mp 1083 1266 2391
intro 2392
dne 2393
mp 498 2394 1266
= 174 132
imp 2396 89
all 2397
imp 2398 89
= 450 132
imp 2400 89
imp 2399 2401
imp 2402 89
+ 1226 17
= 2404 369
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 2399 2409
imp 2410 89
imp 1103 2406
imp 2412 89
* 369 132
+ 2414 1
= 2415 517
imp 2416 89
imp 2198 2417
imp 2418 89
= 117 1
= 5 17
imp 2421 89
imp 2420 2422
+ 1104 5
= 2424 369
imp 2425 89
imp 516 2426
imp 2427 89
+ 2414 17
= 2429 517
imp 2430 89
imp 943 2431
imp 2432 89
= 1841 517
imp 2434 89
imp 2198 2435
imp 2436 89
= 132 5
imp 2438 1122
imp 2439 89
imp 2437 2440
imp 2433 2441
= 567 524
imp 2443 89
all 2444
imp 2445 89
* 517 369
+ 2447 117
= 2448 524
imp 2449 89
imp 2446 2450
imp 2451 89
= 7 524
imp 2453 89
all 2454
imp 2455 89
+ 797 1
= 2457 524
imp 2458 89
imp 2456 2459
imp 2460 89
= 369 5
imp 2420 89
imp 2462 2463
imp 2464 89
imp 2461 2465
imp 2452 2466
all 2467
= 670 695
imp 2469 89
all 2470
imp 2471 89
* 524 517
+ 2473 17
= 2474 695
imp 2475 89
imp 2472 2476
imp 2477 89
= 7 695
imp 2479 89
all 2480
imp 2481 89
+ 1337 1
= 2483 695
imp 2484 89
imp 2482 2485
imp 2486 89
= 517 5
imp 2488 1122
imp 2489 89
imp 2487 2490
imp 2478 2491
all 2492
all 2493
= 670 882
imp 2495 89
all 2496
imp 2497 89
* 695 117
+ 2499 17
= 2500 882
imp 2501 89
imp 2498 2502
imp 2503 89
= 7 882
imp 2505 89
all 2506
imp 2507 89
* 695 5
+ 2509 1
= 2510 882
imp 2511 89
imp 2508 2512
imp 2513 89
imp 2514 1124
imp 2504 2515
all 2516
all 2517
all 2518
= 1105 885
imp 2520 89
imp 1103 2521
imp 2522 89
= 1115 885
imp 2524 89
imp 1113 2525
imp 2526 89
imp 2527 1124
imp 2523 2528
all 2529
all 2530
all 2531
all 2532
spec 1131 369 1266
spec 2533 132 2534
spec 2519 117 2535
spec 2494 5 2536
spec 2468 1 2537
spec 2442 17 2538
mp 2428 2539 1266
mp 2413 2540 1266
mp 2421 1266 1266
intro 2542
intro 2543
mp 2423 2541 2544
intro 2545
dne 2546
subst 2419 5 17 2547 1266
intro 2548
mp 1103 1266 1266
mp 2405 2550 1266
intro 2551
mp 2413 2549 2552
mp 1109 1266 2553
intro 2554
gen 2555
mp 2407 1266 2556
intro 2557
dne 2558
intro 2559
mp 2408 1266 1266
intro 2561
intro 2562
mp 2410 1266 2563
intro 2564
dne 2565
mp 2408 2560 2566
intro 2567
mp 2399 1266 1266
intro 2569
intro 2570
mp 2410 1266 2571
intro 2572
dne 2573
mp 2399 2568 2574
intro 2575
= 5 132
imp 2160 2577
imp 364 2411
imp 2579 89
imp 2578 2580
mp 2579 1266 1266
intro 2582
intro 2583
mp 2581 1266 2584
intro 2585
dne 2586
mp 364 2587 1266
mp 2411 2576 2588
intro 2589
mp 1074 1266 1266
intro 2591
intro 2592
mp 1076 1266 2593
intro 2594
dne 2595
mp 1074 2590 2596
intro 2597
mp 1072 1266 1266
intro 2599
intro 2600
mp 1076 1266 2601
intro 2602
dne 2603
mp 1072 2598 2604
intro 2605
mp 1077 2606 1266
mp 2403 1266 2607
intro 2608
gen 2609
mp 1079 2395 2610
intro 2611
dne 2612
intro 2613
intro 2614
intro 2615
gen 2616
gen 2617
gen 2618
gen 2619
mp 1153 2388 2620
intro 2621
= 369 198
imp 2623 89
all 2624
spec 342 132 1266
= 221 288
imp 2627 89
all 2628
imp 2629 89
= 221 566
imp 2631 89
all 2632
imp 2633 89
= 567 5
imp 2635 89
all 2636
imp 2637 89
imp 2638 234
imp 2634 2639
imp 113 234
imp 230 2641
all 2642
spec 130 51 1266
spec 2643 173 2644
spec 2640 132 2645
imp 102 225
spec 180 0 1266
spec 2647 17 2648
mp 2327 2649 2334
mp 2630 2646 2650
intro 2550
intro 2652
mp 1108 1266 2653
intro 2654
dne 2655
mp 1103 2651 2656
mp 2194 2626 2657
= 132 17
imp 1120 89
imp 2659 2660
imp 2661 89
= 567 6
imp 2663 89
all 2664
imp 2665 89
* 198 132
+ 2667 117
= 2668 517
imp 2669 89
imp 2666 2670
imp 2671 89
* 198 17
+ 2673 5
= 2674 517
imp 2675 89
imp 178 2676
imp 2677 89
= 118 369
imp 2679 89
all 2680
imp 2681 89
= 1725 117
imp 2683 89
all 2684
imp 2685 89
= 1916 5
imp 2687 89
all 2688
imp 2689 89
= 8 517
imp 2691 89
all 2692
imp 2693 89
= 369 1
imp 2694 2695
imp 2690 2696
spec 219 132 1266
spec 2697 17 2698
= 670 173
imp 2700 89
all 2701
imp 2702 89
* 6 117
+ 2704 17
= 2705 524
+ 58 132
= 2707 524
imp 2708 368
imp 2706 2709
imp 2703 2710
= 567 288
imp 2712 89
all 2713
imp 2714 89
* 173 5
+ 2716 117
= 2717 695
* 173 1
+ 2719 369
= 2720 695
imp 2721 209
imp 2718 2722
imp 2715 2723
all 2724
+ 568 1
= 2726 566
imp 2727 89
all 2728
imp 2729 89
* 288 5
+ 2731 132
= 2732 882
= 592 882
imp 2734 209
imp 2733 2735
imp 2730 2736
all 2737
all 2738
= 574 885
= 577 885
imp 2741 209
imp 2740 2742
imp 572 2743
all 2744
all 2745
all 2746
= 574 881
= 577 881
imp 2749 209
imp 2748 2750
imp 572 2751
all 2752
all 2753
all 2754
all 2755
spec 586 517 1266
spec 2756 1 2757
spec 2747 5 2758
spec 2739 117 2759
spec 2725 17 2760
spec 2711 132 2761
mp 178 2762 1266
mp 2675 2763 1266
mp 2669 2764 1266
mp 2686 2699 2765
= 2726 173
imp 2767 89
all 2768
imp 2769 89
* 6 369
+ 2771 132
= 2772 524
+ 58 17
= 2774 524
imp 2775 2694
imp 2773 2776
imp 2770 2777
s 517
+ 2779 1
= 2780 288
imp 2781 89
all 2782
imp 2783 89
+ 2716 369
= 2785 695
+ 2719 117
= 2787 695
imp 2788 209
imp 2786 2789
imp 2784 2790
all 2791
s 524
+ 2793 1
= 2794 566
imp 2795 89
all 2796
imp 2797 89
+ 2731 517
= 2799 882
imp 2800 2735
imp 2798 2801
all 2802
all 2803
spec 2747 117 2758
spec 2804 5 2805
spec 2792 132 2806
spec 2778 17 2807
mp 2666 2808 1266
mp 2669 2809 1266
mp 2675 2810 1266
mp 2682 2766 2811
mp 2659 1266 2812
+ 2667 5
= 2668 2814
= 1784 42
imp 2816 2659
+ 1 369
= 2818 13
imp 2819 2462
all 2820
spec 46 117 1266
spec 2821 5 2822
spec 2817 2667 2823
= 2772 1
= 524 1
= 2705 2774
refl 132
law 2828
subst 2210 132 17 2812 2829
refl 2674
law 2831
subst 2827 17 132 2830 2832
= 1 2705
subst 2834 2674 517 1266 2832
subst 2826 2674 2814 2833 2835
subst 2825 517 2814 2836 1266
mp 2815 2824 2837
mp 1120 2813 2838
intro 2839
intro 2840
mp 2675 1266 1266
intro 2842
intro 2843
mp 2677 1266 2844
intro 2845
dne 2846
mp 2675 2841 2847
intro 2848
mp 178 1266 1266
intro 2850
intro 2851
mp 2677 1266 2852
intro 2853
dne 2854
mp 178 2849 2855
intro 2856
= 670 5
imp 2858 89
all 2859
imp 2860 89
+ 1459 17
= 2862 524
imp 2863 89
imp 2861 2864
imp 2865 89
subst 2866 369 198 1266 1266
mp 2678 2857 2867
intro 2868
mp 2669 1266 1266
intro 2870
intro 2871
mp 2671 1266 2872
intro 2873
dne 2874
mp 2669 2869 2875
intro 2876
mp 2666 1266 1266
intro 2878
intro 2879
mp 2671 1266 2880
intro 2881
dne 2882
mp 2666 2877 2883
intro 2884
= 2726 5
imp 2886 89
all 2887
imp 2888 89
* 1 369
+ 2890 132
= 2891 524
imp 2892 89
imp 2889 2893
imp 2894 89
subst 2895 369 198 1266 1266
mp 2672 2885 2896
mp 2662 1266 2897
intro 2898
gen 2899
mp 2625 2658 2900
intro 2901
dne 2902
intro 2903
intro 2904
gen 2905
gen 2906
gen 2907
gen 2908
gen 2909
gen 2910
mp 1132 2622 2911
intro 2912
= 1052 132
imp 2914 89
imp 428 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 234 2923
spec 1064 5 1266
spec 2924 1 2925
spec 2331 1 2332
mp 102 2927 2067
subst 196 0 1 1266 2337
mp 196 1266 2929
intro 2930
mp 2329 2928 2931
mp 234 2926 2932
imp 2087 89
imp 2160 196
imp 1119 89
all 2936
imp 2937 89
imp 364 2938
imp 2939 89
imp 2935 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
spec 2943 5 1266
imp 1077 2302
imp 1119 2209
all 2948
imp 2312 2237
all 2950
all 2951
spec 1088 117 1266
spec 2952 17 2953
spec 2949 5 2954
spec 2947 1 2955
mp 1056 2956 1266
mp 1084 2946 2957
intro 2958
mp 2945 1266 2959
intro 2960
gen 2961
mp 1058 1266 2962
intro 2963
dne 2964
mp 2934 1266 2965
intro 2966
gen 2967
mp 1061 2933 2968
intro 2969
dne 2970
mp 1097 1266 2971
intro 2972
= 0 0
imp 196 2974
* 5 0
+ 2976 1
= 2977 17
imp 2978 89
imp 384 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 234 2984
imp 2985 89
imp 2975 2986
imp 2987 89
spec 1095 0 1266
intro 2337
mp 2975 1266 2990
imp 234 2329
spec 194 0 1266
spec 2992 1 2993
mp 234 2994 1266
= 1 5
refl 1
law 2997
subst 2996 1 0 1266 2998
mp 2328 2995 2999
intro 3000
dne 3001
intro 3002
mp 2985 2991 3003
intro 3004
mp 2988 2989 3005
intro 3006
mp 1097 1266 3007
intro 3008
mp 197 2973 3009
intro 3010
dne 3011
gen 3012
gen 3013
mp 1099 2913 3014
intro 3015
spec 2992 17 2993
= 221 173
imp 3018 89
all 3019
imp 3020 89
imp 191 234
imp 3021 3022
spec 2643 198 2644
spec 3023 17 3024
spec 2647 1 2648
mp 102 3026 2067
mp 225 3025 3027
mp 428 1266 1266
intro 3029
intro 3030
mp 1055 1266 3031
intro 3032
dne 3033
mp 428 3028 3034
mp 498 3017 3035
mp 2322 3036 1693
intro 3037
dne 3038
intro 3039
mp 1068 1266 3040
spec 1078 1 1266
mp 1056 3042 1266
intro 3043
intro 3044
mp 1081 3041 3045
intro 3046
intro 3047
gen 3048
gen 3049
gen 3050
gen 3051
mp 1089 3016 3052
intro 3053
spec 342 1 1266
mp 234 3055 1266
imp 2081 89
all 3057
imp 3058 89
imp 2094 89
all 3060
imp 3061 89
refl 5
law 3063
subst 1160 5 198 1266 3064
= 7 173
imp 3066 89
all 3067
imp 3068 89
+ 2719 5
= 3070 132
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 3069 3075
imp 3076 89
imp 3077 89
all 3078
spec 305 1 1266
spec 304 17 3080
= 7 566
imp 3082 89
all 3083
imp 3084 89
+ 2731 1
= 3086 369
imp 3087 89
imp 3085 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
= 7 568
imp 3097 89
all 3098
imp 3099 89
+ 573 1
= 3101 517
imp 3102 89
imp 3100 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
spec 3109 1 1266
imp 591 3072
imp 3113 89
spec 3091 5 1266
mp 591 1266 1266
mp 3071 3116 1266
intro 3117
mp 3114 3115 3118
intro 3119
mp 3093 3112 3120
intro 3121
mp 3111 1266 3122
intro 3123
gen 3124
mp 3073 1266 3125
intro 3126
dne 3127
intro 3128
mp 3074 1266 1266
intro 3130
intro 3131
mp 3076 1266 3132
intro 3133
dne 3134
mp 3074 3129 3135
intro 3136
mp 3069 1266 1266
intro 3138
intro 3139
mp 3076 1266 3140
intro 3141
dne 3142
mp 3069 3137 3143
intro 3144
mp 3077 3145 1266
mp 3096 1266 3146
intro 3147
gen 3148
mp 3079 3081 3149
intro 3150
dne 3151
subst 3062 198 5 3065 3152
mp 3059 1266 3153
intro 3154
gen 3155
mp 201 3056 3156
intro 3157
dne 3158
intro 3159
gen 3160
gen 3161
mp 1065 3054 3162
intro 3163
v n12
* 3165 5
+ 117 3166
* 3165 1
+ 17 3168
= 3167 3169
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 973 3176
imp 958 3177
all 3178
all 3179
imp 368 3180
all 3181
* 566 524
s 3183
= 670 3184
imp 3185 89
all 3186
imp 3187 89
* 1 3184
+ 3189 117
= 695 3190
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 3188 3195
imp 3196 89
* 566 369
s 3198
= 7 3199
imp 3200 89
all 3201
imp 3202 89
* 1 3199
+ 3204 5
= 517 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3203 3210
imp 3211 89
* 885 5
+ 132 3213
* 885 1
+ 17 3215
= 3214 3216
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3212 3223
imp 3197 3224
* 568 695
s 3226
= 174 3227
imp 3228 89
all 3229
imp 3230 89
* 1 3227
+ 3232 17
= 882 3233
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
imp 3231 3238
imp 3239 89
* 568 517
s 3241
= 7 3242
imp 3243 89
all 3244
imp 3245 89
* 1 3242
+ 3247 5
= 524 3248
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 3246 3253
imp 3254 89
* 881 5
+ 117 3256
* 881 1
+ 17 3258
= 3257 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3255 3266
imp 3240 3267
all 3268
= 118 117
imp 3270 89
all 3271
imp 3272 89
spec 3181 17 1266
spec 97 17 1266
mp 3273 3274 3275
spec 3269 5 3276
spec 3225 1 3277
mp 939 3278 1266
mp 629 3279 1266
intro 3280
s 288
* 3282 882
s 3283
= 174 3284
imp 3285 89
all 3286
imp 3287 89
* 1 3284
+ 3289 17
= 885 3290
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
imp 3288 3295
imp 3296 89
* 3282 524
s 3298
= 7 3299
imp 3300 89
all 3301
imp 3302 89
* 1 3299
+ 3304 5
= 695 3305
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
imp 3303 3310
imp 3311 89
imp 3312 3176
imp 3297 3313
all 3314
all 3315
imp 1072 3316
imp 3181 3317
all 3318
* 51 695
s 3320
= 174 3321
imp 3322 89
all 3323
imp 3324 89
* 1 3321
+ 3326 17
= 882 3327
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
imp 3325 3332
imp 3333 89
= 7 896
imp 3335 89
all 3336
imp 3337 89
+ 901 5
= 524 3339
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
imp 3338 3344
imp 3345 89
imp 3346 3266
imp 3334 3347
all 3348
all 3349
imp 2327 3350
ind 3181
+ 132 3166
= 3353 3169
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
* 51 524
s 3361
= 174 3362
imp 3363 89
all 3364
imp 3365 89
* 1 3362
+ 3367 17
= 695 3368
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 3366 3373
imp 3374 89
= 7 3362
imp 3376 89
all 3377
imp 3378 89
+ 3367 5
= 695 3380
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
imp 3379 3385
imp 3386 89
imp 3387 109
imp 3375 3388
= 7 3321
imp 3390 89
all 3391
imp 3392 89
+ 3326 5
= 882 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 3393 3399
imp 3400 89
imp 3401 109
imp 3334 3402
all 3403
= 7 945
imp 3405 89
all 3406
imp 3407 89
+ 950 5
= 885 3409
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
imp 3408 3414
imp 3415 89
imp 3416 109
imp 958 3417
all 3418
all 3419
= 881 467
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 465 3425
imp 3426 89
= 881 622
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 621 3432
imp 3433 89
imp 3434 109
imp 3427 3435
all 3436
all 3437
all 3438
spec 635 517 1266
spec 3439 369 3440
spec 3420 0 3441
spec 3404 1 3442
spec 3389 0 3443
mp 3346 3444 1266
mp 909 3445 1266
subst 2996 1 0 3446 2998
+ 17 3166
+ 0 3168
= 3448 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
= 221 3321
imp 3457 89
all 3458
imp 3459 89
+ 3326 0
= 882 3461
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
imp 3460 3466
imp 3467 89
* 51 882
s 3469
= 670 3470
imp 3471 89
all 3472
imp 3473 89
* 1 3470
+ 3475 117
= 885 3476
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
imp 3474 3481
imp 3482 89
= 7 3470
imp 3484 89
all 3485
imp 3486 89
+ 3475 5
= 885 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
imp 3487 3493
imp 3494 89
imp 3495 1121
imp 3483 3496
* 51 885
s 3498
= 174 3499
imp 3500 89
all 3501
imp 3502 89
* 1 3499
+ 3504 17
= 881 3505
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
imp 3503 3510
imp 3511 89
= 7 3499
imp 3513 89
all 3514
imp 3515 89
+ 3504 5
= 881 3517
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
imp 3516 3522
imp 3523 89
imp 3524 109
imp 3512 3525
all 3526
* 288 881
s 3528
= 174 3529
imp 3530 89
all 3531
imp 3532 89
* 1 3529
+ 3534 17
= 3165 3535
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 3533 3540
imp 3541 89
= 7 3529
imp 3543 89
all 3544
imp 3545 89
+ 3534 5
= 3165 3547
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
imp 3546 3552
imp 3553 89
imp 3554 109
imp 3542 3555
all 3556
all 3557
= 995 467
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
imp 465 3563
imp 3564 89
= 995 622
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
imp 621 3570
imp 3571 89
imp 3572 109
imp 3565 3573
all 3574
all 3575
all 3576
spec 635 695 1266
spec 3577 524 3578
spec 3558 0 3579
spec 3527 5 3580
spec 3497 0 3581
mp 3334 3582 1266
mp 3468 3583 1266
subst 1160 5 0 3584 3064
= 3448 3169
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
spec 731 882 1266
spec 3592 0 3593
subst 3456 0 5 3585 3594
subst 3360 0 1 3447 3595
intro 3596
intro 3597
gen 3598
gen 3599
intro 3600
mp 3351 3352 3601
* 566 885
s 3603
= 7 3604
imp 3605 89
all 3606
imp 3607 89
* 1 3604
+ 3609 5
= 881 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3608 3615
imp 3616 89
imp 3617 89
all 3618
* 173 881
s 3620
= 7 3621
imp 3622 89
all 3623
imp 3624 89
* 1 3621
+ 3626 5
= 3165 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
imp 3625 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
= 995 323
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 312 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
all 3647
spec 340 882 1266
spec 3648 695 3649
spec 3637 17 3650
* 995 5
+ 132 3652
* 995 1
+ 117 3654
= 3653 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
* 568 882
s 3663
= 7 3664
imp 3665 89
all 3666
imp 3667 89
* 1 3664
+ 3669 5
= 885 3670
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
imp 3668 3675
imp 3676 89
imp 3677 89
all 3678
* 173 885
s 3680
= 7 3681
imp 3682 89
all 3683
imp 3684 89
* 1 3681
+ 3686 5
= 881 3687
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
imp 3685 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
= 3165 323
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
imp 312 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
all 3707
spec 340 695 1266
spec 3708 524 3709
spec 3697 117 3710
* 974 5
+ 369 3712
* 974 1
+ 132 3714
= 3713 3715
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
v n16
* 3723 117
+ 5 3724
s 3725
+ 3726 1
s 2779
* 3728 3165
s 3729
= 3727 3730
imp 3731 89
all 3732
imp 3733 89
* 1 3730
+ 3735 3725
= 995 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 3734 3741
imp 3742 89
v n15
* 3744 17
+ 5 3745
s 3746
+ 3747 1
* 3728 885
s 3749
= 3748 3750
imp 3751 89
all 3752
imp 3753 89
* 1 3750
+ 3755 3746
= 881 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
imp 3754 3761
imp 3762 89
imp 3763 89
imp 3743 3764
imp 3765 89
imp 3766 89
all 3767
* 568 881
s 3769
= 174 3770
imp 3771 89
all 3772
imp 3773 89
* 1 3770
+ 3775 17
= 3165 3776
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
imp 3774 3781
imp 3782 89
= 2726 695
imp 3784 89
all 3785
imp 3786 89
= 2780 882
imp 3788 89
all 3789
imp 3790 89
* 2779 3165
s 3792
= 670 3793
imp 3794 89
all 3795
imp 3796 89
* 1 3793
+ 3798 117
= 995 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3797 3804
imp 3805 89
* 2779 885
s 3807
= 7 3808
imp 3809 89
all 3810
imp 3811 89
* 1 3808
+ 3813 5
= 881 3814
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
imp 3812 3819
imp 3820 89
v n17
* 3822 132
+ 5 3823
s 3824
+ 3825 1
s 2793
* 3827 995
s 3828
= 3826 3829
imp 3830 89
all 3831
imp 3832 89
* 1 3829
+ 3834 3824
= 974 3835
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
imp 3833 3840
imp 3841 89
* 3723 17
+ 5 3843
s 3844
+ 3845 1
* 3827 881
s 3847
= 3846 3848
imp 3849 89
all 3850
imp 3851 89
* 1 3848
+ 3853 3844
= 3165 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 3852 3859
imp 3860 89
imp 3861 89
imp 3842 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3821 3867
imp 3806 3868
imp 3791 3869
= 2794 885
imp 3871 89
all 3872
imp 3873 89
* 2793 995
s 3875
= 174 3876
imp 3877 89
all 3878
imp 3879 89
* 1 3876
+ 3881 17
= 974 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3880 3887
imp 3888 89
* 2793 881
s 3890
= 7 3891
imp 3892 89
all 3893
imp 3894 89
* 1 3891
+ 3896 5
= 3165 3897
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
imp 3895 3902
imp 3903 89
v n18
* 3905 117
+ 5 3906
s 3907
+ 3908 1
s 695
s 3910
* 3911 974
s 3912
= 3909 3913
imp 3914 89
all 3915
imp 3916 89
* 1 3913
+ 3918 3907
= 3744 3919
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 3917 3924
imp 3925 89
* 3822 17
+ 5 3927
s 3928
+ 3929 1
* 3911 3165
s 3931
= 3930 3932
imp 3933 89
all 3934
imp 3935 89
* 1 3932
+ 3937 3928
= 995 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
imp 3936 3943
imp 3944 89
imp 3945 89
imp 3926 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3904 3951
imp 3889 3952
imp 3874 3953
all 3954
= 670 881
imp 3956 89
all 3957
imp 3958 89
* 288 974
s 3960
= 174 3961
imp 3962 89
all 3963
imp 3964 89
* 1 3961
+ 3966 17
= 3744 3967
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
imp 3965 3972
imp 3973 89
* 288 3165
s 3975
= 7 3976
imp 3977 89
all 3978
imp 3979 89
* 1 3976
+ 3981 5
= 995 3982
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
imp 3980 3987
imp 3988 89
v n19
* 3990 117
+ 5 3991
s 3992
+ 3993 1
* 979 3744
s 3995
= 3994 3996
imp 3997 89
all 3998
imp 3999 89
* 1 3996
+ 4001 3992
= 3723 4002
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 4000 4007
imp 4008 89
* 3905 17
+ 5 4010
s 4011
+ 4012 1
* 979 995
s 4014
= 4013 4015
imp 4016 89
all 4017
imp 4018 89
* 1 4015
+ 4020 4011
= 974 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4019 4026
imp 4027 89
imp 4028 89
imp 4009 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 3989 4034
imp 3974 4035
imp 3959 4036
all 4037
all 4038
spec 4039 132 1266
spec 3955 5 4040
spec 3870 1 4041
mp 3787 4042 1266
mp 3783 4043 1266
mp 3677 4044 1266
* 3744 5
+ 517 4046
* 3744 1
+ 369 4048
= 4047 4049
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
* 3723 5
+ 524 4057
* 3723 1
+ 17 4059
= 4058 4060
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
+ 1 3712
= 567 3750
imp 4069 89
all 4070
imp 4071 89
+ 3755 132
= 881 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 4072 4078
imp 4079 89
= 2726 3848
imp 4081 89
all 4082
imp 4083 89
+ 3853 369
= 3165 4085
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
imp 4084 4090
imp 4091 89
= 7 3848
imp 4093 89
all 4094
imp 4095 89
+ 3853 5
= 3165 4097
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
imp 4096 4102
imp 4103 89
imp 4104 1825
imp 4092 4105
= 174 3932
imp 4107 89
all 4108
imp 4109 89
+ 3937 17
= 995 4111
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
imp 4110 4116
imp 4117 89
= 7 3932
imp 4119 89
all 4120
imp 4121 89
+ 3937 5
= 995 4123
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
imp 4122 4128
imp 4129 89
imp 4130 109
imp 4118 4131
all 4132
* 288 995
s 4134
= 174 4135
imp 4136 89
all 4137
imp 4138 89
* 1 4135
+ 4140 17
= 974 4141
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 4139 4146
imp 4147 89
= 7 4135
imp 4149 89
all 4150
imp 4151 89
+ 4140 5
= 974 4153
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
imp 4152 4158
imp 4159 89
imp 4160 109
imp 4148 4161
all 4162
all 4163
= 3744 467
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 465 4169
imp 4170 89
= 3744 622
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
imp 621 4176
imp 4177 89
imp 4178 109
imp 4171 4179
all 4180
all 4181
all 4182
spec 635 885 1266
spec 4183 882 4184
spec 4164 568 4185
spec 4133 117 4186
spec 4106 4068 4187
mp 4080 4188 1266
mp 3763 4189 1266
refl 117
law 4191
subst 2173 117 4068 4190 4192
+ 17 4057
+ 117 3823
+ 4195 4059
= 4194 4196
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
+ 1 3745
= 2726 3730
imp 4205 89
all 4206
imp 4207 89
+ 3735 369
= 995 4209
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 4208 4214
imp 4215 89
= 2780 3829
imp 4217 89
all 4218
imp 4219 89
+ 3834 517
= 974 4221
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
imp 4220 4226
imp 4227 89
= 7 3829
imp 4229 89
all 4230
imp 4231 89
+ 3834 5
= 974 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 4232 4238
imp 4239 89
imp 4240 2695
imp 4228 4241
= 174 3913
imp 4243 89
all 4244
imp 4245 89
+ 3918 17
= 3744 4247
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 4246 4252
imp 4253 89
= 7 3913
imp 4255 89
all 4256
imp 4257 89
+ 3918 5
= 3744 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
imp 4258 4264
imp 4265 89
imp 4266 109
imp 4254 4267
all 4268
* 288 3744
s 4270
= 174 4271
imp 4272 89
all 4273
imp 4274 89
* 1 4271
+ 4276 17
= 3723 4277
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
imp 4275 4282
imp 4283 89
= 7 4271
imp 4285 89
all 4286
imp 4287 89
+ 4276 5
= 3723 4289
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
imp 4288 4294
imp 4295 89
imp 4296 109
imp 4284 4297
all 4298
all 4299
= 3822 467
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
imp 465 4305
imp 4306 89
= 3822 622
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
imp 621 4312
imp 4313 89
imp 4314 109
imp 4307 4315
all 4316
all 4317
all 4318
spec 635 3165 1266
spec 4319 881 4320
spec 4300 568 4321
spec 4269 132 4322
spec 4242 4204 4323
mp 4216 4324 1266
mp 3743 4325 1266
subst 2210 132 4204 4326 2829
+ 3823 4046
+ 3724 4048
= 4328 4329
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
+ 17 4046
+ 17 4048
= 4337 4338
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
+ 117 4057
+ 117 4059
= 4346 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
* 3905 369
+ 4355 4057
= 4356 4060
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
+ 117 4355
+ 4364 4057
+ 767 4059
= 4365 4366
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4363 4373
imp 4354 4374
* 3822 5
+ 132 4376
* 3822 1
+ 132 4378
= 4377 4379
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
+ 117 4376
+ 17 4378
= 4387 4388
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
+ 1685 4376
+ 138 4378
= 4396 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4395 4404
imp 4386 4405
all 4406
* 3905 5
+ 369 4408
* 3905 1
+ 132 4410
= 4409 4411
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
+ 117 4408
+ 17 4410
= 4419 4420
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
+ 817 4408
+ 138 4410
= 4428 4429
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4427 4436
imp 4418 4437
all 4438
all 4439
* 3990 5
+ 369 4441
* 3990 1
+ 132 4443
= 4442 4444
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
+ 117 4441
+ 17 4443
= 4452 4453
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
+ 817 4441
+ 138 4443
= 4461 4462
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4460 4469
imp 4451 4470
all 4471
all 4472
all 4473
spec 832 995 1266
spec 4474 1 4475
spec 4440 1 4476
spec 4407 3745 4477
spec 4375 3712 4478
= 4194 4060
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
spec 731 995 1266
spec 4486 1 4487
mp 4345 4479 4488
+ 132 4046
+ 117 4048
= 4490 4491
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
+ 3822 4046
+ 3723 4048
= 4499 4500
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
+ 3905 4057
+ 3822 4059
= 4508 4509
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
+ 369 4057
= 4517 4060
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
+ 3927 4059
= 4356 4525
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 4524 4532
imp 4516 4533
+ 3990 4376
+ 3905 4378
= 4535 4536
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
+ 3991 4376
+ 4010 4378
= 4544 4545
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 4395 4552
imp 4543 4553
all 4554
v n20
+ 4556 4408
= 4557 4411
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
* 4556 117
+ 4565 4408
+ 151 4410
= 4566 4567
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4427 4574
imp 4564 4575
all 4576
all 4577
+ 864 4441
+ 151 4443
= 4579 4580
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4460 4587
imp 4451 4588
all 4589
all 4590
all 4591
spec 879 995 1266
spec 4592 3744 4593
spec 4578 974 4594
spec 4555 17 4595
spec 4534 5 4596
mp 4507 4597 1266
= 174 3808
imp 4599 89
all 4600
imp 4601 89
+ 3813 17
= 881 4603
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
imp 4602 4608
imp 4609 89
= 567 3876
imp 4611 89
all 4612
imp 4613 89
+ 3881 132
= 974 4615
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
imp 4614 4620
imp 4621 89
imp 3904 4524
imp 4622 4623
* 3910 974
s 4625
= 174 4626
imp 4627 89
all 4628
imp 4629 89
* 1 4626
+ 4631 17
= 3744 4632
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
imp 4630 4637
imp 4638 89
* 3910 3165
s 4640
= 7 4641
imp 4642 89
all 4643
imp 4644 89
* 1 4641
+ 4646 5
= 995 4647
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
imp 4645 4652
imp 4653 89
imp 4654 4395
imp 4639 4655
all 4656
= 1916 882
imp 4658 89
all 4659
imp 4660 89
= 1916 2779
imp 4662 89
all 4663
imp 4664 89
= 1927 2793
imp 4666 89
all 4667
imp 4668 89
= 2794 5
imp 4670 89
all 4671
imp 4672 89
= 1927 5
imp 4674 89
all 4675
imp 4676 89
imp 4673 4677
imp 4669 4678
= 1941 17
imp 4680 89
all 4681
imp 4682 89
= 1941 5
imp 4684 89
all 4685
imp 4686 89
imp 113 4687
imp 4683 4688
all 4689
spec 130 369 1266
spec 4690 568 4691
spec 4679 695 4692
spec 107 369 1266
mp 4665 4693 4694
mp 3791 4695 1266
mp 4661 1266 4696
spec 4657 17 4697
spec 4624 5 4698
mp 3806 4699 1266
mp 4610 4700 1266
mp 4498 4598 4701
mp 4336 4489 4702
subst 4203 4204 132 4327 4703
subst 4067 4068 117 4193 4704
intro 4705
mp 3763 1266 1266
intro 4707
intro 4708
mp 3765 1266 4709
intro 4710
dne 4711
mp 3763 4706 4712
intro 4713
mp 3743 1266 1266
intro 4715
intro 4716
mp 3765 1266 4717
intro 4718
dne 4719
mp 3743 4714 4720
intro 4721
mp 3766 4722 1266
mp 4056 1266 4723
intro 4724
gen 4725
mp 3768 4045 4726
intro 4727
dne 4728
mp 3722 1266 4729
intro 4730
gen 4731
mp 3679 3711 4732
intro 4733
dne 4734
mp 3662 1266 4735
intro 4736
gen 4737
mp 3619 3651 4738
intro 4739
dne 4740
intro 4741
intro 4742
gen 4743
gen 4744
intro 4745
intro 4746
gen 4747
mp 3319 3602 4748
mp 3182 3281 4749
intro 4750
intro 4751
intro 4752
intro 4753
intro 4754
intro 4755
gen 4756
gen 4757
gen 4758
gen 4759
gen 4760
gen 4761
gen 4762
gen 4763
gen 4764
gen 4765
mp 1051 3164 4766
intro 4767
+ 1104 797
= 4769 866
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
+ 1104 799
= 865 4777
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
* 517 132
+ 4785 1337
+ 2414 1339
= 4786 4787
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
+ 2414 1337
= 4795 1349
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
= 4786 1349
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4802 4809
imp 4794 4810
* 524 369
+ 4812 2509
* 695 1
+ 117 4814
= 4813 4815
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
+ 117 2509
+ 17 4814
= 4823 4824
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
= 4813 4824
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4831 4838
imp 4822 4839
all 4840
+ 132 883
+ 117 886
= 4842 4843
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
= 4842 1028
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 1035 4857
imp 4850 4858
all 4859
all 4860
spec 764 132 1266
spec 4861 153 4862
spec 4841 69 4863
spec 4811 70 4864
+ 517 1337
+ 369 1339
= 4866 4867
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
+ 1850 1337
+ 1511 1339
= 4875 4876
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 4874 4883
+ 524 2509
= 4885 4815
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
+ 1932 2509
+ 353 4814
= 4893 4894
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4892 4901
all 4902
+ 151 883
+ 353 886
= 4904 4905
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4850 4912
all 4913
all 4914
spec 846 132 1266
spec 4915 117 4916
spec 4903 17 4917
spec 4884 5 4918
mp 807 4919 1266
mp 4784 4865 4920
+ 848 1337
+ 850 1339
= 4922 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 1347 4930
+ 369 2509
= 4932 4815
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
* 17 369
+ 4940 2509
+ 850 4814
= 4941 4942
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 4939 4949
all 4950
+ 848 883
+ 850 886
= 4952 4953
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4850 4960
all 4961
all 4962
spec 862 132 1266
spec 4963 5 4964
spec 4951 1 4965
spec 4931 17 4966
mp 816 4967 1266
mp 4776 4921 4968
intro 4969
intro 4970
gen 4971
gen 4972
gen 4973
gen 4974
gen 4975
mp 880 4768 4976
intro 4977
* 117 369
+ 4979 797
* 117 132
+ 4981 799
= 4980 4982
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
* 132 517
+ 4990 1337
* 132 369
+ 4992 1339
= 4991 4993
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
* 517 353
+ 4979 5001
= 5002 4982
imp 5003 89
all 5004
imp 5005 89
spec 4998 69 1266
* 369 69
+ 848 5008
* 369 70
+ 850 5010
= 5009 5011
spec 5004 70 1266
= 5002 1
* 17 734
+ 369 1850
* 117 5016
= 5017 1
* 17 736
* 117 1318
= 5020 1
* 1 4940
+ 5022 850
* 517 153
+ 4981 5024
= 1 5025
= 5025 1
+ 850 5022
+ 4981 1
+ 1 4981
= 5029 5030
spec 15 850 1266
spec 5031 5022 5032
= 5025 5029
= 5024 1
* 369 1452
* 5 117
* 517 5037
= 5038 1
* 1 1511
* 5 1884
= 5041 59
* 1 517
= 799 5043
spec 66 369 1266
spec 5044 17 5045
refl 5040
law 5047
subst 5042 1511 4940 5046 5048
* 2890 17
* 5 517
* 5051 1
* 5 799
= 5052 5053
spec 86 1 1266
spec 85 369 5055
spec 5054 17 5056
* 735 17
* 797 117
= 5059 1459
spec 5044 1 5045
refl 5058
law 5062
subst 5060 735 2890 5061 5063
= 1 5059
* 797 1
* 517 59
= 5066 5067
* 1337 1
* 524 59
= 5069 5070
all 5071
spec 86 369 1266
spec 5072 1 5073
spec 5068 17 5074
subst 5065 5058 5036 5075 5063
subst 5039 5058 5050 5064 5076
subst 5039 5050 5040 5057 5077
subst 5039 5040 5022 5049 5078
= 5024 799
refl 5010
law 5081
subst 5080 70 1452 1462 5082
subst 5035 5036 5022 5079 5083
refl 5011
law 5085
subst 5034 5010 5022 5084 5086
subst 5027 5028 5023 5033 5087
subst 5026 5011 5023 5088 5086
+ 2890 117
* 17 5090
+ 5051 132
* 117 5092
= 5093 1
* 17 2890
+ 5095 850
* 117 5051
+ 5097 4981
= 5098 5030
= 5097 1
* 1452 369
* 5037 1
* 5 243
= 5102 5103
spec 85 17 5055
spec 5104 369 5105
* 70 369
* 153 517
= 5108 5043
refl 5107
law 5110
subst 5109 70 1452 1462 5111
= 1 5108
* 153 1
* 117 59
= 5114 5115
* 1114 1
* 132 59
= 5117 5118
all 5119
spec 86 17 1266
spec 5120 1 5121
spec 5116 369 5122
subst 5113 5107 5095 5123 5111
subst 5100 5107 5101 5112 5124
subst 5100 5101 5022 5106 5125
refl 5096
law 5127
subst 5099 5095 5022 5126 5128
+ 5051 1
* 117 5130
+ 5097 243
= 5131 5132
* 132 8
+ 1114 1226
= 5134 5135
all 5136
spec 74 17 1266
spec 5137 2890 5138
spec 5133 117 5139
subst 5094 5096 5023 5129 5140
= 5020 243
= 1318 1
+ 117 2890
spec 1785 2890 1786
= 1318 133
refl 736
law 5147
subst 5146 735 2890 5061 5148
subst 5143 5144 5090 5145 5149
refl 5019
law 5151
subst 5142 736 5090 5150 5152
subst 5021 5091 5023 5141 5153
subst 5021 5023 5011 5089 5154
= 5017 243
refl 5015
law 5157
subst 5156 734 736 1266 5158
subst 5018 5019 5011 5155 5159
* 5 4940
+ 5161 848
= 1 5017
* 5 369
+ 5164 132
* 17 5165
* 17 517
+ 5167 369
* 117 5168
= 5169 1
* 17 5164
+ 5171 848
* 117 5167
+ 5173 4979
+ 1 4979
= 5174 5175
= 5173 1
* 5 17
* 5178 369
* 850 1
* 17 243
= 5180 5181
all 5116
spec 86 5 1266
spec 5183 17 5184
spec 5182 369 5185
* 69 369
* 353 517
= 5188 5043
spec 1460 5 1461
refl 5187
law 5191
subst 5189 69 5178 5190 5192
= 1 5188
* 353 1
* 117 70
= 5195 5196
spec 5120 5 5121
spec 5197 369 5198
subst 5194 5187 5171 5199 5192
subst 5177 5187 5179 5193 5200
subst 5177 5179 5161 5186 5201
refl 5172
law 5203
subst 5176 5171 5161 5202 5204
+ 5167 1
* 117 5206
+ 5173 243
= 5207 5208
spec 5137 5164 5138
spec 5209 132 5210
subst 5170 5172 5162 5205 5211
= 5016 1
+ 132 5164
= 1725 2818
spec 15 132 1266
spec 5215 5164 5216
= 5016 1725
spec 5044 5 5045
refl 734
law 5220
subst 5218 733 5164 5219 5221
subst 5213 5214 5165 5217 5222
subst 5156 734 5165 5223 5158
subst 5018 5166 5162 5212 5224
subst 5163 5015 5162 5225 5158
+ 848 5161
+ 4979 1
= 5228 5175
spec 15 848 1266
spec 5229 5161 5230
= 5002 5228
= 5001 1
* 369 5178
* 517 850
= 5235 1
* 5 1511
* 17 1884
= 5238 70
refl 5237
law 5240
subst 5239 1511 4940 5046 5241
* 5164 17
* 5167 1
* 17 799
= 5244 5245
spec 5183 369 5184
spec 5246 17 5247
* 733 17
* 1850 117
= 5250 1459
refl 5249
law 5252
subst 5251 733 5164 5219 5253
= 1 5250
* 1850 1
* 517 70
= 5256 5257
spec 5072 5 5073
spec 5258 17 5259
subst 5255 5249 5234 5260 5253
subst 5236 5249 5243 5254 5261
subst 5236 5243 5237 5248 5262
subst 5236 5237 5161 5242 5263
= 5001 799
refl 5008
law 5266
subst 5265 69 5178 5190 5267
subst 5233 5234 5161 5264 5268
refl 5009
law 5270
subst 5232 5008 5161 5269 5271
subst 5014 5227 5162 5231 5272
subst 5014 5162 5015 5226 5273
subst 5014 5015 5011 5160 5274
mp 5012 5013 5275
intro 5276
mp 5006 5007 5277
intro 5278
mp 5000 1266 5279
intro 5280
gen 5281
mp 739 1266 5282
intro 5283
dne 5284
mp 4989 1266 5285
intro 5286
gen 5287
mp 742 1266 5288
intro 5289
dne 5290
intro 5291
gen 5292
gen 5293
gen 5294
gen 5295
mp 863 4978 5296
intro 5297
+ 864 5001
= 5299 4777
imp 5300 89
all 5301
imp 5302 89
spec 4792 69 1266
+ 151 5008
+ 353 5010
= 5305 5306
spec 5301 70 1266
= 5299 1
* 734 17
* 5016 117
= 5311 1
* 736 17
* 1318 117
= 5314 1
+ 1104 5024
= 1 5316
= 5316 1
+ 1 5024
= 5316 5319
spec 1606 17 1607
refl 5306
law 5322
subst 5320 353 850 5321 5323
subst 5318 5011 5028 5087 5324
subst 5318 5028 5023 5033 5325
subst 5317 5306 5023 5326 5323
* 5090 17
* 5092 117
= 5329 1
+ 5050 353
* 5051 117
+ 5332 1104
= 5333 1
+ 5022 353
* 117 517
* 5 5336
+ 5337 1104
+ 5337 1
= 5338 5339
refl 5335
law 5341
subst 5340 353 850 5321 5342
+ 1 1104
= 5333 5344
= 5332 1
subst 5346 5040 5022 5049 5057
refl 5331
law 5348
subst 5345 5050 5022 5347 5349
subst 5334 5335 5023 5343 5350
* 5092 1
+ 5052 1226
= 5352 5353
* 17 524
+ 5355 5
* 5356 1
* 5355 1
+ 5358 59
= 5357 5359
all 5360
spec 80 2890 1266
spec 5361 117 5362
spec 5354 17 5363
subst 5330 5331 5023 5351 5364
= 5314 1459
refl 5313
law 5367
subst 5366 736 5090 5150 5368
subst 5315 5328 5023 5365 5369
subst 5315 5023 5306 5327 5370
= 5311 1459
refl 5310
law 5373
subst 5372 734 736 1266 5374
subst 5312 5313 5306 5371 5375
= 1 5311
* 5165 17
* 5168 117
= 5379 1
+ 5243 151
* 5167 117
+ 5382 864
= 5383 1
+ 5161 151
* 17 5336
+ 5386 864
+ 5386 1
= 5387 5388
= 735 2890
spec 66 132 1266
spec 5390 17 5391
refl 5385
law 5393
subst 5389 151 848 5392 5394
+ 1 864
= 5383 5396
= 5382 1
subst 5398 5237 5161 5242 5248
refl 5381
law 5400
subst 5397 5243 5161 5399 5401
subst 5384 5385 5162 5395 5402
* 5168 1
+ 5244 735
= 5404 5405
* 117 524
+ 5407 5
* 5408 1
* 5407 1
+ 5410 59
= 5409 5411
all 5412
spec 80 5164 1266
spec 5413 132 5414
spec 5406 17 5415
subst 5380 5381 5162 5403 5416
subst 5372 734 5165 5223 5374
subst 5312 5378 5162 5417 5418
subst 5377 5310 5162 5419 5374
+ 1 5001
= 5299 5421
refl 5305
law 5423
subst 5422 151 848 5392 5424
subst 5309 5009 5227 5272 5425
subst 5309 5227 5162 5231 5426
subst 5309 5162 5310 5420 5427
subst 5309 5310 5306 5376 5428
mp 5307 5308 5429
intro 5430
mp 5303 5304 5431
intro 5432
mp 4794 1266 5433
intro 5434
gen 5435
mp 739 1266 5436
intro 5437
dne 5438
mp 4784 1266 5439
intro 5440
gen 5441
mp 742 1266 5442
intro 5443
dne 5444
intro 5445
gen 5446
gen 5447
gen 5448
gen 5449
mp 847 5298 5450
intro 5451
+ 1685 797
= 5453 819
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
+ 1685 799
= 818 5461
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
+ 517 132
+ 5469 1337
+ 1745 1339
= 5470 5471
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
+ 1745 1337
= 5479 1349
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
= 5470 1349
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 5486 5493
imp 5478 5494
+ 524 369
+ 5496 2509
= 5497 4815
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
= 5497 4824
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 4831 5511
imp 5504 5512
all 5513
spec 4861 140 4862
spec 5514 18 5515
spec 5495 25 5516
+ 517 17
+ 5518 1337
+ 369 17
+ 5520 1339
= 5519 5521
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 4874 5528
+ 524 17
+ 5530 2509
+ 767 4814
= 5531 5532
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 4892 5539
all 5540
+ 138 883
+ 767 886
= 5542 5543
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 4850 5550
all 5551
all 5552
spec 779 132 1266
spec 5553 117 5554
spec 5541 17 5555
spec 5529 5 5556
mp 807 5557 1266
mp 5468 5517 5558
+ 781 1337
+ 783 1339
= 5560 5561
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 1347 5568
+ 17 369
+ 5570 2509
+ 783 4814
= 5571 5572
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 4939 5579
all 5580
+ 781 883
+ 783 886
= 5582 5583
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 4850 5590
all 5591
all 5592
spec 795 132 1266
spec 5593 5 5594
spec 5581 1 5595
spec 5569 17 5596
mp 816 5597 1266
mp 5460 5559 5598
intro 5599
intro 5600
gen 5601
gen 5602
gen 5603
gen 5604
gen 5605
mp 833 5452 5606
intro 5607
+ 117 369
+ 5609 797
+ 1702 799
= 5610 5611
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
+ 132 517
+ 5619 1337
+ 1743 1339
= 5620 5621
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
+ 5609 1850
= 5629 5611
imp 5630 89
all 5631
imp 5632 89
spec 5626 5 1266
spec 5631 1 1266
= 5629 1
+ 17 734
+ 117 5016
= 5638 1
+ 17 736
+ 117 1318
= 5641 1
+ 2890 783
+ 1702 797
= 1 5644
= 5644 1
+ 783 2890
+ 1702 5051
= 5648 1
+ 17 5090
+ 117 5130
+ 5051 118
= 5651 5652
+ 132 8
+ 5 133
= 5654 5655
all 5656
spec 34 17 1266
spec 5657 2890 5658
spec 5653 117 5659
+ 17 5144
+ 132 5051
+ 117 5662
= 5663 118
refl 5661
law 5665
subst 5664 5144 5090 5145 5666
+ 117 133
= 1703 5668
= 1709 5654
all 5670
spec 23 17 1266
spec 5671 117 5672
spec 5669 2890 5673
subst 5649 5661 5650 5667 5674
subst 5649 5650 5643 5660 5675
= 5644 1703
refl 784
law 5678
subst 5677 735 2890 5061 5679
subst 5646 5647 5643 5676 5680
subst 5645 784 5643 5681 5679
= 5641 118
refl 5640
law 5684
subst 5683 736 5090 5150 5685
subst 5642 5650 5643 5660 5686
subst 5642 5643 784 5682 5687
= 5638 118
refl 5637
law 5690
subst 5689 734 736 1266 5691
subst 5639 5640 784 5688 5692
+ 5164 781
= 1 5638
+ 17 5165
+ 117 5206
+ 5167 118
= 5697 5698
spec 5657 5164 5658
spec 5699 132 5700
subst 5689 734 5165 5223 5691
subst 5639 5696 5694 5701 5702
subst 5695 5637 5694 5703 5691
+ 781 5164
+ 5609 5167
= 5706 1
+ 17 5214
+ 369 5167
+ 117 5709
= 5710 118
refl 5708
law 5712
subst 5711 5214 5165 5217 5713
+ 5609 1
+ 117 1725
= 5715 5716
spec 5671 132 5672
spec 5717 5164 5718
subst 5707 5708 5696 5714 5719
subst 5707 5696 5694 5701 5720
= 5629 5715
refl 782
law 5723
subst 5722 733 5164 5219 5724
subst 5636 5705 5694 5721 5725
subst 5636 5694 5637 5704 5726
subst 5636 5637 784 5693 5727
mp 785 5635 5728
intro 5729
mp 5633 5634 5730
intro 5731
mp 5628 1266 5732
intro 5733
gen 5734
mp 739 1266 5735
intro 5736
dne 5737
mp 5618 1266 5738
intro 5739
gen 5740
mp 742 1266 5741
intro 5742
dne 5743
intro 5744
gen 5745
gen 5746
gen 5747
gen 5748
mp 796 5608 5749
intro 5750
+ 817 1850
= 5752 5461
imp 5753 89
all 5754
imp 5755 89
spec 5476 5 1266
spec 5754 1 1266
= 5752 1
+ 734 17
+ 5016 117
= 5761 1
+ 736 17
+ 1318 117
= 5764 1
= 1 5453
= 5453 1
= 5453 1985
refl 768
law 5769
subst 5768 767 783 1787 5770
subst 5767 784 5647 5680 5771
subst 5767 5647 5643 5676 5772
subst 5766 768 5643 5773 5770
+ 5090 17
+ 5092 117
= 5776 1
+ 2890 767
+ 5051 1685
= 5779 5130
refl 5778
law 5781
subst 5780 767 783 1787 5782
+ 5092 1
+ 5051 133
= 5784 5785
+ 5356 1
+ 5355 8
= 5787 5788
all 5789
spec 23 2890 1266
spec 5790 117 5791
spec 5786 17 5792
subst 5777 5778 5643 5783 5793
+ 1 117
= 5764 5795
refl 5763
law 5797
subst 5796 736 5090 5150 5798
subst 5765 5775 5643 5794 5799
subst 5765 5643 768 5774 5800
= 5761 5795
refl 5760
law 5803
subst 5802 734 736 1266 5804
subst 5762 5763 768 5801 5805
= 1 5761
+ 5165 17
+ 5168 117
= 5809 1
+ 5164 138
+ 5167 817
= 5812 5206
spec 5215 17 5216
refl 5811
law 5815
subst 5813 138 781 5814 5816
+ 5168 1
+ 5167 1725
= 5818 5819
+ 5408 1
+ 5407 8
= 5821 5822
all 5823
spec 23 5164 1266
spec 5824 132 5825
spec 5820 17 5826
subst 5810 5811 5694 5817 5827
subst 5802 734 5165 5223 5804
subst 5762 5808 5694 5828 5829
subst 5807 5760 5694 5830 5804
+ 1 1850
= 5752 5832
refl 766
law 5834
subst 5833 138 781 5814 5835
subst 5759 782 5705 5725 5836
subst 5759 5705 5694 5721 5837
subst 5759 5694 5760 5831 5838
subst 5759 5760 768 5806 5839
mp 769 5758 5840
intro 5841
mp 5756 5757 5842
intro 5843
mp 5478 1266 5844
intro 5845
gen 5846
mp 739 1266 5847
intro 5848
dne 5849
mp 5468 1266 5850
intro 5851
gen 5852
mp 742 1266 5853
intro 5854
dne 5855
intro 5856
gen 5857
gen 5858
gen 5859
gen 5860
mp 780 5751 5861
intro 5862
+ 132 1339
= 4866 5864
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
+ 369 1337
= 5872 5864
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
+ 369 4814
= 4885 5879
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
+ 695 883
+ 517 886
= 5887 5888
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
* 695 138
+ 524 5896
= 5897 5879
imp 5898 89
all 5899
imp 5900 89
spec 5893 140 1266
* 524 140
+ 517 5903
* 524 25
+ 132 5905
= 5904 5906
spec 5899 25 1266
= 5897 1
+ 517 1896
+ 5910 1337
* 695 132
+ 524 5912
+ 5913 1946
= 5914 1
+ 369 1932
+ 5916 1337
+ 517 2499
+ 5918 1946
= 5919 1
+ 5872 1932
+ 517 1946
+ 5922 2499
= 5923 1
+ 5864 1932
+ 4932 2499
= 5926 1
* 1 524
+ 5355 132
+ 5928 5929
* 695 140
+ 369 5931
= 1 5932
= 5932 1
+ 5928 5355
+ 132 5935
* 5 695
* 117 695
+ 5937 5938
+ 369 5939
= 5940 1
+ 132 5355
+ 5928 5942
+ 369 5938
+ 5937 5944
+ 5937 1
= 5945 5946
spec 5215 5355 5216
refl 5943
law 5949
subst 5947 5942 5929 5948 5950
+ 369 5946
+ 5937 1725
= 5952 5953
+ 517 8
+ 5 1916
= 5955 5956
all 5957
spec 34 132 1266
spec 5958 5928 5959
spec 5954 5355 5960
subst 5941 5943 5930 5951 5961
= 5932 1725
= 5931 1
* 524 42
+ 5 117
* 695 5966
= 5967 1
+ 1339 1932
+ 2509 2499
= 5970 1
+ 5928 1932
+ 5937 2499
= 5973 5946
* 1 695
= 4814 5975
spec 66 524 1266
spec 5976 17 5977
refl 5972
law 5979
subst 5974 1932 5355 5978 5980
+ 1 2499
= 5970 5982
spec 5976 1 5977
refl 5969
law 5985
subst 5983 1339 5928 5984 5986
subst 5971 5972 5935 5981 5987
* 695 8
+ 2509 4814
= 5989 5990
* 882 8
+ 883 886
= 5992 5993
all 5994
spec 74 524 1266
spec 5995 1 5996
spec 5991 17 5997
subst 5968 5969 5935 5988 5998
= 5931 4814
= 118 5795
spec 15 17 1266
spec 6001 1 6002
refl 5905
law 6004
subst 6000 25 42 6003 6005
subst 5964 5965 5935 5999 6006
refl 5906
law 6008
subst 5963 5905 5935 6007 6009
subst 5934 5936 5930 5962 6010
subst 5933 5906 5930 6011 6009
+ 5928 132
+ 6013 5355
+ 5937 369
+ 6015 5938
= 6016 1
+ 6015 1
= 6018 5953
* 17 882
+ 6020 5
+ 6021 1
+ 6020 8
= 6022 6023
all 6024
spec 23 5928 1266
spec 6025 132 6026
spec 6019 5355 6027
subst 6017 5943 5930 5951 6028
+ 6013 1932
+ 6015 2499
= 6031 6018
refl 6030
law 6033
subst 6032 1932 5355 5978 6034
= 5926 5982
= 4932 1
+ 132 5928
spec 5215 5928 5216
= 4932 1725
refl 5864
law 6041
subst 6040 1339 5928 5984 6042
subst 6037 6038 6013 6039 6043
refl 5925
law 6045
subst 6036 5864 6013 6044 6046
subst 5927 6030 6014 6035 6047
subst 5927 6014 5930 6029 6048
subst 5927 5930 5906 6012 6049
= 5923 5982
refl 5921
law 6052
subst 6051 5872 5864 1266 6053
subst 5924 5925 5906 6050 6054
* 5 524
+ 5355 369
+ 6056 6057
= 1 5923
+ 6056 369
+ 6060 5355
* 17 695
+ 6062 517
+ 6063 5938
= 6064 1
+ 369 5355
+ 6056 6066
+ 517 5938
+ 6062 6068
+ 6062 1
= 6069 6070
+ 1 517
= 1916 6072
spec 15 369 1266
spec 6073 5355 6074
refl 6067
law 6076
subst 6071 6066 6057 6075 6077
+ 6063 1
+ 6062 1916
= 6079 6080
* 117 882
+ 6082 5
+ 6083 1
+ 6082 8
= 6084 6085
all 6086
spec 23 6056 1266
spec 6087 369 6088
spec 6081 5355 6089
subst 6065 6067 6058 6078 6090
+ 6060 1932
+ 6063 2499
= 6093 6079
refl 6092
law 6095
subst 6094 1932 5355 5978 6096
= 5922 1
+ 369 6056
spec 6073 6056 6074
= 5922 1916
spec 5976 5 5977
refl 5872
law 6103
subst 6101 1337 6056 6102 6104
subst 6098 6099 6060 6100 6105
subst 6051 5872 6060 6106 6053
subst 5924 6092 6061 6097 6107
subst 5924 6061 6058 6091 6108
subst 6059 5921 6058 6109 6053
+ 6057 6056
+ 5938 517
+ 6112 6062
= 6113 1
+ 5355 6060
+ 5938 6070
+ 5938 1
+ 6062 6117
= 6116 6118
* 132 882
+ 6120 8
+ 6120 1
+ 5 6122
= 6121 6123
all 6124
spec 34 5355 1266
spec 6125 6056 6126
spec 6119 369 6127
+ 5355 6099
+ 517 6062
+ 5938 6130
= 6131 6117
refl 6129
law 6133
subst 6132 6099 6060 6100 6134
+ 6112 1
+ 5938 1916
= 6136 6137
+ 6120 5
+ 6139 1
= 6140 6121
all 6141
spec 23 5355 1266
spec 6142 369 6143
spec 6138 6056 6144
subst 6114 6129 6115 6135 6145
subst 6114 6115 6058 6128 6146
+ 6057 1337
+ 6112 1946
= 6149 6136
refl 6148
law 6151
subst 6150 1337 6056 6102 6152
+ 1 1946
= 5919 6154
= 5918 1
= 5918 1916
refl 5916
law 6158
subst 6157 1932 5355 5978 6159
subst 6156 6066 6057 6075 6160
refl 5917
law 6162
subst 6155 5916 6057 6161 6163
subst 5920 6148 6111 6153 6164
subst 5920 6111 6058 6147 6165
subst 5920 6058 5921 6110 6166
subst 5920 5921 5906 6055 6167
= 5914 6154
refl 5911
law 6170
subst 6169 5910 5916 1266 6171
subst 5915 5917 5906 6168 6172
+ 5407 517
+ 6056 6174
= 1 5914
+ 6174 6056
* 132 695
+ 6178 524
+ 6179 6062
= 6180 1
+ 6056 517
+ 5407 6182
+ 6178 6070
+ 6178 1
+ 6062 6185
= 6184 6186
* 369 882
+ 6188 8
+ 6188 1
+ 5 6190
= 6189 6191
all 6192
spec 34 5407 1266
spec 6193 6056 6194
spec 6187 517 6195
+ 517 6056
+ 5407 6197
+ 524 6062
+ 6178 6199
= 6200 6185
+ 1 524
= 1927 6202
spec 15 517 1266
spec 6203 6056 6204
refl 6198
law 6206
subst 6201 6197 6182 6205 6207
+ 6179 1
+ 6178 1927
= 6209 6210
+ 6188 5
+ 6212 1
= 6213 6189
all 6214
spec 23 5407 1266
spec 6215 517 6216
spec 6211 6056 6217
subst 6181 6198 6183 6208 6218
subst 6181 6183 6175 6196 6219
+ 6174 1337
+ 6179 1946
= 6222 6209
refl 6221
law 6224
subst 6223 1337 6056 6102 6225
= 5913 1
+ 517 5407
spec 6203 5407 6204
= 5913 1927
spec 5976 117 5977
refl 5910
law 6232
subst 6230 1896 5407 6231 6233
subst 6227 6228 6174 6229 6234
subst 6169 5910 6174 6235 6171
subst 5915 6221 6177 6226 6236
subst 5915 6177 6175 6220 6237
subst 6176 5911 6175 6238 6171
+ 6056 5407
+ 517 6240
+ 6062 6178
+ 524 6242
= 6243 1
+ 6056 6228
+ 524 6178
+ 6062 6246
= 6247 6070
refl 6245
law 6249
subst 6248 6228 6174 6229 6250
+ 524 6070
+ 6062 1927
= 6252 6253
+ 695 8
+ 5 1941
= 6255 6256
all 6257
spec 34 517 1266
spec 6258 6056 6259
spec 6254 5407 6260
subst 6244 6245 6175 6251 6261
= 5897 1927
= 5896 1
* 524 5966
* 695 781
= 6266 1
+ 1337 1896
+ 1946 5912
= 6269 1
+ 6056 1896
+ 6062 5912
= 6272 6070
refl 6271
law 6274
subst 6273 1896 5407 6231 6275
+ 1 5912
= 6269 6277
refl 6268
law 6279
subst 6278 1337 6056 6102 6280
subst 6270 6271 6240 6276 6281
* 695 25
+ 1946 4814
= 6283 6284
spec 5995 5 5996
spec 6285 117 6286
subst 6267 6268 6240 6282 6287
= 5896 4814
spec 1785 5 1786
refl 5903
law 6291
subst 6289 140 5966 6290 6292
subst 6264 6265 6240 6288 6293
refl 5904
law 6295
subst 6263 5903 6240 6294 6296
subst 5909 6241 6175 6262 6297
subst 5909 6175 5911 6239 6298
subst 5909 5911 5906 6173 6299
mp 5907 5908 6300
intro 6301
mp 5901 5902 6302
intro 6303
mp 5895 1266 6304
intro 6305
gen 6306
mp 5875 1266 6307
intro 6308
dne 6309
mp 5886 1266 6310
intro 6311
gen 6312
mp 5878 1266 6313
intro 6314
dne 6315
mp 5871 1266 6316
intro 6317
gen 6318
mp 739 1266 6319
intro 6320
dne 6321
mp 1410 1266 6322
intro 6323
gen 6324
mp 742 1266 6325
intro 6326
dne 6327
intro 6328
intro 6329
gen 6330
gen 6331
gen 6332
gen 6333
mp 765 5863 6334
intro 6335
= 1446 2119
imp 6337 89
all 6338
imp 6339 89
spec 728 0 1266
+ 1 2976
= 6342 6342
spec 6338 0 1266
refl 6342
law 6345
mp 6343 6344 6346
intro 6347
mp 6340 6341 6348
intro 6349
gen 6350
gen 6351
mp 732 6336 6352
intro 6353
imp 368 273
imp 234 6355
all 6356
+ 5520 1
= 6358 5
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 6357 6363
imp 6364 89
imp 6365 89
imp 234 6366
imp 6367 89
imp 6368 89
all 6369
+ 517 117
+ 6371 1
= 6372 5
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
imp 276 6377
imp 6378 89
imp 6379 89
imp 234 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
spec 286 118 1266
spec 6385 5 6386
* 568 5
s 6388
= 567 6389
imp 6390 89
all 6391
imp 6392 89
* 1 6389
+ 6394 132
= 17 6395
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
imp 6393 6400
imp 6401 89
= 174 524
imp 6403 89
all 6404
imp 6405 89
* 173 695
s 6407
= 7 6408
imp 6409 89
all 6410
imp 6411 89
* 1 6408
+ 6413 5
= 882 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6412 6419
imp 6420 89
imp 6421 330
imp 6406 6422
all 6423
all 6424
imp 6425 89
imp 6402 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 704 655
imp 688 6435
all 6436
all 6437
imp 6438 89
all 6439
= 8 369
imp 6441 89
all 6442
imp 6443 89
imp 6444 273
imp 234 6445
all 6446
imp 6421 655
imp 6406 6448
all 6449
all 6450
imp 6451 89
all 6452
imp 6453 89
imp 2690 6454
imp 6447 6455
imp 234 6456
* 173 882
s 6458
= 7 6459
imp 6460 89
all 6461
imp 6462 89
* 1 6459
+ 6464 5
= 885 6465
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 6463 6470
imp 6471 89
imp 6472 655
imp 516 6473
all 6474
all 6475
imp 6476 89
all 6477
imp 6478 89
imp 4677 6479
imp 276 6480
imp 234 6481
all 6482
= 881 526
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
imp 523 6488
imp 6489 89
imp 6490 655
imp 516 6491
all 6492
all 6493
imp 6494 89
all 6495
imp 6496 89
imp 4687 6497
imp 276 6498
imp 234 6499
all 6500
all 6501
spec 668 132 1266
spec 6502 117 6503
spec 6483 17 6504
spec 6457 1 6505
mp 234 6506 1266
mp 6357 6507 1266
= 1725 5520
imp 6509 89
all 6510
imp 6511 89
= 1916 6371
imp 6513 89
all 6514
imp 6515 89
imp 6376 2690
imp 6516 6517
= 1927 17
imp 6519 89
all 6520
imp 6521 89
imp 113 4677
imp 6522 6523
all 6524
spec 130 132 1266
spec 6525 1556 6526
spec 6518 1 6527
= 1556 1556
spec 6510 5 1266
refl 1556
law 6531
mp 6529 6530 6532
intro 6533
mp 6512 6528 6534
mp 6362 6535 1266
mp 1804 6508 6536
* 2779 5
s 6538
= 2726 6539
imp 6540 89
all 6541
imp 6542 89
* 1 6539
+ 6544 369
= 17 6545
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
imp 6543 6550
imp 6551 89
= 174 695
imp 6553 89
all 6554
imp 6555 89
imp 6472 330
imp 6556 6557
all 6558
all 6559
imp 6560 89
imp 6552 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
* 568 117
s 6570
= 567 6571
imp 6572 89
all 6573
imp 6574 89
* 1 6571
+ 6576 132
= 5 6577
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
imp 6575 6582
imp 6583 89
= 7 386
imp 6585 89
all 6586
imp 6587 89
* 1 386
+ 6589 5
= 132 6590
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
imp 6588 6595
imp 6596 89
= 117 6590
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
imp 6588 6602
imp 6603 89
imp 6597 6604
imp 6406 6605
all 6606
all 6607
imp 6608 89
imp 6584 6609
imp 6610 89
imp 6611 89
all 6612
imp 6444 421
imp 234 6614
all 6615
imp 2694 502
imp 234 6617
all 6618
* 2779 132
s 6620
= 174 6621
imp 6622 89
all 6623
imp 6624 89
* 1 6621
+ 6626 17
= 5 6627
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
imp 6625 6632
imp 6633 89
= 369 526
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
imp 523 6639
imp 6640 89
imp 6641 540
imp 6556 6642
all 6643
all 6644
imp 6645 89
imp 6634 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
imp 269 6651
imp 6619 6652
imp 498 6653
imp 269 373
imp 234 6655
all 6656
= 174 389
imp 6658 89
all 6659
imp 6660 89
* 1 389
+ 6662 17
= 5 6663
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
imp 6661 6668
imp 6669 89
= 517 697
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
imp 694 6675
imp 6676 89
= 117 697
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 694 6682
imp 6683 89
imp 6677 6684
imp 516 6685
all 6686
all 6687
imp 6688 89
imp 6670 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 368 6694
imp 6657 6695
imp 364 6696
all 6697
spec 556 1 1266
spec 555 5 6699
spec 6698 117 6700
spec 6654 17 6701
mp 230 6702 1266
mp 6616 6703 1266
= 6372 17
imp 6705 89
all 6706
imp 6707 89
= 118 6371
imp 6709 89
all 6710
imp 6711 89
+ 524 132
= 133 6713
imp 6714 89
all 6715
imp 6716 89
+ 6713 1
= 6718 5
imp 6719 89
all 6720
imp 6721 89
imp 6722 640
imp 6717 6723
imp 113 1804
imp 1729 6725
all 6726
spec 130 17 1266
spec 6727 5520 6728
spec 6724 5 6729
= 5570 5520
spec 6710 369 1266
spec 6001 369 6002
mp 6731 6732 6733
intro 6734
mp 6712 6730 6735
mp 6708 6736 1266
mp 122 6704 6737
* 2793 5
s 6739
= 2780 6740
imp 6741 89
all 6742
imp 6743 89
* 1 6740
+ 6745 517
= 17 6746
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
imp 6744 6751
imp 6752 89
= 174 882
imp 6754 89
all 6755
imp 6756 89
imp 3694 330
imp 6757 6758
all 6759
all 6760
imp 6761 89
imp 6753 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
all 6768
imp 6769 89
spec 6768 1 1266
imp 6421 6604
imp 6406 6772
all 6773
all 6774
imp 6775 89
imp 6584 6776
imp 6777 89
spec 6564 17 1266
mp 6584 1266 1266
= 7 926
imp 6781 89
all 6782
imp 6783 89
+ 931 5
= 369 6785
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 6784 6790
imp 6791 89
= 132 6785
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
imp 6784 6797
imp 6798 89
imp 6792 6799
imp 2472 6800
= 369 697
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
imp 694 6806
imp 6807 89
imp 6677 6808
imp 6757 6809
all 6810
spec 6811 5 1266
spec 6801 1 6812
mp 6406 6813 1266
imp 3416 6792
imp 2472 6815
imp 3694 6677
imp 6757 6817
all 6818
spec 6819 5 1266
spec 6816 1 6820
mp 6406 6821 1266
mp 6421 6822 1266
mp 6597 6814 6823
intro 6824
intro 6825
gen 6826
gen 6827
mp 6775 6780 6828
intro 6829
mp 6778 6779 6830
intro 6831
mp 6566 6771 6832
intro 6833
intro 6834
mp 6608 1266 1266
intro 6836
intro 6837
mp 6610 1266 6838
intro 6839
dne 6840
mp 6608 6835 6841
intro 6842
intro 6780
intro 6844
mp 6610 1266 6845
intro 6846
dne 6847
mp 6584 6843 6848
intro 6849
mp 6611 6850 1266
mp 6770 1266 6851
intro 6852
gen 6853
mp 6613 6738 6854
intro 6855
dne 6856
mp 6569 1266 6857
intro 6858
gen 6859
mp 6440 6537 6860
intro 6861
dne 6862
intro 6863
mp 6362 1266 1266
intro 6865
intro 6866
mp 6364 1266 6867
intro 6868
dne 6869
mp 6362 6864 6870
intro 6871
mp 6357 1266 1266
intro 6873
intro 6874
mp 6364 1266 6875
intro 6876
dne 6877
mp 6357 6872 6878
intro 6879
mp 6365 1266 1266
intro 6881
intro 6882
mp 6367 1266 6883
intro 6884
dne 6885
mp 6365 6880 6886
intro 6887
mp 234 1266 1266
intro 6889
intro 6890
mp 6367 1266 6891
intro 6892
dne 6893
mp 234 6888 6894
intro 6895
mp 6368 6896 1266
mp 6434 1266 6897
intro 6898
gen 6899
mp 6370 6387 6900
intro 6901
dne 6902
gen 6903
gen 6904
gen 6905
gen 6906
mp 721 6354 6907
intro 6908
imp 704 6604
imp 2399 6910
all 6911
all 6912
imp 6913 89
all 6914
imp 6915 89
imp 269 6916
all 6917
= 25 17
imp 6919 89
all 6920
imp 6921 89
spec 6917 5 1266
spec 97 5 1266
mp 6922 6923 6924
intro 6925
= 174 566
imp 6927 89
all 6928
imp 6929 89
imp 6930 6910
all 6931
all 6932
imp 6933 89
all 6934
imp 6935 89
imp 428 6936
imp 6917 6937
all 6938
= 2 17
imp 6940 89
all 6941
imp 6942 89
= 174 0
imp 6944 89
all 6945
imp 6946 89
imp 6947 656
all 6948
all 6949
imp 6950 89
all 6951
imp 6952 89
imp 6943 6953
ind 6917
= 517 6590
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
imp 6588 6960
imp 6961 89
= 0 323
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
imp 312 6967
imp 6968 89
imp 6962 6969
imp 6947 6970
all 6971
all 6972
spec 6951 0 1266
= 174 17
imp 6975 89
all 6976
imp 6977 89
spec 186 5 1266
= 670 0
imp 6980 89
all 6981
imp 6982 89
imp 102 2861
imp 6983 6984
= 567 17
imp 6986 89
all 6987
imp 6988 89
imp 113 2638
imp 6989 6990
all 6991
spec 130 6 1266
spec 6992 0 6993
spec 6985 5 6994
mp 6947 6995 1266
spec 102 5 1266
mp 6943 6996 6997
mp 6978 6979 6998
intro 6999
dne 7000
intro 7001
intro 7002
gen 7003
gen 7004
mp 6973 6974 7005
intro 7006
intro 7007
mp 6954 6955 7008
mp 269 1266 1266
= 174 568
imp 7011 89
all 7012
imp 7013 89
imp 6421 540
imp 7014 7015
all 7016
all 7017
imp 7018 89
all 7019
imp 7020 89
= 524 6785
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
imp 6784 7026
imp 7027 89
imp 7028 89
all 7029
imp 704 89
all 7031
imp 7032 89
= 882 323
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
imp 312 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
all 7043
spec 340 369 1266
spec 7044 132 7045
spec 7033 5 7046
= 174 2779
imp 7048 89
all 7049
imp 7050 89
imp 6472 6684
imp 7051 7052
all 7053
all 7054
imp 7055 89
all 7056
imp 7057 89
= 174 3199
imp 7059 89
all 7060
imp 7061 89
+ 3204 17
= 5 7063
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
imp 7062 7068
imp 7069 89
imp 6808 6684
imp 688 7071
all 7072
all 7073
imp 7074 89
imp 7070 7075
imp 7076 89
imp 7077 89
all 7078
= 59 517
imp 7080 89
all 7081
imp 7082 89
imp 6444 7083
imp 234 7084
all 7085
= 174 3242
imp 7087 89
all 7088
imp 7089 89
+ 3247 17
= 5 7091
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
imp 7090 7096
imp 7097 89
= 517 6414
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
imp 6412 7103
imp 7104 89
= 117 6414
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 6412 7110
imp 7111 89
imp 7105 7112
imp 6406 7113
all 7114
all 7115
imp 7116 89
imp 7098 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 6444 7122
imp 7086 7123
imp 2194 7124
= 221 517
imp 7126 89
all 7127
imp 7128 89
= 59 524
imp 7130 89
all 7131
imp 7132 89
imp 269 7133
imp 234 7134
all 7135
= 174 960
imp 7137 89
all 7138
imp 7139 89
+ 965 17
= 5 7141
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 7140 7146
imp 7147 89
= 524 6465
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
imp 6463 7153
imp 7154 89
= 117 6465
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
imp 6463 7160
imp 7161 89
imp 7155 7162
imp 516 7163
all 7164
all 7165
imp 7166 89
imp 7148 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 2694 7172
imp 7136 7173
imp 7129 7174
all 7175
= 695 526
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
imp 523 7181
imp 7182 89
imp 7183 540
imp 516 7184
all 7185
all 7186
imp 7187 89
imp 512 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 269 7193
imp 505 7194
imp 498 7195
all 7196
all 7197
spec 556 5 1266
spec 7198 117 7199
spec 7176 17 7200
spec 7125 1 7201
mp 364 7202 1266
= 8 524
imp 7204 89
all 7205
imp 7206 89
imp 7207 7083
imp 234 7208
spec 7209 1 1266
mp 234 7210 1266
= 133 517
imp 7212 89
all 7213
imp 7214 89
= 25 369
imp 7216 89
all 7217
imp 7218 89
imp 1804 113
imp 7219 7220
spec 130 1 1266
spec 129 117 7222
spec 7221 369 7223
mp 368 7224 1266
mp 7215 7225 1266
mp 2694 7211 7226
intro 7227
intro 7228
gen 7229
mp 376 7203 7230
= 1927 132
imp 7232 89
all 7233
imp 7234 89
= 25 695
imp 7236 89
all 7237
imp 7238 89
imp 4687 113
imp 7239 7240
spec 129 517 7222
spec 7241 117 7242
= 7 3184
imp 7244 89
all 7245
imp 7246 89
+ 3189 5
= 695 7248
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
imp 7247 7253
imp 7254 89
= 8 695
imp 7256 89
all 7257
imp 7258 89
imp 7255 7259
= 8 882
imp 7261 89
all 7262
imp 7263 89
imp 6421 7264
all 7265
= 885 323
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
imp 312 7271
imp 7272 89
= 8 885
imp 7274 89
all 7275
imp 7276 89
imp 7273 7277
all 7278
all 7279
spec 561 517 1266
spec 7280 369 7281
spec 7266 17 7282
spec 7260 1 7283
mp 7028 7284 1266
mp 7207 7243 7285
mp 7235 7286 1266
mp 368 7231 7287
= 174 2793
imp 7289 89
all 7290
imp 7291 89
imp 3694 7112
imp 7292 7293
all 7294
all 7295
imp 7296 89
all 7297
imp 7298 89
spec 7297 1 1266
= 5 369
imp 7301 89
= 670 524
imp 7303 89
all 7304
imp 7305 89
* 288 695
s 7307
= 7 7308
imp 7309 89
all 7310
imp 7311 89
* 1 7308
+ 7313 5
= 517 7314
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 7312 7319
imp 7320 89
= 132 7314
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
imp 7312 7326
imp 7327 89
imp 7321 7328
imp 7306 7329
= 369 6465
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
imp 6463 7335
imp 7336 89
imp 7155 7337
imp 6556 7338
all 7339
spec 7340 5 1266
spec 7330 1 7341
mp 688 7342 1266
* 288 885
s 7344
= 7 7345
imp 7346 89
all 7347
imp 7348 89
* 1 7345
+ 7350 5
= 881 7351
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
imp 7349 7356
imp 7357 89
imp 7358 7321
imp 7306 7359
imp 3634 7155
imp 6556 7361
all 7362
spec 7363 5 1266
spec 7360 1 7364
mp 688 7365 1266
mp 6472 7366 1266
mp 6808 7343 7367
intro 7368
= 25 517
imp 7370 89
all 7371
imp 7372 89
imp 1122 2861
imp 126 7374
spec 215 5 1266
spec 7375 369 7376
= 670 6
imp 7378 89
all 7379
imp 7380 89
imp 7381 126
spec 257 5 1266
spec 7382 369 7383
mp 7051 7384 1266
mp 7373 7377 7385
mp 7302 7386 1266
mp 688 7369 7387
mp 6684 1266 7388
intro 7389
* 6 695
s 7391
= 174 7392
imp 7393 89
all 7394
imp 7395 89
* 1 7392
+ 7397 17
= 132 7398
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
imp 7396 7403
imp 7404 89
subst 1160 5 369 1266 3064
* 2779 882
s 7407
= 7 7408
imp 7409 89
all 7410
imp 7411 89
* 1 7408
+ 7413 5
= 885 7414
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
imp 7412 7419
imp 7420 89
* 2793 695
s 7422
= 7 7423
imp 7424 89
all 7425
imp 7426 89
* 1 7423
+ 7428 5
= 132 7429
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
imp 7427 7434
imp 7435 89
= 567 7408
imp 7437 89
all 7438
imp 7439 89
+ 7413 132
= 885 7441
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
imp 7440 7446
imp 7447 89
* 2793 885
s 7449
= 2726 7450
imp 7451 89
all 7452
imp 7453 89
* 1 7450
+ 7455 369
= 881 7456
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
imp 7454 7461
imp 7462 89
= 7 7450
imp 7464 89
all 7465
imp 7466 89
+ 7455 5
= 881 7468
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
imp 7467 7473
imp 7474 89
imp 7475 1825
imp 7463 7476
* 3910 881
s 7478
= 174 7479
imp 7480 89
all 7481
imp 7482 89
* 1 7479
+ 7484 17
= 3165 7485
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
imp 7483 7490
imp 7491 89
= 7 7479
imp 7493 89
all 7494
imp 7495 89
+ 7484 5
= 3165 7497
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
imp 7496 7502
imp 7503 89
imp 7504 109
imp 7492 7505
all 7506
= 174 3976
imp 7508 89
all 7509
imp 7510 89
+ 3981 17
= 995 7512
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
imp 7511 7517
imp 7518 89
imp 3989 109
imp 7519 7520
all 7521
all 7522
= 974 467
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
imp 465 7528
imp 7529 89
= 974 622
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 621 7535
imp 7536 89
imp 7537 109
imp 7530 7538
all 7539
all 7540
all 7541
spec 635 882 1266
spec 7542 695 7543
spec 7523 369 7544
spec 7507 117 7545
spec 7477 1 7546
mp 7448 7547 1266
mp 7421 7548 1266
subst 7436 117 1 7549 1266
intro 7550
* 6 885
s 7552
= 174 7553
imp 7554 89
all 7555
imp 7556 89
* 1 7553
+ 7558 17
= 881 7559
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 7557 7564
imp 7565 89
refl 369
law 7567
subst 2238 369 5 7406 7568
subst 7566 5 369 7569 1266
mp 7421 7551 7570
subst 7405 369 5 7406 7571
mp 6684 1266 7572
intro 7573
mp 7302 7390 7574
intro 7575
dne 7576
intro 7577
intro 7578
gen 7579
gen 7580
mp 7055 7300 7581
intro 7582
intro 7583
mp 7074 1266 1266
intro 7585
intro 7586
mp 7076 1266 7587
intro 7588
dne 7589
mp 7074 7584 7590
intro 7591
mp 7070 1266 1266
intro 7593
intro 7594
mp 7076 1266 7595
intro 7596
dne 7597
mp 7070 7592 7598
intro 7599
mp 7077 7600 1266
mp 7299 1266 7601
intro 7602
gen 7603
mp 7079 7288 7604
intro 7605
dne 7606
mp 7058 1266 7607
intro 7608
gen 7609
mp 7030 7047 7610
intro 7611
dne 7612
mp 7021 1266 7613
intro 7614
gen 7615
mp 6915 7010 7616
intro 7617
dne 7618
intro 7619
= 25 173
imp 7621 89
all 7622
imp 7623 89
imp 191 113
imp 7624 7625
spec 129 198 7222
spec 7626 17 7627
spec 107 1 1266
mp 107 7628 7629
mp 428 7630 1266
mp 269 7620 7631
intro 7632
intro 7633
gen 7634
mp 6939 7009 7635
mp 6918 6926 7636
intro 7637
intro 7638
intro 7639
gen 7640
gen 7641
gen 7642
gen 7643
mp 669 6909 7644
intro 7645
+ 475 5
= 7647 369
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
imp 621 7652
imp 7653 89
+ 475 17
= 7655 369
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 465 7660
imp 7661 89
= 670 3199
imp 7663 89
all 7664
imp 7665 89
* 3199 1
+ 7667 117
= 7668 517
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
imp 7666 7673
imp 7674 89
+ 7667 5
= 7676 517
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
imp 3203 7681
imp 7682 89
imp 7683 1121
imp 7675 7684
* 3242 1
+ 7686 17
= 7687 524
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
imp 7090 7692
imp 7693 89
+ 7686 5
= 7695 524
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
imp 3246 7700
imp 7701 89
imp 7702 109
imp 7694 7703
all 7704
= 592 695
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
imp 591 7710
imp 7711 89
= 294 695
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
imp 292 7717
imp 7718 89
imp 7719 109
imp 7712 7720
all 7721
all 7722
spec 611 132 1266
spec 7723 307 7724
spec 7705 5 7725
spec 7685 1 7726
imp 3212 7683
* 519 1
+ 7729 5
= 7730 524
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
imp 523 7735
imp 7736 89
imp 533 7737
all 7738
= 695 323
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
imp 312 7744
imp 7745 89
= 314 695
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
imp 312 7751
imp 7752 89
imp 7746 7753
all 7754
all 7755
spec 616 132 1266
spec 7756 117 7757
spec 7739 17 7758
spec 7728 5 7759
mp 474 7760 1266
mp 7662 7727 7761
spec 7728 1 7759
mp 629 7763 1266
mp 7654 7762 7764
intro 7765
intro 7766
gen 7767
gen 7768
gen 7769
gen 7770
gen 7771
mp 636 7646 7772
intro 7773
mp 312 1266 1266
intro 7775
intro 7776
mp 329 1266 7777
intro 7778
dne 7779
mp 312 1266 7780
mp 327 1266 1266
intro 7782
intro 7783
mp 329 1266 7784
intro 7785
dne 7786
spec 7657 1 1266
* 433 5
+ 7789 17
= 7790 1
subst 2210 132 323 1266 2829
= 7790 42
= 475 466
spec 66 308 1266
spec 7794 1 7795
refl 314
law 7797
subst 7793 313 322 7796 7798
subst 7791 323 132 7792 7799
mp 315 7788 7800
intro 7801
mp 7659 1266 7802
intro 7803
gen 7804
mp 326 7787 7805
intro 7806
dne 7807
mp 318 7781 7808
intro 7809
intro 7810
gen 7811
gen 7812
gen 7813
gen 7814
mp 617 7774 7815
intro 7816
imp 578 89
all 7818
= 117 17
+ 573 17
= 574 7821
= 1784 5795
= 132 117
imp 7823 7824
spec 2821 17 2822
spec 7825 573 7826
* 568 17
+ 7828 132
= 7829 1
= 517 1
* 568 1
+ 7832 117
+ 7828 117
= 7833 7834
imp 269 1121
imp 126 7836
spec 219 5 1266
spec 7837 1 7838
= 670 568
imp 7840 89
all 7841
imp 7842 89
= 567 2779
imp 7844 89
all 7845
imp 7846 89
+ 6388 117
= 7848 517
+ 7832 132
= 7850 517
imp 7851 209
imp 7849 7852
imp 7847 7853
= 2726 2793
imp 7855 89
all 7856
imp 7857 89
+ 6538 132
= 7859 524
* 2779 1
+ 7861 369
= 7862 524
imp 7863 209
imp 7860 7864
imp 7858 7865
all 7866
= 2780 3910
imp 7868 89
all 7869
imp 7870 89
+ 6739 369
= 7872 695
* 2793 1
+ 7874 17
= 7875 695
imp 7876 209
imp 7873 7877
imp 7871 7878
all 7879
all 7880
s 882
= 567 7882
imp 7883 89
all 7884
imp 7885 89
* 3910 5
+ 7887 117
= 7888 882
* 3910 1
+ 7890 17
= 7891 882
imp 7892 209
imp 7889 7893
imp 7886 7894
all 7895
all 7896
all 7897
all 2747
spec 586 369 1266
spec 7899 132 7900
spec 7898 17 7901
spec 7881 117 7902
spec 7867 1 7903
spec 7854 5 7904
mp 7843 7905 1266
mp 578 7906 1266
mp 575 7907 1266
mp 113 7839 7908
= 2726 2779
imp 7910 89
all 7911
imp 7912 89
= 7829 517
= 7833 517
imp 7915 269
imp 7914 7916
imp 7913 7917
= 2780 2793
imp 7919 89
all 7920
imp 7921 89
+ 6538 369
= 7923 524
+ 7861 132
= 7925 524
imp 7926 209
imp 7924 7927
imp 7922 7928
all 7929
= 2794 3910
imp 7931 89
all 7932
imp 7933 89
+ 6739 517
= 7935 695
imp 7936 7877
imp 7934 7937
all 7938
all 7939
spec 7898 117 7901
spec 7940 17 7941
spec 7930 5 7942
spec 7918 1 7943
mp 572 7944 1266
mp 575 7945 1266
mp 578 7946 1266
mp 209 7909 7947
subst 1160 5 1 7948 3064
subst 2996 1 5 7949 2998
refl 7821
law 7951
subst 7835 5 1 7950 7952
= 1 7848
refl 577
law 7955
subst 7954 577 369 1266 7956
subst 7831 577 7821 7953 7957
subst 7830 369 7821 7958 1266
mp 7822 7827 7959
mp 7820 1266 7960
intro 7961
gen 7962
mp 7819 1266 7963
intro 7964
dne 7965
mp 37 1266 7966
intro 7967
gen 7968
mp 595 1266 7969
intro 7970
dne 7971
intro 7972
mp 603 1266 1266
intro 7974
intro 7975
mp 605 1266 7976
intro 7977
dne 7978
mp 603 7973 7979
intro 7980
mp 292 1266 1266
intro 7982
intro 7983
mp 605 1266 7984
intro 7985
dne 7986
mp 292 7981 7987
intro 7988
mp 606 7989 1266
intro 7990
mp 596 1266 1266
intro 7992
intro 7993
mp 598 1266 7994
intro 7995
dne 7996
mp 596 7991 7997
intro 7998
intro 3116
intro 8000
mp 598 1266 8001
intro 8002
dne 8003
mp 591 7999 8004
intro 8005
mp 599 8006 1266
intro 8007
intro 8008
gen 8009
gen 8010
gen 8011
gen 8012
mp 612 7817 8013
intro 8014
s 7829
+ 8016 1
= 8017 7829
imp 8018 89
all 8019
imp 8020 89
spec 186 574 1266
+ 7848 1
= 8023 7829
imp 8024 89
all 8025
imp 8026 89
= 8017 7848
imp 8028 89
all 8029
imp 8030 89
* 2779 117
+ 8032 369
s 8033
+ 8034 1
* 2779 17
+ 8036 132
= 8035 8037
imp 8038 89
all 8039
imp 8040 89
+ 8037 1
= 8042 5
imp 8043 89
all 8044
imp 8045 89
= 8035 5
imp 8047 89
all 8048
imp 8049 89
imp 8046 8050
imp 8041 8051
* 2793 132
+ 8053 517
s 8054
+ 8055 1
= 8056 17
imp 8057 89
all 8058
imp 8059 89
= 8056 5
imp 8061 89
all 8062
imp 8063 89
imp 113 8064
imp 8060 8065
all 8066
s 574
spec 130 8068 1266
spec 8067 577 8069
spec 8052 574 8070
+ 7828 568
+ 8072 1
= 8073 7848
imp 8074 89
all 8075
imp 8076 89
= 8017 8072
imp 8078 89
all 8079
imp 8080 89
+ 8032 2779
= 8035 8082
imp 8083 89
all 8084
imp 8085 89
+ 8082 1
= 8087 5
imp 8088 89
all 8089
imp 8090 89
imp 8091 8050
imp 8086 8092
+ 573 566
spec 8067 8094 8069
spec 8093 577 8095
+ 7828 566
+ 8097 1
= 8098 8072
imp 8099 89
all 8100
imp 8101 89
= 8017 8097
imp 8103 89
all 8104
imp 8105 89
+ 8032 568
= 8035 8107
imp 8108 89
all 8109
imp 8110 89
+ 8107 1
= 8112 5
imp 8113 89
all 8114
imp 8115 89
imp 8116 8050
imp 8111 8117
+ 573 288
spec 8067 8119 8069
spec 8118 8094 8120
= 8068 8119
= 8016 1
imp 8123 8050
spec 115 8068 1266
spec 8124 8119 8125
= 1 8097
addS 573 117
law 8128
refl 8119
law 8130
subst 8127 8119 8068 8129 8131
mp 8122 8126 8132
mp 8106 8121 8133
+ 7828 1
= 8135 7828
imp 8136 89
all 8137
imp 8138 89
+ 8032 1
= 8140 8032
imp 8141 89
all 8142
imp 8143 89
+ 8032 5
= 8112 8145
imp 8146 89
all 8147
imp 8148 89
imp 2889 8149
imp 8144 8150
+ 8053 1
= 8152 8053
imp 8153 89
all 8154
imp 8155 89
+ 8053 17
+ 8157 1
+ 8053 5
= 8158 8159
imp 8160 89
all 8161
imp 8162 89
imp 113 8163
imp 8156 8164
all 8165
* 3910 369
+ 8167 1
= 8168 117
imp 8169 89
all 8170
imp 8171 89
+ 8167 17
+ 8173 1
= 8174 140
imp 8175 89
all 8176
imp 8177 89
imp 113 8178
imp 8172 8179
all 8180
all 8181
spec 149 573 1266
spec 8182 573 8183
spec 8166 288 8184
spec 8151 566 8185
spec 97 573 1266
mp 8139 8186 8187
mp 572 8188 1266
mp 8102 8134 8189
mp 8081 8096 8190
+ 6388 1
= 8192 7848
imp 8193 89
all 8194
imp 8195 89
= 8073 6388
imp 8197 89
all 8198
imp 8199 89
= 8087 8036
imp 8201 89
all 8202
imp 8203 89
+ 8036 1
= 8205 5
imp 8206 89
all 8207
imp 8208 89
imp 8209 8091
imp 8204 8210
+ 8053 2793
+ 8212 1
= 8213 17
imp 8214 89
all 8215
imp 8216 89
= 8213 5
imp 8218 89
all 8219
imp 8220 89
imp 113 8221
imp 8217 8222
all 8223
spec 130 8094 1266
spec 8224 576 8225
spec 8211 577 8226
* 568 173
+ 8228 1
= 8229 6388
imp 8230 89
all 8231
imp 8232 89
= 8073 8228
imp 8234 89
all 8235
imp 8236 89
* 2779 288
= 8087 8238
imp 8239 89
all 8240
imp 8241 89
+ 8238 1
= 8243 5
imp 8244 89
all 8245
imp 8246 89
imp 8247 8091
imp 8242 8248
* 566 6
spec 8224 8250 8225
spec 8249 576 8251
= 8094 8250
= 8072 1
imp 8254 8091
spec 115 8094 1266
spec 8255 8250 8256
= 1 8228
mulS 566 5
law 8259
refl 8250
law 8261
subst 8258 8250 8094 8260 8262
mp 8253 8257 8263
mp 8237 8252 8264
= 2726 568
imp 8266 89
all 8267
imp 8268 89
= 2780 2779
imp 8270 89
all 8271
imp 8272 89
= 8243 6538
imp 8274 89
all 8275
imp 8276 89
imp 2861 8277
imp 8273 8278
= 2794 2793
imp 8280 89
all 8281
imp 8282 89
* 2793 17
+ 8284 1
= 8285 6739
imp 8286 89
all 8287
imp 8288 89
imp 113 8289
imp 8283 8290
all 8291
+ 3910 1
= 8293 117
imp 8294 89
all 8295
imp 8296 89
* 3910 17
+ 8298 1
= 8299 153
imp 8300 89
all 8301
imp 8302 89
imp 113 8303
imp 8297 8304
all 8305
all 8306
spec 162 566 1266
spec 8307 566 8308
spec 8292 6 8309
spec 8279 1 8310
spec 97 566 1266
mp 8269 8311 8312
mp 191 8313 1266
mp 8233 8265 8314
mp 8200 8227 8315
= 577 577
spec 8194 17 1266
mp 8317 8318 7956
intro 8319
mp 8196 8316 8320
mp 8077 8191 8321
mp 8031 8071 8322
= 577 574
= 7848 1
imp 8325 8046
spec 115 577 1266
spec 8326 574 8327
= 1 7829
refl 574
law 8330
subst 8329 574 369 1266 8331
subst 8325 369 574 8332 1266
mp 8324 8328 8333
mp 8027 8323 8334
mp 8021 8022 8335
intro 8336
imp 209 89
spec 564 1 1266
spec 563 5 8339
mp 8338 8340 1266
mp 191 8337 8341
intro 8342
dne 8343
intro 8344
intro 8345
intro 8346
gen 8347
gen 8348
gen 8349
gen 8350
gen 8351
gen 8352
mp 587 8015 8353
intro 8354
imp 2996 89
spec 215 1 1266
spec 214 5 8357
mp 209 8358 1965
imp 1121 126
spec 115 5 1266
spec 8360 1 8361
subst 2996 1 5 1266 2998
mp 109 8362 8363
mp 113 1266 8364
intro 8365
mp 8356 8359 8366
intro 8367
gen 8368
gen 8369
mp 565 8355 8370
intro 8371
+ 5 322
= 8373 132
spec 7217 322 1266
* 5 433
+ 17 8376
= 8377 1
spec 1666 322 1667
subst 8378 323 132 7792 8379
mp 8374 8375 8380
intro 8381
mp 7219 1266 8382
intro 8383
gen 8384
mp 326 7787 8385
intro 8386
dne 8387
intro 8388
gen 8389
gen 8390
gen 8391
gen 8392
mp 562 8372 8393
intro 8394
s 2771
* 8396 1
* 3199 17
s 8398
= 8397 8399
imp 8400 89
all 8401
imp 8402 89
imp 1072 8403
all 8404
imp 8405 89
all 8406
imp 209 373
imp 234 8408
all 8409
* 6 517
s 8411
* 8412 1
* 926 17
s 8414
= 8413 8415
imp 8416 89
all 8417
imp 8418 89
imp 428 8419
all 8420
imp 8421 89
all 8422
imp 8423 89
imp 8410 8424
imp 364 8425
spec 447 17 1266
spec 8426 5 8427
mp 498 8428 1266
mp 505 8429 1266
+ 3204 117
= 5 8431
imp 8432 89
all 8433
imp 8434 89
imp 8435 89
imp 7666 8436
imp 8437 89
imp 704 6684
imp 688 8439
all 8440
all 8441
imp 8442 89
imp 8438 8443
imp 8444 89
imp 8445 89
all 8446
imp 8447 89
s 7789
* 432 369
+ 8450 17
* 8449 8451
+ 369 8452
= 8453 467
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
imp 465 8458
imp 8459 89
* 3242 117
s 8461
* 3241 524
+ 8463 132
* 8462 8464
+ 524 8465
= 8466 526
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
imp 523 8471
imp 8472 89
imp 533 8473
imp 516 8474
all 8475
all 8476
imp 8477 89
imp 8460 8478
imp 8479 89
s 313
* 307 132
+ 8482 5
* 8481 8483
+ 132 8484
spec 8446 8485 1266
= 25 432
imp 8487 89
all 8488
imp 8489 89
imp 126 7381
spec 180 5 1266
spec 8491 307 8492
= 133 432
imp 8494 89
all 8495
imp 8496 89
= 25 132
imp 8498 89
all 8499
imp 8500 89
imp 1804 126
imp 2682 8502
= 133 17
imp 8504 89
all 8505
imp 8506 89
imp 113 640
imp 8507 8508
all 8509
spec 130 5 1266
spec 8510 117 8511
spec 8503 307 8512
mp 8501 8513 1266
+ 910 1
= 8515 432
imp 8516 89
all 8517
imp 8518 89
= 133 910
imp 8520 89
all 8521
imp 8522 89
* 51 369
= 1725 8524
imp 8525 89
all 8526
imp 8527 89
+ 8524 1
= 8529 5
imp 8530 89
all 8531
imp 8532 89
imp 8533 1804
imp 8528 8534
= 1916 17
imp 8536 89
all 8537
imp 8538 89
imp 113 2690
imp 8539 8540
all 8541
* 51 117
spec 130 117 1266
spec 8542 8543 8544
spec 8535 307 8545
= 117 8543
spec 1826 8543 1827
= 1 910
spec 56 117 1266
refl 8543
law 8551
subst 8549 8543 117 8550 8552
mp 8547 8548 8553
mp 8523 8546 8554
= 133 132
imp 8556 89
all 8557
imp 8558 89
= 8529 573
imp 8560 89
all 8561
imp 8562 89
imp 1804 8563
imp 2634 8564
= 221 568
imp 8566 89
all 8567
imp 8568 89
* 51 17
+ 8570 1
= 8571 6388
imp 8572 89
all 8573
imp 8574 89
imp 113 8575
imp 8569 8576
all 8577
= 8571 153
imp 8579 89
all 8580
imp 8581 89
imp 113 8582
imp 498 8583
all 8584
all 8585
spec 162 51 1266
spec 8586 173 8587
spec 8578 117 8588
spec 8565 117 8589
spec 225 17 1266
mp 2630 8590 8591
spec 97 117 1266
mp 8559 8592 8593
mp 8519 8555 8594
mp 8497 8514 8595
mp 8490 8493 8596
mp 465 1266 8597
* 1 8483
+ 8599 132
* 8600 308
+ 8601 5
= 8485 8602
spec 8455 8600 1266
s 475
* 8605 8451
+ 369 8606
* 1 8451
+ 8608 369
* 8609 433
+ 8610 17
= 8607 8611
s 7667
* 3198 517
+ 8614 5
* 8613 8615
+ 517 8616
* 1 8615
+ 8618 517
* 8619 3199
+ 8620 5
= 8617 8621
all 8622
s 7686
* 3241 17
+ 8625 5
* 8624 8626
+ 17 8627
* 1 8626
+ 8629 17
* 8630 3242
+ 8631 5
= 8628 8632
all 8633
all 8634
spec 460 307 1266
spec 8635 132 8636
spec 8623 5 8637
spec 8612 1 8638
mp 8603 8604 8639
intro 8640
mp 8457 8598 8641
intro 8642
mp 8460 1266 8643
= 7729 8465
imp 8645 89
all 8646
imp 8647 89
= 695 7141
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
imp 7140 8653
imp 8654 89
* 960 1
= 8656 5
imp 8657 89
all 8658
imp 8659 89
+ 695 5
= 8661 7141
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
imp 7140 8666
imp 8667 89
imp 8660 8668
imp 8655 8669
+ 8614 117
* 8399 8671
* 566 695
s 8673
= 174 8674
imp 8675 89
all 8676
imp 8677 89
* 1 8674
+ 8679 17
= 882 8680
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
imp 8678 8685
imp 8686 89
* 8674 1
= 8688 5
imp 8689 89
all 8690
imp 8691 89
+ 882 5
= 8693 8680
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
imp 8678 8698
imp 8699 89
imp 8692 8700
imp 8687 8701
all 8702
* 945 1
= 8704 5
imp 8705 89
all 8706
imp 8707 89
+ 885 5
= 8709 951
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
imp 949 8714
imp 8715 89
imp 8708 8716
imp 958 8717
all 8718
all 8719
+ 881 5
= 8721 467
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
imp 465 8726
imp 8727 89
imp 479 8728
imp 3427 8729
all 8730
all 8731
all 8732
spec 493 517 1266
spec 8733 369 8734
spec 8720 5 8735
spec 8703 1 8736
spec 8670 8672 8737
mp 533 8738 1266
= 7729 8462
imp 8740 89
all 8741
imp 8742 89
* 2779 524
s 8744
* 8745 132
s 8746
= 8656 8747
imp 8748 89
all 8749
imp 8750 89
* 8747 5
= 8656 8752
imp 8753 89
all 8754
imp 8755 89
imp 8751 8756
= 8688 17
imp 8758 89
all 8759
imp 8760 89
= 8688 69
imp 8762 89
all 8763
imp 8764 89
imp 8761 8765
all 8766
spec 254 8396 1266
spec 8767 8399 8768
spec 8757 8671 8769
* 6 524
s 8771
* 8772 1
= 8773 8747
imp 8774 89
all 8775
imp 8776 89
imp 2198 8777
spec 8778 5 1266
mp 516 8779 1266
mp 8743 8770 8780
mp 8648 8739 8781
intro 8782
intro 8783
gen 8784
gen 8785
mp 8477 8644 8786
intro 8787
mp 8480 8486 8788
intro 8789
mp 8448 1266 8790
intro 8791
gen 8792
mp 8407 8430 8793
intro 8794
dne 8795
intro 8796
intro 8797
intro 8798
gen 8799
gen 8800
gen 8801
gen 8802
mp 557 8395 8803
intro 8804
mp 465 1266 1266
intro 8806
intro 8807
mp 473 1266 8808
intro 8809
dne 8810
mp 465 1266 8811
mp 471 1266 1266
intro 8813
intro 8814
mp 473 1266 8815
intro 8816
dne 8817
= 5518 8431
imp 8819 89
all 8820
imp 8821 89
= 7667 17
imp 8823 89
all 8824
+ 524 117
+ 3247 132
= 8826 8827
imp 8828 89
all 8829
imp 8830 89
* 8 3199
+ 8832 117
= 5518 8833
spec 8829 8 1266
* 18 3242
+ 8836 132
= 5795 8837
* 5 3199
+ 8839 117
= 1 524
refl 517
law 8842
subst 8841 517 8840 1266 8843
* 17 3242
+ 8845 132
+ 8846 1
= 8847 8837
* 3242 5
= 1 8849
refl 7667
law 8851
subst 8850 7667 17 1266 8852
subst 1133 17 7667 8853 1692
+ 8846 8849
= 8855 1
* 1 4992
* 5 4992
+ 5164 117
+ 8858 8859
+ 5 8860
+ 2890 8861
+ 8857 8862
+ 1 8863
= 1 8837
= 8837 1
+ 8858 5164
+ 5 8867
+ 2890 8868
+ 8857 8869
+ 1 8870
+ 8871 117
* 369 517
* 5 8873
* 17 8873
+ 8875 5167
+ 17 8876
+ 5051 8877
+ 8874 8878
+ 5 8879
+ 8880 132
= 8881 1
+ 8870 117
+ 1 8883
+ 8879 132
+ 5 8885
= 8886 8
= 8885 1
+ 8869 117
+ 8857 8889
+ 8878 132
+ 8874 8891
+ 8874 1
= 8892 8893
= 8891 1
+ 8868 117
+ 2890 8896
+ 8877 132
+ 5051 8898
= 8899 5130
= 8898 1
+ 8867 117
+ 5 8902
+ 8876 132
+ 17 8904
= 8905 25
+ 8876 1
+ 8875 5206
= 8907 8908
* 517 524
* 117 8910
+ 8911 5
+ 8912 1
+ 8911 8
= 8913 8914
all 8915
spec 23 8858 1266
spec 8916 5164 8917
spec 8909 117 8918
refl 8903
law 8920
subst 8906 8902 8860 8919 8921
+ 8877 1
+ 17 8907
= 8923 8924
+ 117 8
= 164 8926
all 8927
spec 23 5 1266
spec 8928 8867 8929
spec 8925 117 8930
subst 8901 8903 8861 8922 8931
refl 8897
law 8933
subst 8900 8896 8861 8932 8934
+ 8878 1
+ 5051 8923
= 8936 8937
spec 5790 8868 5791
spec 8938 117 8939
subst 8895 8897 8862 8935 8940
refl 8890
law 8942
subst 8894 8889 8862 8941 8943
+ 8879 1
+ 8874 8936
= 8945 8946
* 17 8910
+ 8948 5
+ 8949 1
+ 8948 8
= 8950 8951
all 8952
spec 23 8857 1266
spec 8953 8869 8954
spec 8947 117 8955
subst 8888 8890 8863 8944 8956
refl 8884
law 8958
subst 8887 8883 8863 8957 8959
+ 8880 1
+ 5 8945
= 8961 8962
spec 23 1 1266
spec 22 8870 8964
spec 8963 117 8965
subst 8882 8884 8864 8960 8966
= 8837 1784
= 8836 1
+ 4992 369
+ 51 8970
* 13 8971
+ 8873 517
+ 51 8973
* 1636 8974
= 8975 1
+ 8857 2890
+ 1 8977
+ 8978 8868
+ 8874 5051
+ 5 8980
+ 8981 8877
= 8982 1
+ 8977 8868
+ 1 8984
+ 8980 8877
+ 5 8986
= 8987 8
+ 8980 1
+ 8874 5130
= 8989 8990
spec 8953 2890 8954
spec 8991 8868 8992
refl 8985
law 8994
subst 8988 8984 8870 8993 8995
+ 8981 1
+ 5 8989
= 8997 8998
spec 22 8977 8964
spec 8999 8868 9000
subst 8983 8985 8871 8996 9001
* 1 8971
* 5 8971
+ 9003 9004
* 5 8974
* 17 8974
+ 9006 9007
= 9008 1
+ 8978 9004
+ 8981 9007
= 9011 8997
= 9007 1
* 5 51
* 5 8970
+ 9014 9015
* 17 51
* 17 8973
+ 9017 9018
= 9019 1
+ 5 9015
+ 17 9018
= 9022 25
+ 8873 1
* 17 9024
+ 8875 70
= 9025 9026
* 117 8
+ 153 243
= 9028 9029
all 9030
spec 74 5 1266
spec 9031 4992 9032
spec 9027 369 9033
refl 9021
law 9035
subst 9023 9015 8867 9034 9036
+ 1 9018
= 9019 9038
spec 53 5 1266
refl 9016
law 9041
subst 9039 9014 5 9040 9042
subst 9020 9021 8868 9037 9043
* 17 221
+ 9017 70
= 9045 9046
spec 9031 51 9032
spec 9047 8970 9048
subst 9013 9016 8868 9044 9049
refl 9010
law 9051
subst 9012 9004 8868 9050 9052
+ 1 9007
= 9008 9054
= 9006 1
* 1 8970
+ 52 9057
* 5 8973
+ 9014 9059
= 9060 1
+ 1 9057
+ 5 9059
= 9063 8
* 5 9024
+ 8874 59
= 9065 9066
spec 74 1 1266
spec 73 4992 9068
spec 9067 369 9069
refl 9062
law 9071
subst 9064 9057 8977 9070 9072
+ 1 9059
= 9060 9074
spec 53 1 1266
refl 9058
law 9077
subst 9075 52 1 9076 9078
subst 9061 9062 8978 9073 9079
* 5 221
+ 9014 59
= 9081 9082
spec 73 51 9068
spec 9083 8970 9084
subst 9056 9058 8978 9080 9085
refl 9005
law 9087
subst 9055 9003 8978 9086 9088
subst 9009 9010 8979 9053 9089
* 1636 1
+ 59 70
= 9091 9092
spec 80 1 1266
spec 79 5 9094
spec 9093 8971 9095
subst 8976 9005 8979 9090 9096
subst 8976 8979 8871 9002 9097
* 13 3199
* 1636 3242
= 9100 9091
= 3242 1
+ 8970 51
+ 8973 51
= 9104 1
+ 51 369
+ 4992 9106
+ 8873 221
+ 51 9024
= 9108 9109
+ 8910 8
+ 8910 1
+ 5 9112
= 9111 9113
all 9114
spec 34 4992 1266
spec 9115 51 9116
spec 9110 369 9117
+ 369 51
+ 4992 9119
+ 517 51
+ 8873 9121
= 9122 9024
spec 6073 51 6074
refl 9120
law 9125
subst 9123 9119 9106 9124 9126
+ 8973 1
+ 8873 1916
= 9128 9129
+ 8910 5
+ 9131 1
= 9132 9111
all 9133
spec 23 4992 1266
spec 9134 369 9135
spec 9130 51 9136
subst 9105 9120 9107 9127 9137
subst 9105 9107 8971 9118 9138
s 8970
= 1 9104
+ 8970 0
s 9142
+ 8973 0
s 9144
= 9145 198
add0 8970
law 9147
refl 9143
law 9149
subst 9146 9142 8970 9148 9150
addS 8970 0
law 9152
subst 9105 9143 9140 9151 9153
refl 9103
law 9155
subst 9141 9103 9140 9154 9156
= 3242 198
= 3241 1
+ 51 132
* 9160 369
* 9106 517
= 9162 1
+ 369 4992
spec 6073 4992 6074
+ 8524 4992
+ 895 8873
+ 1 8873
= 9167 9168
spec 56 369 1266
refl 9166
law 9171
subst 9169 8524 369 9170 9172
* 9106 1
+ 55 735
= 9174 9175
+ 51 5
* 9177 1
+ 55 59
= 9178 9179
all 9180
spec 80 51 1266
spec 9181 132 9182
spec 9176 369 9183
subst 9163 9166 9164 9173 9184
subst 9163 9164 8970 9165 9185
= 3241 5043
= 568 1
+ 132 51
spec 5215 51 5216
= 1 9119
= 9119 1
+ 132 0
s 9193
+ 369 0
s 9195
= 9196 198
add0 132
law 9198
refl 9194
law 9200
subst 9197 9193 132 9199 9201
addS 132 0
law 9203
subst 9192 9194 566 9202 9204
refl 9189
law 9206
subst 9191 9189 566 9205 9207
subst 9188 9189 9160 9190 9208
refl 3198
law 9210
subst 9187 566 9160 9209 9211
subst 9159 9161 8970 9186 9212
refl 3199
law 9214
subst 9158 3198 8970 9213 9215
subst 9102 9140 9103 9157 9216
subst 9102 9103 8971 9139 9217
refl 9099
law 9219
subst 9101 3199 8971 9218 9220
= 8836 3247
refl 8832
law 9223
subst 9222 8 13 1668 9224
subst 8969 9099 8972 9221 9225
subst 8969 8972 8871 9098 9226
refl 8833
law 9228
subst 8968 8832 8871 9227 9229
subst 8866 8872 8864 8967 9230
subst 8865 8833 8864 9231 9229
+ 8861 8978
+ 5167 132
+ 8875 9234
+ 17 9235
+ 9236 8981
= 9237 1
+ 2890 8860
+ 8857 9239
+ 1 9240
+ 5 9241
+ 5051 9235
+ 8874 9243
+ 5 9244
+ 17 9245
= 9246 1
+ 5 9240
+ 1 9248
+ 17 9244
+ 5 9250
= 9251 8
= 9250 1
+ 5 9239
+ 8857 9254
+ 17 9243
+ 8874 9256
= 9257 8893
+ 17 5130
+ 5051 25
= 9259 9260
+ 5 118
= 8926 9262
all 9263
spec 34 5 1266
spec 9264 2890 9265
spec 9261 8860 9266
refl 9255
law 9268
subst 9258 9254 8862 9267 9269
+ 17 8893
+ 8874 25
= 9271 9272
spec 9264 8857 9265
spec 9273 9239 9274
subst 9253 9255 8863 9270 9275
refl 9249
law 9277
subst 9252 9248 8863 9276 9278
spec 9264 1 9265
spec 32 9240 9280
subst 9247 9249 8864 9279 9281
+ 8860 8978
+ 5 9283
+ 9235 8981
+ 17 9285
= 9286 25
= 9285 1
+ 2890 8859
+ 8857 9289
+ 1 9290
+ 8858 9291
+ 5051 9234
+ 8874 9293
+ 5 9294
+ 8875 9295
= 9296 1
+ 8858 9290
+ 1 9298
+ 8875 9294
+ 5 9300
= 9301 8
= 9300 1
+ 8858 9289
+ 8857 9304
+ 8875 9293
+ 8874 9306
= 9307 8893
+ 8875 5130
+ 8875 1
+ 5051 9310
= 9309 9311
+ 8911 1
+ 5 9313
= 8914 9314
all 9315
spec 34 8858 1266
spec 9316 2890 9317
spec 9312 8859 9318
refl 9305
law 9320
subst 9308 9304 9239 9319 9321
+ 8875 8893
+ 8874 9310
= 9323 9324
spec 9316 8857 9317
spec 9325 9289 9326
subst 9303 9305 9240 9322 9327
refl 9299
law 9329
subst 9302 9298 9240 9328 9330
+ 8875 8
+ 5 9310
= 9332 9333
spec 9316 1 9317
spec 9334 9290 9335
subst 9297 9299 9241 9331 9336
+ 8859 8978
+ 8858 9338
+ 9234 8981
+ 8875 9340
= 9341 9310
= 9340 1
+ 8857 5090
+ 1 9344
+ 5164 9345
+ 8874 5092
+ 5 9347
+ 5167 9348
= 9349 1
+ 5164 9344
+ 1 9351
+ 5167 9347
+ 5 9353
= 9354 8
= 9353 1
+ 5164 5090
+ 8857 9357
+ 5167 5092
+ 8874 9359
= 9360 8893
+ 5167 5130
+ 5051 5206
= 9362 9363
+ 5407 1
+ 5 9365
= 5822 9366
all 9367
spec 34 5164 1266
spec 9368 2890 9369
spec 9364 117 9370
refl 9358
law 9372
subst 9361 9357 9289 9371 9373
+ 5167 8893
+ 8874 5206
= 9375 9376
spec 9368 8857 9369
spec 9377 5090 9378
subst 9356 9358 9290 9374 9379
refl 9352
law 9381
subst 9355 9351 9290 9380 9382
+ 5167 8
+ 5 5206
= 9384 9385
spec 9368 1 9369
spec 9386 9344 9387
subst 9350 9352 9291 9383 9388
+ 117 8978
+ 5164 9390
+ 132 8981
+ 5167 9392
= 9393 5206
= 9392 1
+ 117 8977
+ 1 9396
+ 132 8980
+ 5 9398
= 9399 8
= 9398 1
+ 8857 5144
+ 8874 5662
= 9403 8893
refl 9402
law 9405
subst 9404 5144 5090 5145 9406
+ 132 8893
+ 8874 133
= 9408 9409
+ 369 8
+ 5 1725
= 9411 9412
all 9413
spec 34 117 1266
spec 9414 8857 9415
spec 9410 2890 9416
subst 9401 9402 9344 9407 9417
refl 9397
law 9419
subst 9400 9396 9344 9418 9420
spec 9414 1 9415
spec 5656 8977 9422
subst 9395 9397 9345 9421 9423
refl 9391
law 9425
subst 9394 9390 9345 9424 9426
+ 9234 1
+ 5167 133
= 9428 9429
spec 5824 117 5825
spec 9430 8978 9431
subst 9343 9391 9346 9427 9432
subst 9343 9346 9291 9389 9433
refl 9339
law 9435
subst 9342 9338 9291 9434 9436
+ 9235 1
+ 8875 9428
= 9438 9439
spec 8916 8859 8917
spec 9440 8978 9441
subst 9288 9339 9292 9437 9442
subst 9288 9292 9241 9337 9443
refl 9284
law 9445
subst 9287 9283 9241 9444 9446
+ 9236 1
+ 17 9438
= 9448 9449
spec 8928 8860 8929
spec 9450 8978 9451
subst 9238 9284 9242 9447 9452
subst 9238 9242 8864 9282 9453
+ 8861 7667
+ 9236 8849
= 9456 9448
= 8849 1
* 8971 1
* 8974 5
= 9460 1
* 8970 1
+ 55 9462
* 51 5
* 8973 5
+ 9464 9465
= 9466 1
+ 1 9462
+ 5 9465
= 9469 8
= 9465 1
* 4992 1
+ 9472 735
* 8873 5
+ 9474 797
= 9475 1
+ 8857 735
+ 8874 797
= 9478 8893
refl 9477
law 9480
subst 9479 735 2890 5061 9481
= 9475 1985
= 9474 1
* 132 2890
* 369 5051
= 9486 1
* 1605 369
* 5164 1
* 5 735
= 9489 9490
spec 85 132 5055
spec 9491 369 9492
* 1226 369
* 733 517
= 9495 5043
spec 5390 1 5391
refl 9494
law 9498
subst 9496 1226 1605 9497 9499
= 1 9495
* 733 1
* 369 59
= 9502 9503
all 5068
spec 86 132 1266
spec 9505 1 9506
spec 9504 369 9507
subst 9501 9494 9485 9508 9499
subst 9487 9494 9488 9500 9509
subst 9487 9488 8857 9493 9510
* 132 735
* 369 797
= 9513 735
refl 9512
law 9515
subst 9514 735 2890 5061 9516
* 8873 1
* 369 799
= 9518 9519
spec 9505 369 9506
spec 9520 1 9521
subst 9484 9512 9485 9517 9522
subst 9484 9485 8857 9511 9523
refl 9473
law 9525
subst 9483 9472 8857 9524 9526
subst 9476 9477 8977 9482 9527
* 8973 1
+ 9518 799
= 9529 9530
* 9131 1
* 8910 1
+ 9533 59
= 9532 9534
all 9535
spec 80 4992 1266
spec 9536 369 9537
spec 9531 1 9538
subst 9471 9473 8977 9528 9539
refl 9468
law 9541
subst 9470 9462 8977 9540 9542
+ 1 9465
= 9466 9544
spec 56 1 1266
refl 9463
law 9547
subst 9545 55 1 9546 9548
subst 9467 9468 8978 9543 9549
* 8974 1
+ 55 9529
= 9551 9552
spec 9181 8970 9182
spec 9553 1 9554
subst 9461 9463 8978 9550 9555
= 8849 64
subst 9557 3199 8971 9218 8852
subst 9458 9459 8978 9556 9558
refl 9455
law 9560
subst 9457 7667 8978 9559 9561
+ 1 8849
= 8855 9563
= 8846 1
= 8846 1784
= 8845 1
= 8845 70
refl 8839
law 9569
subst 9568 3199 8971 9218 9570
subst 9567 9004 8868 9050 9571
refl 8840
law 9573
subst 9566 8839 8868 9572 9574
subst 9565 8896 8861 8932 9575
+ 8840 7667
refl 9577
law 9578
subst 9564 8840 8861 9576 9579
subst 8856 9455 9233 9562 9580
subst 8856 9233 8864 9454 9581
subst 8856 8864 8833 9232 9582
subst 8848 7667 17 8854 9583
subst 8838 8840 517 8844 9584
mp 8834 8835 9585
intro 9586
mp 8831 1266 9587
intro 9588
gen 9589
mp 8825 1266 9590
intro 9591
dne 9592
mp 8822 1266 9593
intro 9594
gen 9595
mp 470 8818 9596
intro 9597
dne 9598
mp 484 8812 9599
intro 9600
intro 9601
intro 9602
gen 9603
gen 9604
gen 9605
gen 9606
gen 9607
mp 494 8805 9608
intro 9609
* 671 1105
+ 117 9611
= 9612 1
* 1 5037
* 1 850
* 117 117
* 17 9616
* 1 9617
+ 17 850
+ 5 9619
+ 9618 9620
+ 9615 9621
+ 9614 9622
+ 64 9623
* 5 1105
+ 9625 117
* 9626 566
+ 9627 17
= 1 9628
= 9628 1
+ 9618 9619
+ 9615 9631
+ 9614 9632
+ 64 9633
+ 9634 5
* 5 848
* 5 4981
* 132 132
* 117 9638
* 5 9639
+ 117 4981
+ 9640 9641
+ 9637 9642
+ 9636 9643
+ 5178 9644
+ 9645 17
= 9646 1
+ 9633 5
+ 64 9648
+ 9644 17
+ 5178 9650
+ 5178 1
= 9651 9652
= 9650 1
+ 9632 5
+ 9614 9655
+ 9643 17
+ 9636 9657
+ 9636 1
= 9658 9659
= 9657 1
+ 9631 5
+ 9615 9662
+ 9642 17
+ 9637 9664
+ 9637 1
= 9665 9666
= 9664 1
+ 9619 5
+ 9618 9669
+ 9641 17
+ 9640 9671
+ 9640 1
= 9672 9673
= 9671 1
+ 5 850
+ 17 9676
+ 117 25
+ 17 118
= 9678 9679
spec 5657 5 5658
spec 9680 850 9681
+ 850 5
+ 17 9683
+ 4981 17
+ 117 9685
= 9686 118
spec 5031 5 5032
refl 9684
law 9689
subst 9687 9683 9676 9688 9690
+ 9641 1
+ 117 5029
= 9692 9693
spec 5671 850 5672
spec 9694 5 9695
subst 9675 9684 9677 9691 9696
subst 9675 9677 9620 9682 9697
refl 9670
law 9699
subst 9674 9669 9620 9698 9700
+ 9642 1
+ 9640 9692
= 9702 9703
* 369 369
* 132 9705
* 17 9706
+ 9707 5
+ 9708 1
+ 9707 8
= 9709 9710
all 9711
spec 23 9618 1266
spec 9712 9619 9713
spec 9704 5 9714
subst 9668 9670 9621 9701 9715
refl 9663
law 9717
subst 9667 9662 9621 9716 9718
+ 9643 1
+ 9637 9702
= 9720 9721
* 17 4992
+ 9723 5
+ 9724 1
+ 9723 8
= 9725 9726
all 9727
spec 23 9615 1266
spec 9728 9631 9729
spec 9722 5 9730
subst 9661 9663 9622 9719 9731
refl 9656
law 9733
subst 9660 9655 9622 9732 9734
+ 9644 1
+ 9636 9720
= 9736 9737
* 17 4979
+ 9739 5
+ 9740 1
+ 9739 8
= 9741 9742
all 9743
spec 23 9614 1266
spec 9744 9632 9745
spec 9738 5 9746
subst 9654 9656 9623 9735 9747
refl 9649
law 9749
subst 9653 9648 9623 9748 9750
+ 9645 1
+ 5178 9736
= 9752 9753
+ 9683 1
+ 850 8
= 9755 9756
all 9757
spec 23 64 1266
spec 9758 9633 9759
spec 9754 5 9760
subst 9647 9649 9624 9751 9761
= 9628 42
= 9627 1
+ 9615 17
+ 64 9765
+ 51 117
* 9766 9767
+ 9637 117
+ 5178 9769
* 9770 9160
= 9771 1
+ 64 9614
+ 9773 9632
+ 5178 9636
+ 9775 1
+ 5178 9659
= 9776 9777
spec 9758 9614 9759
spec 9778 9632 9779
* 64 9767
* 9765 9767
+ 9781 9782
* 5178 9160
* 9769 9160
+ 9784 9785
= 9786 1
+ 9773 9782
+ 9775 9785
= 9789 9776
= 9785 1
+ 9615 9618
+ 9792 9619
+ 9637 9640
+ 9794 1
+ 9637 9673
= 9795 9796
spec 9728 9618 9729
spec 9797 9619 9798
* 9615 9767
* 17 9767
+ 9800 9801
* 9637 9160
* 117 9160
+ 9803 9804
= 9805 1
+ 9792 9801
+ 9794 9804
= 9808 9795
= 9804 1
+ 9017 850
* 117 51
+ 9812 4981
= 9813 5030
spec 53 17 1266
refl 9811
law 9816
subst 9814 9017 17 9815 9817
* 117 221
+ 9812 243
= 9819 9820
spec 5137 51 5138
spec 9821 117 9822
subst 9810 9811 9619 9818 9823
refl 9807
law 9825
subst 9809 9801 9619 9824 9826
+ 1 9804
= 9805 9828
= 9803 1
* 9615 51
* 9615 117
+ 9831 9832
* 9637 51
* 9637 132
+ 9834 9835
= 9836 1
+ 9615 9832
+ 9637 9835
= 9839 9666
= 9835 1
* 850 117
* 1 9842
* 4981 132
* 5 9844
= 9845 59
* 4981 1
* 117 1226
= 9847 9848
spec 5120 117 5121
spec 9849 117 9850
refl 9843
law 9852
subst 9846 9842 9617 9851 9853
* 9637 1
* 5 9847
= 9855 9856
spec 85 850 5055
spec 9857 117 9858
subst 9841 9843 9618 9854 9859
refl 9838
law 9861
subst 9840 9832 9618 9860 9862
+ 1 9835
= 9836 9864
spec 53 9615 1266
refl 9833
law 9867
subst 9865 9831 9615 9866 9868
subst 9837 9838 9792 9863 9869
* 9637 221
+ 9834 9855
= 9871 9872
* 9723 8
* 9723 5
* 9723 1
+ 9875 9876
= 9874 9877
all 9878
spec 74 9615 1266
spec 9879 51 9880
spec 9873 117 9881
subst 9830 9833 9792 9870 9882
refl 9802
law 9884
subst 9829 9800 9792 9883 9885
subst 9806 9807 9793 9827 9886
* 9769 1
+ 9855 243
= 9888 9889
* 9724 1
+ 9876 59
= 9891 9892
all 9893
spec 80 9615 1266
spec 9894 17 9895
spec 9890 9767 9896
subst 9791 9802 9793 9887 9897
subst 9791 9793 9632 9799 9898
refl 9788
law 9900
subst 9790 9782 9632 9899 9901
+ 1 9785
= 9786 9903
= 9784 1
* 64 51
* 64 117
+ 9906 9907
* 5178 51
* 5178 132
+ 9909 9910
= 9911 1
+ 64 9907
+ 5178 9910
= 9914 9652
* 5178 1
* 5 70
= 9916 9917
spec 85 5 5055
spec 9918 117 9919
refl 9913
law 9921
subst 9915 9907 9614 9920 9922
+ 1 9910
= 9911 9924
spec 53 64 1266
refl 9908
law 9927
subst 9925 9906 64 9926 9928
subst 9912 9913 9773 9923 9929
* 5178 221
+ 9909 9916
= 9931 9932
* 850 8
* 850 5
+ 9935 5180
= 9934 9936
all 9937
spec 74 64 1266
spec 9938 51 9939
spec 9933 117 9940
subst 9905 9908 9773 9930 9941
refl 9783
law 9943
subst 9904 9781 9773 9942 9944
subst 9787 9788 9774 9902 9945
* 9770 1
+ 9916 9888
= 9947 9948
* 9683 1
+ 5180 59
= 9950 9951
all 9952
spec 80 64 1266
spec 9953 9765 9954
spec 9949 9767 9955
subst 9772 9783 9774 9946 9956
subst 9772 9774 9634 9780 9957
* 9766 288
* 9770 566
= 9960 9947
= 566 1
+ 117 51
spec 1785 51 1786
= 1 9189
= 9189 1
s 2264
= 9194 198
refl 9967
law 9969
subst 9968 2264 117 2266 9970
addS 117 0
law 9972
subst 9966 9967 288 9971 9973
refl 9963
law 9975
subst 9965 9963 288 9974 9976
subst 9962 9963 9767 9964 9977
refl 9959
law 9979
subst 9961 288 9767 9978 9980
* 1 566
= 9627 9982
= 9626 1
+ 64 9615
+ 9985 17
+ 5178 9637
+ 9987 1
+ 5178 9666
= 9988 9989
spec 9758 9615 9759
spec 9990 17 9991
= 9626 5795
= 9625 1
* 1 9676
* 5 25
+ 5178 59
= 9996 9997
spec 73 5 9068
spec 9998 850 9999
= 9625 59
= 1105 1
= 1105 42
refl 450
law 10004
subst 10003 353 850 5321 10005
subst 10002 9683 9676 9688 10006
refl 453
law 10008
subst 10001 450 9676 10007 10009
subst 9994 9995 9985 10000 10010
refl 454
law 10012
subst 9993 453 9985 10011 10013
subst 9984 9986 9766 9992 10014
refl 455
law 10016
subst 9983 454 9766 10015 10017
subst 9764 9959 9768 9981 10018
subst 9764 9768 9634 9958 10019
refl 456
law 10021
subst 9763 455 9634 10020 10022
subst 9630 9635 9624 9762 10023
subst 9629 456 9624 10024 10022
+ 9618 9676
+ 9615 10026
+ 9614 10027
+ 64 10028
+ 17 10029
+ 17 4981
+ 9640 10031
+ 9637 10032
+ 9636 10033
+ 5178 10034
+ 117 10035
= 10036 1
+ 17 10028
+ 64 10038
+ 117 10034
+ 5178 10040
= 10041 9652
= 10040 1
+ 17 10027
+ 9614 10044
+ 117 10033
+ 9636 10046
= 10047 9659
= 10046 1
+ 17 10026
+ 9615 10050
+ 117 10032
+ 9637 10052
= 10053 9666
= 10052 1
+ 9618 9677
+ 117 10031
+ 9640 10057
= 10058 9673
refl 10056
law 10060
subst 10059 9677 9620 9682 10061
+ 117 9673
+ 9640 118
= 10063 10064
spec 5657 9618 5658
spec 10065 9676 10066
subst 10055 10056 9621 10062 10067
refl 10051
law 10069
subst 10054 10050 9621 10068 10070
+ 117 9666
+ 9637 118
= 10072 10073
spec 5657 9615 5658
spec 10074 10026 10075
subst 10049 10051 9622 10071 10076
refl 10045
law 10078
subst 10048 10044 9622 10077 10079
+ 117 9659
+ 9636 118
= 10081 10082
spec 5657 9614 5658
spec 10083 10027 10084
subst 10043 10045 9623 10080 10085
refl 10039
law 10087
subst 10042 10038 9623 10086 10088
+ 117 9652
+ 5178 118
= 10090 10091
spec 5657 64 5658
spec 10092 10028 10093
subst 10037 10039 9624 10089 10094
= 9612 118
= 9611 1
+ 1 1459
+ 51 10098
* 10099 9676
* 5 132
+ 5 10101
+ 51 10102
* 10103 10031
= 10104 1
+ 9614 9792
+ 64 10106
+ 9676 10107
+ 9636 9794
+ 5178 10109
+ 10031 10110
= 10111 1
+ 9618 850
+ 9615 10113
+ 9614 10114
+ 64 10115
+ 5 10116
+ 9640 4981
+ 9637 10118
+ 9636 10119
+ 5178 10120
+ 17 10121
= 10122 1
+ 5 10115
+ 64 10124
+ 17 10120
+ 5178 10126
= 10127 9652
= 10126 1
+ 5 10114
+ 9614 10130
+ 17 10119
+ 9636 10132
= 10133 9659
= 10132 1
+ 5 10113
+ 9615 10136
+ 17 10118
+ 9637 10138
= 10139 9666
+ 17 9673
+ 9640 25
= 10141 10142
spec 9264 9618 9265
spec 10143 850 10144
refl 10137
law 10146
subst 10140 10136 10026 10145 10147
+ 17 9666
+ 9637 25
= 10149 10150
spec 9264 9615 9265
spec 10151 10113 10152
subst 10135 10137 10027 10148 10153
refl 10131
law 10155
subst 10134 10130 10027 10154 10156
+ 17 9659
+ 9636 25
= 10158 10159
spec 9264 9614 9265
spec 10160 10114 10161
subst 10129 10131 10028 10157 10162
refl 10125
law 10164
subst 10128 10124 10028 10163 10165
+ 17 9652
+ 5178 25
= 10167 10168
spec 9264 64 9265
spec 10169 10115 10170
subst 10123 10125 10029 10166 10171
+ 850 10107
+ 5 10173
+ 4981 10110
+ 17 10175
= 10176 25
= 10175 1
+ 850 10106
+ 64 10179
+ 4981 10109
+ 5178 10181
= 10182 9652
= 10181 1
+ 850 9792
+ 9614 10185
+ 4981 9794
+ 9636 10187
= 10188 9659
= 10187 1
+ 850 9618
+ 9615 10191
+ 4981 9640
+ 9637 10193
= 10194 9666
spec 5031 9618 5032
refl 10192
law 10197
subst 10195 10191 10113 10196 10198
+ 4981 9666
+ 9637 5029
= 10200 10201
+ 4992 8
+ 4992 1
+ 5 10204
= 10203 10205
all 10206
spec 34 850 1266
spec 10207 9615 10208
spec 10202 9618 10209
subst 10190 10192 10114 10199 10210
refl 10186
law 10212
subst 10189 10185 10114 10211 10213
+ 4981 9659
+ 9636 5029
= 10215 10216
spec 10207 9614 10208
spec 10217 9792 10218
subst 10184 10186 10115 10214 10219
refl 10180
law 10221
subst 10183 10179 10115 10220 10222
+ 4981 9652
+ 5178 5029
= 10224 10225
spec 10207 64 10208
spec 10226 10106 10227
subst 10178 10180 10116 10223 10228
refl 10174
law 10230
subst 10177 10173 10116 10229 10231
+ 10031 1
+ 17 5029
= 10233 10234
spec 8928 850 8929
spec 10235 10107 10236
subst 10112 10174 10117 10232 10237
subst 10112 10117 10029 10172 10238
* 51 9676
* 10098 9676
+ 10240 10241
* 51 10031
* 10102 10031
+ 10243 10244
= 10245 1
+ 9676 10241
+ 10031 10244
= 10248 10233
= 10244 1
+ 9614 9618
+ 9985 10251
+ 9636 9640
+ 9987 10253
= 10254 1
+ 9615 10251
+ 64 10256
+ 9637 10253
+ 5178 10258
= 10259 9652
+ 9637 9659
+ 9636 9666
= 10261 10262
+ 9723 1
+ 5 10264
= 9726 10265
all 10266
spec 34 9615 1266
spec 10267 9614 10268
spec 10263 9618 10269
refl 10257
law 10271
subst 10260 10256 10106 10270 10272
spec 9990 10251 9991
subst 10255 10257 10107 10273 10274
* 1459 9676
+ 9995 10276
* 5 10031
* 10101 10031
+ 10278 10279
= 10280 1
+ 9985 10276
+ 9987 10279
= 10283 9988
= 10279 1
* 1459 5
* 1459 850
+ 10286 10287
* 10101 17
* 10101 4981
+ 10289 10290
= 10291 1
+ 9614 10287
+ 9636 10290
= 10294 9659
= 10290 1
* 117 850
* 1 10297
* 132 4981
* 5 10299
= 10300 59
= 10299 1
* 353 117
* 1104 132
= 10304 1605
refl 10303
law 10306
subst 10305 353 850 5321 10307
= 1 10304
* 1104 1
* 132 243
= 10310 10311
all 9504
spec 86 117 1266
spec 10313 17 10314
spec 10312 117 10315
subst 10309 10303 10297 10316 10307
subst 10302 10303 9842 10308 10317
subst 10302 9842 9617 9851 10318
refl 10298
law 10320
subst 10301 10297 9617 10319 10321
* 10101 1
* 5 1226
= 10323 10324
spec 85 117 5055
spec 10325 850 10326
subst 10296 10298 9618 10322 10327
refl 10293
law 10329
subst 10295 10287 9618 10328 10330
+ 1 10290
= 10291 10332
= 10289 1
* 1 153
* 5 151
= 10336 59
spec 1606 5 1607
refl 10335
law 10339
subst 10337 153 5037 10338 10340
spec 10325 5 10326
subst 10334 10335 9614 10341 10342
refl 10288
law 10344
subst 10333 10286 9614 10343 10345
subst 10292 10293 10251 10331 10346
* 10101 25
+ 10289 10323
= 10348 10349
* 4940 8
* 4940 5
* 4940 1
+ 10352 10353
= 10351 10354
all 10355
spec 74 1459 1266
spec 10356 5 10357
spec 10350 850 10358
subst 10285 10288 10251 10347 10359
refl 10282
law 10361
subst 10284 10276 10251 10360 10362
+ 1 10279
= 10280 10364
refl 10277
law 10366
subst 10365 9995 9985 10000 10367
subst 10281 10282 10252 10363 10368
* 10102 1
+ 59 10323
= 10370 10371
spec 79 1459 9094
spec 10372 9676 10373
subst 10250 10277 10252 10369 10374
subst 10250 10252 10107 10275 10375
refl 10247
law 10377
subst 10249 10241 10107 10376 10378
+ 1 10244
= 10245 10380
= 10243 1
* 51 850
+ 9464 10383
* 51 4981
+ 8570 10385
= 10386 1
+ 5 10383
+ 17 10385
= 10389 25
spec 56 850 1266
refl 10388
law 10392
subst 10390 10383 850 10391 10393
+ 1 10385
= 10386 10395
spec 56 5 1266
refl 10384
law 10398
subst 10396 9464 5 10397 10399
subst 10387 10388 9676 10394 10400
* 51 25
+ 8570 55
= 10402 10403
* 51 8
+ 9464 55
= 10405 10406
all 10407
spec 74 51 1266
spec 10408 5 10409
spec 10404 850 10410
subst 10382 10384 9676 10401 10411
refl 10242
law 10413
subst 10381 10240 9676 10412 10414
subst 10246 10247 10108 10379 10415
* 10103 1
+ 55 10370
= 10417 10418
spec 9181 10098 9182
spec 10419 9676 10420
subst 10105 10242 10108 10416 10421
subst 10105 10108 10029 10239 10422
* 10099 450
* 10103 1105
= 10425 10417
refl 10424
law 10427
subst 10426 450 9676 10007 10428
* 1 1105
= 9611 10430
= 671 1
+ 10098 51
+ 10102 51
= 10434 1
+ 51 1459
+ 1 10436
+ 5 221
+ 51 8
= 10438 10439
spec 34 1 1266
spec 33 51 10441
spec 10440 1459 10442
+ 1459 51
+ 1 10444
+ 10101 51
+ 5 10446
= 10447 8
+ 10101 1
+ 1 10101
= 10449 10450
spec 15 1459 1266
spec 10451 51 10452
refl 10445
law 10454
subst 10448 10444 10436 10453 10455
+ 10102 1
+ 5 10449
= 10457 10458
spec 22 1459 8964
spec 10459 51 10460
subst 10435 10445 10437 10456 10461
subst 10435 10437 10099 10443 10462
s 10098
= 1 10434
+ 10098 0
s 10466
+ 10102 0
s 10468
= 10469 198
add0 10098
law 10471
refl 10467
law 10473
subst 10470 10466 10098 10472 10474
addS 10098 0
law 10476
subst 10435 10467 10464 10475 10477
refl 10433
law 10479
subst 10465 10433 10464 10478 10480
= 671 198
= 573 1
* 9767 1
* 9160 5
= 10485 1
+ 55 243
+ 9464 1114
= 10488 1
+ 1 243
+ 5 1114
= 10491 8
refl 10490
law 10493
subst 10492 243 1459 1608 10494
+ 1 1114
= 10488 10496
refl 10487
law 10498
subst 10497 55 1 9546 10499
subst 10489 10490 10098 10495 10500
* 9160 1
+ 55 1226
= 10502 10503
spec 9181 117 9182
spec 10504 1 10505
subst 10486 10487 10098 10501 10506
= 573 64
refl 293
law 10509
subst 10508 288 9767 9978 10510
subst 10483 10484 10098 10507 10511
refl 449
law 10513
subst 10482 293 10098 10512 10514
subst 10432 10464 10433 10481 10515
subst 10432 10433 10099 10463 10516
refl 451
law 10518
subst 10431 449 10099 10517 10519
subst 10097 10424 10100 10429 10520
subst 10097 10100 10029 10423 10521
refl 452
law 10523
subst 10096 451 10029 10522 10524
subst 9613 10030 9624 10095 10525
subst 9613 9624 456 10025 10526
gen 10527
gen 10528
gen 10529
gen 10530
mp 461 9610 10531
intro 10532
imp 428 8403
all 10534
imp 10535 89
all 10536
imp 10537 89
imp 209 10538
all 10539
spec 10539 1 1266
spec 97 1 1266
mp 97 10541 10542
intro 10543
imp 292 8403
all 10545
imp 10546 89
all 10547
imp 10548 89
imp 384 10549
imp 10539 10550
all 10551
= 7 0
imp 10553 89
all 10554
imp 10555 89
imp 10556 439
all 10557
imp 10558 89
all 10559
imp 10560 89
imp 102 10561
ind 10539
s 2704
* 10564 1
* 308 0
s 10566
= 10565 10567
imp 10568 89
all 10569
imp 10570 89
imp 10556 10571
all 10572
spec 10559 0 1266
spec 186 1 1266
imp 102 191
imp 6947 10576
= 670 17
imp 10578 89
all 10579
imp 10580 89
imp 113 2861
imp 10581 10582
all 10583
spec 130 198 1266
spec 10584 0 10585
spec 10577 1 10586
mp 10556 10587 1266
mp 102 10588 2067
mp 185 10575 10589
intro 10590
dne 10591
intro 10592
gen 10593
mp 10573 10574 10594
intro 10595
intro 10596
mp 10562 10563 10597
spec 7626 5 7627
mp 107 10599 7629
mp 384 10600 1266
mp 209 1266 10601
* 3242 17
s 10603
= 8413 10604
imp 10605 89
all 10606
imp 10607 89
imp 3085 10608
all 10609
imp 10610 89
all 10611
imp 10612 89
* 389 5
= 10614 8613
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
all 10619
* 519 5
= 10621 8624
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
all 10626
imp 10627 89
imp 1072 10628
imp 8559 10629
imp 7086 10630
imp 2194 10631
imp 2694 7133
imp 234 10633
all 10634
* 690 5
s 8656
= 10636 10637
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 384 10644
imp 7219 10645
imp 10635 10646
imp 7129 10647
all 10648
= 221 524
imp 10650 89
all 10651
imp 10652 89
= 59 695
imp 10654 89
all 10655
imp 10656 89
imp 368 10657
imp 234 10658
all 10659
* 6408 5
* 7308 1
s 10662
= 10661 10663
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
imp 384 10670
imp 380 10671
imp 10660 10672
imp 10653 10673
all 10674
all 10675
spec 405 117 1266
spec 10676 17 10677
spec 10649 17 10678
spec 10632 5 10679
mp 364 10680 1266
mp 376 10681 1266
mp 3273 10682 3275
mp 2147 10683 1266
* 8745 17
s 10685
= 8773 10686
imp 10687 89
all 10688
imp 10689 89
imp 3100 10690
all 10691
imp 10692 89
all 10693
imp 10694 89
= 7 2779
imp 10696 89
all 10697
imp 10698 89
* 7392 1
* 7423 17
s 10701
= 10700 10702
imp 10703 89
all 10704
imp 10705 89
imp 10699 10706
all 10707
imp 10708 89
all 10709
imp 10710 89
* 132 10686
+ 10712 17
* 8745 10713
s 10714
= 8773 10715
imp 10716 89
all 10717
imp 10718 89
imp 3100 10719
all 10720
* 17 8613
+ 10722 1
spec 10709 10723 1266
* 6408 1
= 10725 5
imp 10726 89
all 10727
imp 10728 89
s 8849
* 8462 10730
* 117 10730
+ 10732 5
* 3242 10733
s 10734
= 1 10715
* 8745 1
s 10737
* 132 10738
+ 10739 1
* 8745 10740
s 10741
* 8747 10738
= 10742 10743
* 7423 1
s 10745
* 5 10746
+ 10747 1
* 7423 10748
s 10749
* 7423 5
s 10751
* 10752 10746
= 10750 10753
all 10754
spec 416 3242 1266
spec 10755 117 10756
spec 10744 5 10757
refl 10735
law 10759
subst 10736 10735 10731 10758 10760
imp 2173 89
* 8747 10686
= 8773 10763
imp 10764 89
all 10765
imp 10766 89
* 7423 369
s 10768
= 10725 10769
imp 10770 89
all 10771
imp 10772 89
* 10769 5
= 10725 10774
imp 10775 89
all 10776
imp 10777 89
imp 10773 10778
= 8704 17
imp 10780 89
all 10781
imp 10782 89
= 8704 69
imp 10784 89
all 10785
imp 10786 89
imp 10783 10787
all 10788
* 198 517
s 10790
spec 254 10791 1266
spec 10789 8462 10792
spec 10779 10730 10793
= 10700 10769
imp 10795 89
all 10796
imp 10797 89
imp 2198 10798
spec 10799 1 1266
spec 214 132 8357
spec 257 1 1266
spec 256 132 10802
mp 3100 10803 1266
mp 6444 10801 10804
mp 10762 10805 1266
mp 1113 10800 10806
mp 8777 10794 10807
mp 10767 1266 10808
intro 10809
* 7423 117
s 10811
* 10769 10812
= 10700 10813
imp 10814 89
all 10815
imp 10816 89
subst 2996 1 132 1266 2998
* 2779 695
s 10819
* 10820 1
= 10821 5
imp 10822 89
all 10823
imp 10824 89
* 10730 8462
= 1 10763
* 8747 1
* 1 8747
= 10828 10829
spec 66 8462 1266
spec 10830 10730 10831
refl 10731
law 10833
subst 10827 10731 10826 10832 10834
* 568 524
s 10836
* 10837 1
= 10838 10686
imp 10839 89
all 10840
imp 10841 89
= 10821 10812
imp 10843 89
all 10844
imp 10845 89
* 10812 5
= 10821 10847
imp 10848 89
all 10849
imp 10850 89
imp 10846 10851
* 2793 882
s 10853
* 10854 1
= 10855 17
imp 10856 89
all 10857
imp 10858 89
= 10855 69
imp 10860 89
all 10861
imp 10862 89
imp 10859 10863
all 10864
* 566 517
s 10866
spec 254 10867 1266
spec 10865 10730 10868
spec 10852 8462 10869
* 10867 17
= 10871 10730
spec 10840 17 1266
mp 10872 10873 1266
intro 10874
mp 10842 10870 10875
subst 10825 10826 10731 10835 10876
subst 10817 132 1 10818 10877
mp 10767 1266 10878
intro 10879
mp 10762 10810 10880
intro 10881
dne 10882
subst 10729 10731 10735 10761 10883
intro 10884
gen 10885
mp 10721 10724 10886
intro 10887
mp 10711 1266 10888
intro 10889
gen 10890
mp 10617 1266 10891
intro 10892
dne 10893
mp 10695 1266 10894
intro 10895
gen 10896
mp 10620 10684 10897
intro 10898
dne 10899
mp 10613 1266 10900
intro 10901
gen 10902
mp 10537 10602 10903
intro 10904
dne 10905
intro 10906
intro 10907
gen 10908
mp 10552 10598 10909
mp 10540 10544 10910
intro 10911
intro 10912
gen 10913
gen 10914
mp 448 10533 10915
intro 10916
s 153
* 17 10918
+ 10919 5
* 117 10920
s 10921
= 10922 1
* 17 17
* 5 10924
* 1 10925
+ 1452 5178
+ 10926 10927
+ 51 10928
s 353
* 10930 10918
= 1 10931
= 10931 1
+ 51 5178
+ 51 1452
* 10934 10935
+ 51 850
+ 51 5037
* 10937 10938
= 10939 1
+ 10926 5178
+ 10935 10941
* 5 9617
+ 10943 850
+ 10938 10944
= 10945 1
+ 1452 10941
+ 51 10947
+ 5037 10944
+ 51 10949
= 10950 221
+ 10943 1
+ 5037 10952
+ 5037 1
+ 10943 10954
= 10953 10955
+ 848 8
+ 848 1
+ 5 10958
= 10957 10959
all 10960
spec 34 1452 1266
spec 10961 10926 10962
spec 10956 5178 10963
refl 10948
law 10965
subst 10951 10947 10928 10964 10966
+ 10938 1
+ 51 10954
= 10968 10969
+ 9177 1
= 10971 10439
all 10972
spec 23 51 1266
spec 10973 1452 10974
spec 10970 10941 10975
subst 10946 10948 10929 10967 10976
* 51 10935
* 5178 10935
+ 10978 10979
* 51 10938
* 850 10938
+ 10981 10982
= 10983 1
+ 10935 10979
+ 10938 10982
= 10986 10968
= 10982 1
+ 5178 10926
+ 850 1
+ 1 850
= 10990 10991
spec 15 5178 1266
spec 10992 10926 10993
* 5178 1452
+ 9909 10995
* 850 51
* 850 5037
+ 10997 10998
= 10999 1
+ 5178 10995
+ 850 10998
= 11002 10990
= 10998 1
* 1 10924
* 5 11005
* 5 9616
* 17 11007
= 11008 1
* 64 10924
spec 9918 10924 9919
* 59 10924
* 69 9616
* 1 9616
= 11013 11014
= 70 1452
spec 66 5 1266
spec 11016 1 11017
refl 11012
law 11019
subst 11015 59 64 11018 11020
= 1 11013
spec 5183 1 5184
spec 84 10924 11023
subst 11022 11012 11006 11024 11020
subst 11009 11012 11010 11021 11025
subst 11009 11010 10926 11011 11026
* 17 1452
* 5 11028
* 117 5037
* 17 11030
= 11031 70
= 11030 1
* 1452 17
spec 5104 17 5105
* 70 17
* 153 117
= 11037 1459
refl 11036
law 11039
subst 11038 70 1452 1462 11040
= 1 11037
spec 5116 17 5122
subst 11042 11036 11028 11043 11040
subst 11033 11036 11034 11041 11044
subst 11033 11034 11005 11035 11045
refl 11029
law 11047
subst 11032 11028 11005 11046 11048
spec 5182 1452 5185
subst 11004 11029 11006 11049 11050
subst 11004 11006 10926 11027 11051
refl 11001
law 11053
subst 11003 10995 10926 11052 11054
+ 1 10998
= 10999 11056
spec 53 5178 1266
refl 10996
law 11059
subst 11057 9909 5178 11058 11060
subst 11000 11001 10989 11055 11061
* 850 221
+ 10997 5180
= 11063 11064
* 4981 8
* 4981 5
+ 11067 9847
= 11066 11068
all 11069
spec 74 5178 1266
spec 11070 51 11071
spec 11065 1452 11072
subst 10988 10996 10989 11062 11073
subst 10988 10989 10941 10994 11074
refl 10985
law 11076
subst 10987 10979 10941 11075 11077
+ 1 10982
= 10983 11079
= 10981 1
* 51 51
* 51 1452
+ 11082 11083
* 51 5037
+ 11082 11085
= 11086 1
+ 51 11083
+ 51 11085
= 11089 221
spec 56 1452 1266
refl 11088
law 11092
subst 11090 11083 1452 11091 11093
+ 1 11085
= 11086 11095
spec 56 51 1266
refl 11084
law 11098
subst 11096 11082 51 11097 11099
subst 11087 11088 10935 11094 11100
* 51 221
+ 11082 55
= 11102 11103
spec 10408 51 10409
spec 11104 1452 11105
subst 11081 11084 10935 11101 11106
refl 10980
law 11108
subst 11080 10978 10935 11107 11109
subst 10984 10985 10942 11078 11110
* 10937 1
+ 55 5180
= 11112 11113
spec 9181 5178 9182
spec 11114 10935 11115
subst 10940 10980 10942 11111 11116
subst 10940 10942 10929 10977 11117
* 10934 407
* 10937 10918
= 11120 11112
= 10918 1
+ 1452 51
+ 1 5037
= 10954 11124
spec 15 1452 1266
spec 11125 51 11126
s 1452
+ 5037 51
= 1 11129
= 11129 1
+ 1452 0
s 11132
+ 5037 0
s 11134
= 11135 198
add0 1452
law 11137
refl 11133
law 11139
subst 11136 11132 1452 11138 11140
addS 1452 0
law 11142
subst 11131 11133 11128 11141 11143
refl 11123
law 11145
subst 11130 11123 11128 11144 11146
= 10918 198
refl 407
law 11149
subst 11148 70 1452 1462 11150
subst 11122 11128 11123 11147 11151
subst 11122 11123 10935 11127 11152
refl 11119
law 11154
subst 11121 407 10935 11153 11155
* 1 10918
= 10931 11157
= 10930 1
+ 5178 51
spec 10992 51 10993
s 5178
+ 850 51
= 1 11163
= 11163 1
+ 5178 0
s 11166
+ 850 0
s 11168
= 11169 198
add0 5178
law 11171
refl 11167
law 11173
subst 11170 11166 5178 11172 11174
addS 5178 0
law 11176
subst 11165 11167 11162 11175 11177
refl 11160
law 11179
subst 11164 11160 11162 11178 11180
= 10930 198
refl 412
law 11183
subst 11182 69 5178 5190 11184
subst 11159 11162 11160 11181 11185
subst 11159 11160 10934 11161 11186
refl 413
law 11188
subst 11158 412 10934 11187 11189
subst 10933 11119 10936 11156 11190
subst 10933 10936 10929 11118 11191
subst 10932 413 10929 11192 11189
+ 10928 51
+ 5037 850
+ 10943 11195
+ 11196 51
= 11197 1
+ 51 10927
+ 10926 11199
+ 10943 221
+ 51 10952
= 11201 11202
* 17 9639
+ 11204 8
+ 11204 1
+ 5 11206
= 11205 11207
all 11208
spec 34 10926 1266
spec 11209 51 11210
spec 11203 10927 11211
+ 10927 51
+ 10926 11213
+ 11195 51
+ 10943 11215
= 11216 10952
= 11215 1
+ 1452 10934
+ 5037 221
= 11220 10969
spec 10961 51 10962
spec 11221 5178 11222
+ 1452 11160
+ 5037 11163
= 11225 10954
refl 11224
law 11227
subst 11226 11160 10934 11161 11228
+ 11195 1
+ 5037 10990
= 11230 11231
+ 848 5
+ 11233 1
= 11234 10957
all 11235
spec 23 1452 1266
spec 11236 5178 11237
spec 11232 51 11238
subst 11218 11224 11219 11229 11239
subst 11218 11219 11199 11223 11240
refl 11214
law 11242
subst 11217 11213 11199 11241 11243
+ 11196 1
+ 10943 11230
= 11245 11246
+ 11204 5
+ 11248 1
= 11249 11205
all 11250
spec 23 10926 1266
spec 11251 10927 11252
spec 11247 51 11253
subst 11198 11214 11200 11244 11254
subst 11198 11200 10929 11212 11255
s 10928
= 1 11197
+ 10928 0
s 11259
+ 11196 0
s 11261
= 11262 198
add0 10928
law 11264
refl 11260
law 11266
subst 11263 11259 10928 11265 11267
addS 10928 0
law 11269
subst 11198 11260 11257 11268 11270
refl 11194
law 11272
subst 11258 11194 11257 11271 11273
= 10922 198
= 10921 1
* 1 5178
+ 11277 5
+ 1 11278
* 17 11279
* 5 850
+ 11281 17
+ 5 11282
* 117 11283
= 11284 1
* 17 11278
+ 70 11286
* 117 11282
+ 153 11288
= 11289 1
+ 1452 11286
+ 5037 11288
= 11292 10954
= 11288 1
* 17 11277
+ 11295 69
* 117 11281
+ 11297 353
= 11298 1
+ 10926 69
+ 10943 353
= 11301 10952
refl 11300
law 11303
subst 11302 69 5178 5190 11304
+ 1 353
= 11298 11306
= 11297 1
* 17 5178
* 1 11309
* 5 10297
= 11311 59
= 10297 1
* 5178 17
spec 5182 17 5185
* 69 17
= 10303 1459
refl 11316
law 11318
subst 11317 69 5178 5190 11319
= 1 10303
spec 5197 17 5198
subst 11321 11316 11309 11322 11319
subst 11313 11316 11314 11320 11323
subst 11313 11314 10925 11315 11324
refl 11310
law 11326
subst 11312 11309 10925 11325 11327
* 1452 5178
spec 5104 5178 5105
* 70 5178
* 153 850
= 11332 9615
refl 11331
law 11334
subst 11333 70 1452 1462 11335
= 1 11332
spec 5116 5178 5122
subst 11337 11331 11295 11338 11335
subst 11308 11331 11329 11336 11339
subst 11308 11329 11310 11330 11340
subst 11308 11310 10926 11328 11341
refl 11296
law 11343
subst 11307 11295 10926 11342 11344
subst 11299 11300 10941 11305 11345
+ 11281 1
* 117 11347
+ 11297 243
= 11348 11349
spec 5137 11277 5138
spec 11350 5 11351
subst 11294 11296 10941 11346 11352
refl 11291
law 11354
subst 11293 11286 10941 11353 11355
+ 1 11288
= 11289 11357
refl 11287
law 11359
subst 11358 70 1452 1462 11360
subst 11290 11291 10947 11356 11361
spec 5137 1 5138
spec 9030 11278 11363
subst 11285 11287 10947 11362 11364
subst 11285 10947 10928 10964 11365
= 10921 243
= 10920 1
+ 11278 1
+ 11282 5
= 11370 1
+ 11277 13
+ 11281 8
+ 5 11347
= 11373 11374
* 17 4981
+ 11376 8
+ 11376 1
+ 5 11378
= 11377 11379
all 11380
spec 34 11277 1266
spec 11381 1 11382
spec 11375 5 11383
+ 11277 8
+ 11281 18
= 11386 11347
refl 11385
law 11388
subst 11387 8 13 1668 11389
+ 11282 1
+ 11281 25
= 11391 11392
+ 11376 5
+ 11394 1
= 11395 11377
all 11396
spec 23 11277 1266
spec 11397 5 11398
spec 11393 1 11399
subst 11371 11385 11372 11390 11400
subst 11371 11372 11279 11384 11401
= 10920 13
= 10919 1
* 5 10935
* 17 10938
= 11406 1
+ 5 11277
spec 1666 11277 1667
* 5 1452
+ 9014 11410
* 17 5037
+ 9017 11412
= 11413 1
+ 5 11410
+ 17 11412
= 11416 25
= 11412 1
* 64 17
spec 9918 17 9919
* 59 17
* 69 117
= 11422 1459
refl 11421
law 11424
subst 11423 59 64 11018 11425
= 1 11422
spec 84 17 11023
subst 11427 11421 11410 11428 11425
subst 11418 11421 11419 11426 11429
subst 11418 11419 11277 11420 11430
refl 11415
law 11432
subst 11417 11410 11277 11431 11433
+ 1 11412
= 11413 11435
refl 11411
law 11437
subst 11436 9014 5 9040 11438
subst 11414 11415 11408 11434 11439
spec 9047 1452 9048
subst 11407 11411 11408 11440 11441
subst 11407 11408 11278 11409 11442
= 10919 70
refl 408
law 11445
subst 11444 407 10935 11153 11446
subst 11404 11405 11278 11443 11447
refl 409
law 11449
subst 11403 408 11278 11448 11450
subst 11368 11369 11279 11402 11451
refl 410
law 11453
subst 11367 409 11279 11452 11454
subst 11276 11280 10928 11366 11455
refl 411
law 11457
subst 11275 410 10928 11456 11458
subst 10923 11257 11194 11274 11459
subst 10923 11194 10929 11256 11460
subst 10923 10929 413 11193 11461
gen 11462
gen 11463
gen 11464
mp 417 10917 11465
intro 11466
* 926 5
* 10867 1
s 11469
= 11468 11470
imp 11471 89
all 11472
imp 11473 89
imp 11474 89
all 11475
imp 11476 89
= 58 369
imp 11478 89
all 11479
spec 7085 198 1266
spec 225 1 1266
mp 225 11481 11482
= 118 132
imp 11484 89
all 11485
imp 11486 89
imp 640 191
imp 2399 11488
spec 10584 17 10585
spec 11489 117 11490
+ 198 5
= 11492 17
spec 426 5 1266
+ 6 17
= 11495 1
+ 51 13
+ 173 5
= 1 11498
= 11498 1
+ 51 17
+ 11501 5
= 11502 1
+ 51 18
= 11504 221
refl 10439
law 11506
subst 11505 8 13 1668 11507
+ 11501 1
+ 51 25
= 11509 11510
spec 10973 5 10974
spec 11511 1 11512
subst 11503 10439 11497 11508 11513
= 11498 13
= 173 1
+ 5 51
spec 1666 51 1667
+ 17 51
= 1 11519
= 11519 1
s 1474
+ 17 0
s 11523
= 11524 198
refl 11522
law 11526
subst 11525 1474 5 1476 11527
addS 5 0
law 11529
subst 11521 11522 6 11528 11530
refl 11517
law 11532
subst 11520 11517 6 11531 11533
subst 11516 11517 9177 11518 11534
refl 7
law 11536
subst 11515 6 9177 11535 11537
subst 11500 10971 11497 11514 11538
subst 11499 7 11497 11539 11537
+ 221 5
spec 10973 1 10974
spec 10972 5 11542
= 11495 42
= 6 1
+ 1 51
spec 15 1 1266
spec 14 51 11547
= 1 11517
= 11517 1
+ 1 0
s 11551
= 11522 198
add0 1
law 11554
refl 11552
law 11556
subst 11553 11551 1 11555 11557
addS 1 0
law 11559
subst 11550 11552 198 11558 11560
refl 11546
law 11562
subst 11549 11546 198 11561 11563
subst 11545 11546 221 11548 11564
refl 11492
law 11566
subst 11544 198 221 11565 11567
subst 11496 11541 11497 11543 11568
subst 11496 11497 7 11540 11569
subst 11496 7 17 1266 11570
mp 11493 11494 11571
intro 11572
mp 428 11491 11573
mp 11487 11574 1266
mp 1072 11483 11575
* 3184 5
s 10838
= 11577 11578
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
* 926 1
* 925 925
* 925 11587
s 11588
= 11586 11589
imp 11590 89
all 11591
= 221 925
imp 11593 89
all 11594
imp 11595 89
spec 351 385 1266
= 221 573
imp 11598 89
all 11599
imp 11600 89
imp 234 11601
imp 2634 11602
spec 241 173 1266
spec 11603 369 11604
mp 2630 11605 8591
mp 7129 11606 1266
mp 11596 11597 11607
* 3227 5
s 10821
= 11609 11610
imp 11611 89
all 11612
imp 11613 89
imp 11614 89
all 11615
imp 11616 89
* 566 17
* 566 3183
* 11618 11619
+ 11620 5
* 3184 11621
= 11622 11578
imp 11623 89
all 11624
imp 11625 89
* 288 925
* 2731 11627
+ 11628 1
spec 11615 11629 1266
* 926 11629
* 10867 11628
s 11632
= 11631 11633
spec 11624 11628 1266
= 11622 1
* 926 11628
+ 11637 11586
* 3184 11620
+ 11639 11577
= 11640 1
+ 11637 11589
* 3183 3183
* 3183 11643
s 11644
+ 11639 11645
= 11646 1
* 518 11628
s 11648
+ 11637 11649
* 959 11620
s 11651
+ 11639 11652
= 11653 1
+ 926 518
* 11655 11628
s 11656
+ 3184 959
* 11658 11620
s 11659
* 1 11620
s 11661
= 11660 11662
= 1 10837
= 10837 1
+ 288 173
* 11666 517
s 11667
+ 566 288
* 11669 524
s 11670
= 11671 1
+ 925 518
s 11673
= 1 11658
+ 3184 1
+ 3183 1
s 11677
= 11676 11678
spec 11 925 1266
spec 11679 518 11680
refl 11655
law 11682
subst 11675 11655 11674 11681 11683
= 11671 198
* 11669 1
+ 576 293
= 11686 11687
+ 568 5
* 11689 1
+ 7832 59
= 11690 11691
all 11692
spec 80 288 1266
spec 11693 173 11694
spec 11688 517 11695
refl 11668
law 11697
subst 11685 11667 11673 11696 11698
subst 11672 11674 11655 11684 11699
s 5928
= 10837 11701
+ 288 17
s 11703
= 1 11669
addS 288 17
law 11706
refl 11666
law 11708
subst 11705 11666 11704 11707 11709
= 568 198
+ 566 117
= 1 11712
refl 11703
law 11714
subst 11713 11703 132 1266 11715
refl 566
law 11717
subst 11711 132 11703 11716 11718
subst 9188 11704 11666 11710 11719
refl 10867
law 11721
subst 11702 566 11666 11720 11722
subst 11665 11668 11655 11700 11723
subst 11664 10867 11655 11724 11722
refl 11657
law 11726
subst 11663 11655 10867 11725 11727
+ 11637 11648
s 11729
+ 11639 11651
s 11731
= 11732 198
= 1 11659
* 11658 1
* 3184 1
* 959 1
+ 11736 11737
= 11735 11738
+ 3227 5
* 11740 1
* 3227 1
+ 11742 59
= 11741 11743
all 11744
spec 80 926 1266
spec 11745 518 11746
spec 11739 11628 11747
refl 11656
law 11749
subst 11734 11656 11729 11748 11750
refl 11730
law 11752
subst 11733 11729 11656 11751 11753
addS 11637 11648
law 11755
subst 11654 11730 11657 11754 11756
subst 11654 11657 11633 11728 11757
+ 11639 198
= 11646 11759
= 1 11651
= 11651 1
* 173 2731
* 517 11627
* 11763 11764
* 524 11619
* 1 11766
= 11767 11644
* 288 11618
= 1 11769
= 11769 1
* 288 2716
* 288 17
* 566 11773
= 11774 576
refl 11772
law 11776
subst 11775 2716 517 1266 11777
+ 11281 5037
+ 5178 11779
+ 5 11780
= 1 11774
= 11774 1
+ 5 5178
* 9767 11784
* 9160 9619
= 11786 1
+ 11784 11779
+ 9619 1
+ 17 10990
= 11789 11790
spec 8928 5178 8929
spec 11791 11779 11792
* 51 11784
* 117 11784
+ 11794 11795
* 51 9619
* 132 9619
+ 11797 11798
= 11799 1
+ 11784 11795
+ 9619 11798
= 11802 11789
= 11798 1
+ 5037 11281
+ 1 848
= 10958 11806
spec 15 5037 1266
spec 11807 11281 11808
* 117 5178
+ 153 11810
* 132 850
+ 151 11812
= 11813 1
+ 5037 11810
+ 848 11812
= 11816 10958
= 11812 1
* 5 353
* 17 1104
= 11820 70
refl 11819
law 11822
subst 11821 353 850 5321 11823
* 5037 17
* 848 1
* 17 1226
= 11826 11827
spec 5183 117 5184
spec 11828 17 11829
* 153 17
* 151 117
= 11832 1459
refl 11831
law 11834
subst 11833 153 5037 10338 11835
= 1 11832
* 151 1
* 132 70
= 11838 11839
spec 10313 5 10314
spec 11840 17 11841
subst 11837 11831 11810 11842 11835
subst 11818 11831 11825 11836 11843
subst 11818 11825 11819 11830 11844
subst 11818 11819 11281 11824 11845
refl 11815
law 11847
subst 11817 11810 11281 11846 11848
+ 1 11812
= 11813 11850
refl 11811
law 11852
subst 11851 153 5037 10338 11853
subst 11814 11815 11805 11849 11854
* 132 25
+ 151 1226
= 11856 11857
* 369 8
+ 733 735
= 11859 11860
all 11861
spec 74 117 1266
spec 11862 5 11863
spec 11858 5178 11864
subst 11804 11811 11805 11855 11865
subst 11804 11805 11779 11809 11866
refl 11801
law 11868
subst 11803 11795 11779 11867 11869
+ 1 11798
= 11799 11871
= 11797 1
* 51 5178
+ 9464 11874
+ 8570 10383
= 11876 1
+ 5 11874
+ 17 10383
= 11879 25
spec 56 5178 1266
refl 11878
law 11882
subst 11880 11874 5178 11881 11883
+ 1 10383
= 11876 11885
refl 11875
law 11887
subst 11886 9464 5 10397 11888
subst 11877 11878 11784 11884 11889
spec 10404 5178 10410
subst 11873 11875 11784 11890 11891
refl 11796
law 11893
subst 11872 11794 11784 11892 11894
subst 11800 11801 11788 11870 11895
spec 10504 11784 10505
subst 11787 11796 11788 11896 11897
subst 11787 11788 11781 11793 11898
* 9767 2716
* 9160 11773
= 11901 10502
= 11773 1
* 11501 5
* 9767 17
= 11905 1
+ 9464 69
+ 8570 353
= 11908 1
+ 5 69
+ 17 353
= 11911 25
refl 11910
law 11913
subst 11912 69 5178 5190 11914
= 11908 11306
refl 11907
law 11917
subst 11916 9464 5 10397 11918
subst 11909 11910 11784 11915 11919
= 10484 10487
spec 9181 17 9182
spec 11921 5 11922
subst 11906 11907 11784 11920 11923
= 11773 1452
= 288 1
spec 6001 51 6002
= 1 9963
= 9963 1
= 9967 198
add0 17
law 11931
refl 11524
law 11933
subst 11930 11523 17 11932 11934
addS 17 0
law 11936
subst 11929 11524 173 11935 11937
refl 11519
law 11939
subst 11928 11519 173 11938 11940
subst 11926 11519 11501 11927 11941
refl 2716
law 11943
subst 11925 173 11501 11942 11944
subst 11903 11904 11784 11924 11945
refl 11900
law 11947
subst 11902 2716 11784 11946 11948
* 1 11773
= 11774 11950
subst 11951 288 9767 9978 11777
subst 11783 11900 11785 11949 11952
subst 11783 11785 11781 11899 11953
subst 11782 11772 11781 11954 11777
+ 5 5037
* 11501 11956
+ 17 848
* 9767 11958
= 11959 1
+ 5178 11281
+ 11956 11961
+ 850 11376
+ 11958 11963
= 11964 1
+ 5037 11961
+ 5 11966
+ 848 11963
+ 17 11968
= 11969 25
= 11968 1
+ 5178 11805
+ 848 11376
+ 850 11973
= 11974 10990
refl 11972
law 11976
subst 11975 11805 11779 11809 11977
+ 848 10990
+ 850 10958
= 11979 11980
+ 4979 8
+ 5 5228
= 11982 11983
all 11984
spec 34 5037 1266
spec 11985 5178 11986
spec 11981 11281 11987
subst 11971 11972 11780 11978 11988
refl 11967
law 11990
subst 11970 11966 11780 11989 11991
+ 11958 1
+ 17 10958
= 11993 11994
spec 8928 5037 8929
spec 11995 11961 11996
subst 11965 11967 11781 11992 11997
* 51 11956
* 17 11956
+ 11999 12000
* 51 11958
* 117 11958
+ 12002 12003
= 12004 1
+ 11956 12000
+ 11958 12003
= 12007 11993
= 12003 1
+ 69 11412
* 117 848
+ 353 12011
= 12012 1
+ 5178 11412
+ 850 12011
= 12015 10990
= 12011 1
* 5178 117
spec 5182 117 5185
* 353 132
= 12020 1605
refl 11422
law 12022
subst 12021 69 5178 5190 12023
= 1 12020
spec 5197 117 5198
subst 12025 11422 11412 12026 12023
subst 12017 11422 12018 12024 12027
subst 12017 12018 11281 12019 12028
refl 12014
law 12030
subst 12016 11412 11281 12029 12031
+ 1 12011
= 12012 12033
refl 12010
law 12035
subst 12034 69 5178 5190 12036
subst 12013 12014 11961 12032 12037
* 117 25
+ 353 243
= 12039 12040
spec 5137 5 5138
spec 12041 5037 12042
subst 12009 12010 11961 12038 12043
refl 12006
law 12045
subst 12008 12000 11961 12044 12046
+ 1 12003
= 12004 12048
= 12002 1
+ 9464 11085
* 51 848
+ 8570 12052
= 12053 1
+ 5 11085
+ 17 12052
= 12056 25
spec 56 5037 1266
refl 12055
law 12059
subst 12057 11085 5037 12058 12060
+ 1 12052
= 12053 12062
refl 12051
law 12064
subst 12063 9464 5 10397 12065
subst 12054 12055 11956 12061 12066
spec 10404 5037 10410
subst 12050 12051 11956 12067 12068
refl 12001
law 12070
subst 12049 11999 11956 12069 12071
subst 12005 12006 11962 12047 12072
spec 11921 11956 11922
subst 11960 12001 11962 12073 12074
subst 11960 11962 11781 11998 12075
* 11501 2731
* 9767 11618
= 12078 10484
= 11618 1
* 9767 5
* 9160 17
= 12082 1
+ 9464 153
+ 8570 151
= 12085 1
+ 5 153
+ 17 151
= 12088 25
refl 12087
law 12090
subst 12089 153 5037 10338 12091
+ 1 151
= 12085 12093
refl 12084
law 12095
subst 12094 9464 5 10397 12096
subst 12086 12087 11956 12092 12097
spec 10504 5 10505
subst 12083 12084 11956 12098 12099
= 11618 1452
refl 2731
law 12102
subst 12101 288 9767 9978 12103
subst 12080 12081 11956 12100 12104
refl 12077
law 12106
subst 12079 2731 11956 12105 12107
* 1 11618
= 11769 12109
refl 11763
law 12111
subst 12110 173 11501 11942 12112
subst 11771 12077 11957 12108 12113
subst 11771 11957 11781 12076 12114
subst 11771 11781 11772 11955 12115
subst 11771 11772 925 11778 12116
subst 11770 11763 925 12117 12112
* 3183 1
= 12119 11644
= 1 11766
= 11766 1
* 517 288
* 12123 925
* 524 566
* 12125 3183
* 1 3183
= 12126 12127
= 1339 5928
spec 66 517 1266
spec 12129 288 12130
refl 12124
law 12132
subst 12128 12123 925 12131 12133
= 1 12126
* 12125 1
* 524 576
= 12136 12137
* 2509 1
* 695 59
= 12139 12140
all 12141
spec 86 517 1266
spec 12142 288 12143
spec 12138 925 12144
subst 12135 12124 11764 12145 12133
subst 12122 12124 11587 12134 12146
refl 11764
law 12148
subst 12121 11764 11587 12147 12149
refl 11588
law 12151
subst 12120 11587 11764 12150 12152
subst 11768 925 11763 12118 12153
* 11618 1
* 959 12155
* 11769 1339
= 12156 12157
* 8673 59
* 573 4814
= 12159 12160
all 12161
* 7828 59
* 6388 70
= 12163 12164
all 12165
all 12166
spec 359 173 1266
spec 12167 517 12168
spec 12162 2731 12169
spec 12158 11627 12170
subst 11762 11765 11588 12154 12171
refl 11648
law 12173
subst 11761 11648 11588 12172 12174
refl 11642
law 12176
subst 11760 11588 11648 12175 12177
subst 11647 11650 11633 11758 12178
+ 11639 1
= 11640 12180
refl 11638
law 12182
subst 12181 11586 11589 1266 12183
subst 11641 11642 11633 12179 12184
+ 11620 1
* 3184 12186
+ 11639 11736
= 12187 12188
* 3227 8
+ 11609 11742
= 12190 12191
all 12192
spec 74 926 1266
spec 12193 11628 12194
spec 12189 1 12195
subst 11636 11638 11633 12185 12196
mp 11634 11635 12197
intro 12198
mp 11626 11630 12199
intro 12200
mp 11617 1266 12201
intro 12202
gen 12203
mp 11592 11608 12204
intro 12205
dne 12206
mp 11585 1266 12207
intro 12208
gen 12209
mp 11480 11576 12210
intro 12211
dne 12212
mp 11477 1266 12213
intro 12214
gen 12215
mp 383 1266 12216
intro 12217
dne 12218
intro 12219
intro 12220
intro 12221
intro 12222
gen 12223
gen 12224
gen 12225
gen 12226
mp 406 11467 12227
intro 12228
* 1104 69
= 12230 1
* 117 83
* 117 69
* 132 12233
= 12234 1
* 117 9917
* 151 153
= 1 12237
spec 11840 70 11841
refl 355
law 12240
subst 12238 355 12236 12239 12241
= 12234 1226
= 12233 1
* 17 153
= 1 12245
= 12245 1
= 12245 70
refl 9917
law 12249
subst 12248 70 1452 1462 12250
subst 12247 11410 11277 11431 12251
subst 12246 9917 11277 12252 12250
* 17 64
= 11810 1
* 1 69
= 11819 59
refl 12256
law 12258
subst 12257 69 5178 5190 12259
* 1452 5
spec 5104 5 5105
* 70 5
= 11831 1452
refl 12263
law 12265
subst 12264 70 1452 1462 12266
= 1 11831
spec 5116 5 5122
subst 12268 12263 12254 12269 12266
subst 12255 12263 12261 12267 12270
subst 12255 12261 12256 12262 12271
subst 12255 12256 11277 12260 12272
= 12233 243
refl 83
law 12275
subst 12274 59 64 11018 12276
subst 12244 12254 11277 12273 12277
subst 12244 11277 9917 12253 12278
refl 12232
law 12280
subst 12243 83 9917 12279 12281
subst 12235 12236 355 12242 12282
spec 10312 59 10315
subst 12231 12232 355 12283 12284
gen 12285
gen 12286
gen 12287
gen 12288
mp 360 12229 12289
intro 12290
* 17 10924
s 12292
= 2719 12293
imp 12294 89
all 12295
imp 12296 89
s 59
* 6 12298
= 12299 346
spec 12295 12298 1266
s 64
* 198 12302
* 1 1
* 1 12304
s 12305
= 12303 12306
s 6
* 6 5
s 12309
* 12308 12310
= 12311 1
+ 12304 12305
+ 12304 12313
+ 12304 12314
+ 1 12315
+ 1 12316
+ 1 12317
+ 51 12318
+ 51 12319
* 198 198
* 198 12321
s 12322
* 6 6
* 6 12324
s 12325
= 1 12326
= 12326 1
+ 12319 51
+ 344 345
+ 344 12330
+ 344 12331
+ 5 12332
+ 5 12333
+ 5 12334
+ 51 12335
+ 12336 51
= 12337 1
+ 12318 51
+ 51 12339
+ 12335 51
+ 51 12341
= 12342 221
= 12341 1
+ 51 12317
+ 1 12345
spec 10440 12317 10442
+ 12317 51
+ 1 12348
+ 12334 51
+ 5 12350
= 12351 8
= 12350 1
+ 51 12316
+ 1 12354
spec 10440 12316 10442
+ 12316 51
+ 1 12357
+ 12333 51
+ 5 12359
= 12360 8
= 12359 1
+ 51 12315
+ 1 12363
spec 10440 12315 10442
+ 12315 51
+ 1 12366
+ 12332 51
+ 5 12368
= 12369 8
= 12368 1
+ 51 12314
+ 12304 12372
+ 344 221
+ 344 1
+ 51 12375
= 12374 12376
+ 10924 8
+ 10924 1
+ 5 12379
= 12378 12380
all 12381
spec 34 12304 1266
spec 12382 51 12383
spec 12377 12314 12384
+ 12314 51
+ 12304 12386
+ 12331 51
+ 344 12388
= 12389 12375
= 12388 1
+ 51 12313
+ 12304 12392
spec 12377 12313 12384
+ 12313 51
+ 12304 12395
+ 12330 51
+ 344 12397
= 12398 12375
= 12397 1
+ 51 12305
+ 12304 12401
spec 12377 12305 12384
+ 12305 51
+ 12304 12404
+ 345 51
+ 344 12406
= 12407 12375
+ 345 1
+ 1 345
= 12409 12410
spec 15 12305 1266
spec 12411 51 12412
refl 12405
law 12414
subst 12408 12404 12401 12413 12415
+ 12330 1
+ 344 12409
= 12417 12418
+ 10924 5
+ 12420 1
= 12421 12378
all 12422
spec 23 12304 1266
spec 12423 12305 12424
spec 12419 51 12425
subst 12400 12405 12402 12416 12426
subst 12400 12402 12392 12403 12427
refl 12396
law 12429
subst 12399 12395 12392 12428 12430
+ 12331 1
+ 344 12417
= 12432 12433
spec 12423 12313 12424
spec 12434 51 12435
subst 12391 12396 12393 12431 12436
subst 12391 12393 12372 12394 12437
refl 12387
law 12439
subst 12390 12386 12372 12438 12440
+ 12332 1
+ 344 12432
= 12442 12443
spec 12423 12314 12424
spec 12444 51 12445
subst 12371 12387 12373 12441 12446
subst 12371 12373 12363 12385 12447
refl 12367
law 12449
subst 12370 12366 12363 12448 12450
+ 12333 1
+ 5 12442
= 12452 12453
spec 22 12315 8964
spec 12454 51 12455
subst 12362 12367 12364 12451 12456
subst 12362 12364 12354 12365 12457
refl 12358
law 12459
subst 12361 12357 12354 12458 12460
+ 12334 1
+ 5 12452
= 12462 12463
spec 22 12316 8964
spec 12464 51 12465
subst 12353 12358 12355 12461 12466
subst 12353 12355 12345 12356 12467
refl 12349
law 12469
subst 12352 12348 12345 12468 12470
+ 12335 1
+ 5 12462
= 12472 12473
spec 22 12317 8964
spec 12474 51 12475
subst 12344 12349 12346 12471 12476
subst 12344 12346 12319 12347 12477
refl 12340
law 12479
subst 12343 12339 12319 12478 12480
+ 12336 1
+ 51 12472
= 12482 12483
spec 10973 12318 10974
spec 12484 51 12485
subst 12338 12340 12320 12481 12486
s 12319
= 1 12337
+ 12319 0
s 12490
+ 12336 0
s 12492
= 12493 198
add0 12319
law 12495
refl 12491
law 12497
subst 12494 12490 12319 12496 12498
addS 12319 0
law 12500
subst 12338 12491 12488 12499 12501
refl 12329
law 12503
subst 12489 12329 12488 12502 12504
= 12326 198
= 12325 1
+ 1 12304
+ 1 12508
+ 51 12509
* 221 12510
+ 5 344
+ 5 12512
+ 51 12513
* 9177 12514
= 12515 1
+ 1 12314
+ 12510 12517
+ 5 12331
+ 12514 12519
= 12520 1
+ 12509 12517
+ 51 12522
+ 12513 12519
+ 51 12524
= 12525 221
= 12524 1
+ 12508 12517
+ 1 12528
+ 12512 12519
+ 5 12530
= 12531 8
= 12530 1
+ 12304 12517
+ 1 12534
+ 344 12519
+ 5 12536
= 12537 8
+ 344 8
+ 5 12375
= 12539 12540
spec 12382 1 12383
spec 12541 12314 12542
refl 12535
law 12544
subst 12538 12534 12316 12543 12545
+ 12512 1
= 12547 12540
spec 22 12304 8964
spec 12548 12517 12549
subst 12533 12535 12317 12546 12550
refl 12529
law 12552
subst 12532 12528 12317 12551 12553
+ 12513 1
+ 5 12547
= 12555 12556
spec 22 12508 8964
spec 12557 12517 12558
subst 12527 12529 12318 12554 12559
refl 12523
law 12561
subst 12526 12522 12318 12560 12562
+ 12514 1
+ 51 12555
= 12564 12565
spec 10973 12509 10974
spec 12566 12517 12567
subst 12521 12523 12319 12563 12568
* 51 12510
* 1 12510
+ 12570 12571
* 51 12514
* 5 12514
+ 12573 12574
= 12575 1
+ 12510 12571
+ 12514 12574
= 12578 12564
= 12574 1
* 1 12509
+ 52 12581
* 5 12513
+ 9014 12583
= 12584 1
+ 1 12581
+ 5 12583
= 12587 8
= 12583 1
* 1 12508
+ 12304 12590
* 5 12512
+ 344 12592
= 12593 12375
* 5 8
+ 344 59
= 12595 12596
spec 73 1 9068
spec 12597 12304 12598
refl 12591
law 12600
subst 12594 12590 12313 12599 12601
spec 12597 12508 12598
subst 12589 12591 12314 12602 12603
refl 12586
law 12605
subst 12588 12581 12314 12604 12606
+ 1 12583
= 12584 12608
refl 12582
law 12610
subst 12609 52 1 9076 12611
subst 12585 12586 12517 12607 12612
spec 9083 12509 9084
subst 12580 12582 12517 12613 12614
refl 12577
law 12616
subst 12579 12571 12517 12615 12617
+ 1 12574
= 12575 12619
= 12573 1
* 51 12509
+ 11082 12622
* 51 12513
+ 11082 12624
= 12625 1
+ 51 12622
+ 51 12624
= 12628 221
= 12624 1
* 51 12508
+ 55 12631
* 51 12512
+ 9464 12633
= 12634 1
+ 1 12631
+ 5 12633
= 12637 8
= 12633 1
* 51 12304
+ 55 12640
* 51 344
+ 9464 12642
= 12643 1
+ 1 12640
+ 5 12642
= 12646 8
spec 56 12304 1266
refl 12645
law 12649
subst 12647 12640 12304 12648 12650
+ 1 12642
= 12643 12652
refl 12641
law 12654
subst 12653 55 1 9546 12655
subst 12644 12645 12508 12651 12656
spec 10408 1 10409
spec 10407 12304 12658
subst 12639 12641 12508 12657 12659
refl 12636
law 12661
subst 12638 12631 12508 12660 12662
+ 1 12633
= 12634 12664
refl 12632
law 12666
subst 12665 55 1 9546 12667
subst 12635 12636 12509 12663 12668
spec 10407 12508 12658
subst 12630 12632 12509 12669 12670
refl 12627
law 12672
subst 12629 12622 12509 12671 12673
+ 1 12624
= 12625 12675
refl 12623
law 12677
subst 12676 11082 51 11097 12678
subst 12626 12627 12510 12674 12679
spec 11104 12509 11105
subst 12621 12623 12510 12680 12681
refl 12572
law 12683
subst 12620 12570 12510 12682 12684
subst 12576 12577 12518 12618 12685
spec 9181 1 9182
spec 9180 12510 12687
subst 12516 12572 12518 12686 12688
subst 12516 12518 12319 12569 12689
* 221 12321
* 9177 12324
= 12692 9178
= 12324 1
* 221 221
* 9177 9177
= 12696 1
+ 221 12508
spec 10972 12508 11542
* 1 221
+ 11102 12700
* 51 9177
* 5 9177
+ 12702 12703
= 12704 1
+ 221 12700
+ 9177 12703
= 12707 10971
= 12703 1
+ 52 12304
+ 9014 344
+ 1 344
= 12711 12712
refl 12710
law 12714
subst 12713 52 1 9076 12715
spec 9083 1 9084
subst 12709 12710 12508 12716 12717
refl 12706
law 12719
subst 12708 12700 12508 12718 12720
+ 1 12703
= 12704 12722
= 12702 1
+ 11082 9464
= 12725 1
+ 51 55
+ 51 9464
= 12728 221
refl 12727
law 12730
subst 12729 55 1 9546 12731
+ 1 9464
= 12725 12733
refl 11103
law 12735
subst 12734 11082 51 11097 12736
subst 12726 12727 221 12732 12737
spec 11104 1 11105
subst 12724 11103 221 12738 12739
refl 12701
law 12741
subst 12723 11102 221 12740 12742
subst 12705 12706 12698 12721 12743
spec 9180 221 12687
subst 12697 12701 12698 12744 12745
subst 12697 12698 12510 12699 12746
* 221 198
* 9177 6
= 12749 9178
refl 12748
law 12751
subst 12750 198 221 11565 12752
* 1 6
= 12324 12754
refl 12321
law 12756
subst 12755 198 221 11565 12757
subst 12694 12748 12695 12753 12758
subst 12694 12695 12510 12747 12759
refl 12691
law 12761
subst 12693 12321 12510 12760 12762
* 1 12324
= 12325 12764
refl 12322
law 12766
subst 12765 198 221 11565 12767
subst 12507 12691 12511 12763 12768
subst 12507 12511 12319 12690 12769
refl 12323
law 12771
subst 12506 12322 12319 12770 12772
subst 12328 12488 12329 12505 12773
subst 12328 12329 12320 12487 12774
subst 12327 12323 12320 12775 12772
+ 51 221
+ 51 12508
* 12777 12778
+ 51 9177
+ 51 12512
* 12780 12781
= 12782 1
+ 1 12517
+ 51 12784
+ 12778 12785
+ 5 12519
+ 51 12787
+ 12781 12788
= 12789 1
+ 12508 12785
+ 51 12791
+ 12512 12788
+ 51 12793
= 12794 221
= 12793 1
+ 12304 12785
+ 1 12797
+ 344 12788
+ 5 12799
= 12800 8
= 12799 1
+ 12304 12784
+ 51 12803
+ 344 12787
+ 51 12805
= 12806 221
= 12805 1
spec 12541 12517 12542
subst 12808 12535 12317 12546 12809
refl 12804
law 12811
subst 12807 12803 12317 12810 12812
spec 12377 12784 12384
subst 12802 12804 12345 12813 12814
refl 12798
law 12816
subst 12801 12797 12345 12815 12817
spec 12548 12785 12549
subst 12796 12798 12346 12818 12819
subst 12796 12346 12319 12347 12820
refl 12792
law 12822
subst 12795 12791 12319 12821 12823
+ 12781 1
+ 51 12547
= 12825 12826
spec 10973 12508 10974
spec 12827 12785 12828
subst 12790 12792 12320 12824 12829
* 51 12778
* 221 12778
+ 12831 12832
* 51 12781
* 9177 12781
+ 12834 12835
= 12836 1
+ 12778 12832
+ 12781 12835
= 12839 12825
= 12835 1
+ 1 12313
+ 12778 12842
+ 5 12330
+ 12781 12844
= 12845 1
+ 12508 12842
+ 51 12847
+ 12512 12844
+ 51 12849
= 12850 221
= 12849 1
+ 12304 12842
+ 1 12853
+ 344 12844
+ 5 12855
= 12856 8
spec 12541 12313 12542
refl 12854
law 12859
subst 12857 12853 12517 12858 12860
spec 12548 12842 12549
subst 12852 12854 12784 12861 12862
refl 12848
law 12864
subst 12851 12847 12784 12863 12865
spec 12827 12842 12828
subst 12846 12848 12785 12866 12867
* 1 12778
+ 12831 12869
* 5 12781
+ 12834 12871
= 12872 1
+ 12778 12869
+ 12781 12871
= 12875 12825
= 12871 1
+ 52 12590
+ 9014 12592
= 12879 1
+ 1 12590
+ 5 12592
= 12882 8
refl 12881
law 12884
subst 12883 12590 12313 12599 12885
+ 1 12592
= 12879 12887
refl 12878
law 12889
subst 12888 52 1 9076 12890
subst 12880 12881 12842 12886 12891
spec 9083 12508 9084
subst 12877 12878 12842 12892 12893
refl 12874
law 12895
subst 12876 12869 12842 12894 12896
+ 1 12871
= 12872 12898
= 12834 1
+ 11082 12631
+ 11082 12633
= 12902 1
+ 51 12631
+ 51 12633
= 12905 221
refl 12904
law 12907
subst 12906 12631 12508 12660 12908
= 12902 12664
refl 12901
law 12911
subst 12910 11082 51 11097 12912
subst 12903 12904 12778 12909 12913
spec 11104 12508 11105
subst 12900 12901 12778 12914 12915
refl 12870
law 12917
subst 12899 12831 12778 12916 12918
subst 12873 12874 12843 12897 12919
spec 9180 12778 12687
subst 12841 12870 12843 12920 12921
subst 12841 12843 12785 12868 12922
refl 12838
law 12924
subst 12840 12832 12785 12923 12925
+ 1 12835
= 12836 12927
refl 12833
law 12929
subst 12928 12831 12778 12916 12930
subst 12837 12838 12786 12926 12931
* 12780 1
+ 55 9178
= 12933 12934
spec 9181 221 9182
spec 12935 12778 12936
subst 12783 12833 12786 12932 12937
subst 12783 12786 12320 12830 12938
* 198 1
s 12940
* 12777 12941
* 12780 12310
= 12943 12933
= 12310 1
+ 12508 51
+ 12512 51
= 12947 1
+ 51 12304
+ 1 12949
spec 10440 12304 10442
+ 12304 51
+ 1 12952
+ 344 51
+ 5 12954
= 12955 8
= 12375 12712
spec 15 12304 1266
spec 12957 51 12958
refl 12953
law 12960
subst 12956 12952 12949 12959 12961
spec 12548 51 12549
subst 12948 12953 12950 12962 12963
subst 12948 12950 12778 12951 12964
s 12508
= 1 12947
+ 12508 0
s 12968
+ 12512 0
s 12970
= 12971 198
add0 12508
law 12973
refl 12969
law 12975
subst 12972 12968 12508 12974 12976
addS 12508 0
law 12978
subst 12948 12969 12966 12977 12979
refl 12946
law 12981
subst 12967 12946 12966 12980 12982
= 12310 198
= 12309 1
* 221 1
* 9177 5
= 12987 1
+ 55 12304
+ 9464 344
= 12990 12712
refl 12989
law 12992
subst 12991 55 1 9546 12993
spec 9180 1 12687
subst 12988 12989 12508 12994 12995
= 12309 64
refl 12940
law 12998
subst 12997 198 221 11565 12999
subst 12985 12986 12508 12996 13000
refl 12941
law 13002
subst 12984 12940 12508 13001 13003
subst 12945 12966 12946 12983 13004
subst 12945 12946 12778 12965 13005
refl 12942
law 13007
subst 12944 12941 12778 13006 13008
* 1 12310
= 12311 13010
s 198
= 12308 1
+ 221 51
+ 9177 51
= 13015 1
+ 51 11546
+ 51 11517
= 13018 221
refl 13017
law 13020
subst 13019 11546 221 11548 13021
spec 10972 51 11542
subst 13016 13017 12777 13022 13023
s 221
= 1 13015
+ 221 0
s 13027
+ 9177 0
s 13029
= 13030 198
add0 221
law 13032
refl 13028
law 13034
subst 13031 13027 221 13033 13035
addS 221 0
law 13037
subst 13016 13028 13025 13036 13038
refl 13014
law 13040
subst 13026 13014 13025 13039 13041
= 12308 198
refl 13012
law 13044
subst 13043 198 221 11565 13045
subst 13013 13025 13014 13042 13046
subst 13013 13014 12777 13024 13047
* 13012 12941
refl 13049
law 13050
subst 13011 13012 12777 13048 13051
subst 12312 12942 12779 13009 13052
subst 12312 12779 12320 12939 13053
subst 12312 12320 12323 12776 13054
subst 12307 198 5 3065 13055
mp 12300 12301 13056
intro 13057
mp 12297 1266 13058
intro 13059
gen 13060
mp 201 3056 13061
intro 13062
dne 13063
intro 13064
gen 13065
mp 352 12291 13066
intro 13067
spec 203 1 1266
mp 197 13069 3001
intro 13070
gen 13071
mp 343 13068 13072
intro 13073
imp 321 89
all 13075
= 7647 17
imp 13077 89
all 13078
imp 13079 89
imp 13080 89
imp 621 13081
imp 13082 89
imp 13083 89
all 13084
imp 13085 89
* 198 5
spec 305 13087 1266
spec 13086 17 13088
imp 629 89
all 13090
imp 13091 89
spec 13090 1 1266
imp 7654 629
* 386 1
+ 13095 5
= 13096 517
imp 13097 89
all 13098
imp 13099 89
imp 13100 89
imp 6588 13101
imp 13102 89
imp 13103 6962
all 13104
= 314 524
imp 13106 89
all 13107
imp 13108 89
imp 13109 89
imp 312 13110
imp 13111 89
= 524 323
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
imp 312 13117
imp 13118 89
imp 13112 13119
all 13120
all 13121
spec 334 117 1266
spec 13122 17 13123
spec 13105 5 13124
spec 13094 1 13125
mp 321 13126 1266
mp 330 13093 13127
intro 13128
mp 13092 1266 13129
intro 13130
gen 13131
mp 13076 13089 13132
intro 13133
dne 13134
gen 13135
gen 13136
gen 13137
mp 341 13074 13138
intro 13139
mp 320 1266 7777
intro 13141
dne 13142
mp 312 1266 13143
mp 318 1266 1266
intro 13145
intro 13146
mp 320 1266 13147
intro 13148
dne 13149
spec 469 1 1266
= 1 7790
subst 13152 314 132 1266 7798
subst 2695 314 323 7799 13153
mp 324 13151 13154
intro 13155
mp 471 1266 13156
intro 13157
gen 13158
mp 317 13150 13159
intro 13160
dne 13161
mp 327 13144 13162
intro 13163
intro 13164
gen 13165
gen 13166
gen 13167
gen 13168
mp 335 13140 13169
intro 13170
= 294 173
imp 13172 89
all 13173
imp 13174 89
imp 13175 89
imp 292 13176
imp 13177 89
imp 13178 89
all 13179
imp 13180 89
imp 304 13181
all 13182
= 3070 0
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
imp 3069 13188
imp 13189 89
imp 13190 89
all 13191
imp 13192 89
ind 304
+ 58 0
= 13195 0
imp 13196 89
all 13197
imp 13198 89
imp 13199 89
imp 225 13200
imp 13201 89
spec 13191 0 1266
mp 225 1266 11482
* 198 0
+ 13205 0
= 13206 0
spec 13197 0 1266
* 6 0
+ 13209 0
= 13210 1
mul0 198
law 13212
add0 13205
law 13214
subst 13211 13205 0 13213 13215
mp 13207 13208 13216
intro 13217
mp 13199 13204 13218
intro 13219
mp 13202 13203 13220
intro 13221
mp 13193 13194 13222
+ 576 5
= 13224 288
imp 13225 89
all 13226
imp 13227 89
imp 13228 89
imp 3085 13229
imp 13230 89
imp 13231 89
all 13232
imp 13233 89
mp 298 1266 1266
intro 13235
intro 13236
mp 300 1266 13237
intro 13238
dne 13239
+ 7832 5
= 13241 566
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
imp 3100 13246
imp 13247 89
imp 13248 89
all 13249
imp 13250 89
= 6 288
imp 13252 89
s 173
+ 13254 1
= 13255 566
imp 13256 89
all 13257
imp 13258 89
+ 576 173
= 13260 288
imp 13261 89
all 13262
imp 13263 89
imp 13264 89
imp 13259 13265
imp 13266 89
spec 13249 6 1266
imp 11516 89
+ 3282 1
= 13270 5
imp 13271 89
all 13272
imp 13273 89
imp 13269 13274
imp 2861 13275
spec 215 6 1266
spec 13276 288 13277
mp 6930 13278 1266
mp 13253 13279 1266
mp 13259 1266 13280
+ 293 6
= 13282 173
spec 13262 1 1266
+ 573 173
= 13285 1
s 294
s 7821
= 13288 198
refl 13287
law 13290
subst 13289 294 17 1266 13291
addS 293 5
law 13293
subst 13286 13287 173 13292 13294
mp 13283 13284 13295
intro 13296
mp 13264 13281 13297
intro 13298
mp 13267 13268 13299
intro 13300
mp 13251 1266 13301
intro 13302
+ 576 0
= 13304 288
imp 13305 89
all 13306
imp 13307 89
imp 13308 89
imp 2634 13309
imp 13310 89
spec 13249 0 1266
spec 225 117 1266
mp 2634 1266 13313
* 288 198
+ 13315 0
= 13316 173
spec 13306 198 1266
+ 8250 0
= 13319 1
+ 293 288
= 8094 1
+ 64 1
+ 64 173
= 13323 13324
= 1 566
= 1 173
refl 6
law 13328
subst 13327 6 288 1266 13329
refl 288
law 13331
subst 13326 288 6 13330 13332
+ 58 6
refl 13334
law 13335
subst 13325 6 288 13333 13336
subst 13322 13282 173 13295 13337
mulS 288 1
law 13339
add0 13315
law 13341
subst 13320 13315 13321 13340 13342
subst 13320 13321 173 13338 13343
mp 13317 13318 13344
intro 13345
mp 13308 13314 13346
intro 13347
mp 13311 13312 13348
intro 13349
mp 13251 1266 13350
intro 13351
mp 13253 13303 13352
intro 13353
dne 13354
mp 13251 1266 13355
intro 13356
gen 13357
mp 297 13240 13358
intro 13359
dne 13360
intro 13361
mp 300 1266 7984
intro 13363
dne 13364
mp 292 13362 13365
mp 13234 1266 13366
intro 13367
gen 13368
mp 303 1266 13369
intro 13370
dne 13371
intro 13372
gen 13373
mp 13183 13223 13374
gen 13375
mp 306 13171 13376
intro 13377
= 8 288
imp 13379 89
all 13380
imp 13381 89
imp 13382 273
imp 234 13383
all 13384
imp 13385 277
imp 13386 89
imp 13387 89
imp 234 13388
imp 13389 89
imp 13390 89
all 13391
imp 13392 89
imp 285 13393
all 13394
imp 1189 273
imp 234 13396
all 13397
imp 13398 205
imp 13399 89
imp 13400 89
imp 234 13401
imp 13402 89
imp 13403 89
all 13404
imp 13405 89
ind 285
= 59 173
imp 13408 89
all 13409
imp 13410 89
imp 1189 13411
imp 234 13412
all 13413
imp 107 89
imp 13414 13415
imp 13416 89
imp 13417 89
imp 225 13418
imp 13419 89
spec 13404 198 1266
= 221 0
imp 13422 89
all 13423
imp 13424 89
spec 186 0 1266
spec 2643 1 2644
spec 2642 0 13427
mp 234 13428 1266
mp 1189 13429 1266
mp 13425 13426 13430
intro 13431
dne 13432
intro 13433
intro 13434
gen 13435
mp 13414 1266 13436
mp 107 13437 7629
intro 13438
mp 13417 13204 13439
intro 13440
mp 13420 13421 13441
intro 13442
mp 13406 13407 13443
= 8 566
imp 13445 89
all 13446
imp 13447 89
imp 13448 273
imp 234 13449
all 13450
imp 640 89
imp 13451 13452
imp 13453 89
imp 13454 89
imp 234 13455
imp 13456 89
imp 13457 89
all 13458
imp 13459 89
* 5 173
= 221 13461
imp 13462 89
all 13463
imp 13464 89
* 17 288
= 59 13466
imp 13467 89
all 13468
imp 13469 89
imp 13382 13470
imp 234 13471
all 13472
= 118 13461
imp 13474 89
all 13475
imp 13476 89
imp 13477 89
imp 13473 13478
imp 13479 89
imp 13480 89
imp 13465 13481
imp 13482 89
spec 13458 12754 1266
spec 241 1 1266
spec 240 6 13485
mp 234 13486 1266
spec 225 5 1266
mp 3021 13487 13488
mp 13465 1266 13489
imp 13327 89
= 70 117
imp 13492 89
all 13493
imp 13494 89
= 70 153
imp 13496 89
all 13497
imp 13498 89
imp 13495 13499
spec 254 1 1266
spec 253 5 13501
spec 13500 173 13502
imp 368 421
imp 234 13504
spec 13505 1 1266
mp 234 13506 1266
spec 256 17 10802
spec 214 173 8357
mp 13382 13509 1266
mp 13491 13510 1266
mp 292 13508 13511
mp 269 13507 13512
mp 273 13503 13513
mp 13470 1266 13514
intro 13515
= 64 13461
spec 13468 5 1266
= 1452 13466
subst 2996 1 173 1266 2998
* 1 288
= 293 13521
spec 66 173 1266
spec 13522 5 13523
subst 13519 173 1 13520 13524
mp 13517 13518 13525
intro 13526
mp 13470 1266 13527
intro 13528
mp 13491 13516 13529
intro 13530
dne 13531
intro 13532
intro 13533
gen 13534
mp 13473 1266 13535
= 8 13461
imp 13537 89
all 13538
imp 13539 89
spec 6727 1 6728
spec 8509 12754 13541
mp 126 13542 1266
spec 264 1 1266
spec 263 6 13544
mp 3021 13545 13488
mp 13540 13543 13546
mp 13477 13536 13547
intro 13548
mp 13480 13490 13549
intro 13550
mp 13483 13484 13551
intro 13552
intro 13553
mp 126 1266 1266
intro 13555
intro 13556
mp 278 1266 13557
intro 13558
dne 13559
mp 126 13554 13560
intro 13561
mp 276 1266 1266
intro 13563
intro 13564
mp 278 1266 13565
intro 13566
dne 13567
mp 276 13562 13568
intro 13569
mp 279 1266 1266
intro 13571
intro 13572
mp 281 1266 13573
intro 13574
dne 13575
mp 279 13570 13576
intro 13577
mp 281 1266 6891
intro 13579
dne 13580
mp 234 13578 13581
intro 13582
mp 282 13583 1266
mp 13460 1266 13584
intro 13585
gen 13586
mp 284 1266 13587
intro 13588
dne 13589
intro 13590
gen 13591
mp 13395 13444 13592
gen 13593
mp 287 13378 13594
intro 13595
+ 9017 1
= 13597 69
imp 13598 89
all 13599
imp 13600 89
= 25 9017
imp 13602 89
all 13603
imp 13604 89
= 118 9812
imp 13606 89
all 13607
imp 13608 89
+ 9812 1
= 13610 5
imp 13611 89
all 13612
imp 13613 89
imp 13614 126
imp 13609 13615
spec 8510 9014 8511
spec 13616 59 13617
= 5 9014
spec 8360 9014 8361
= 1 9017
refl 9014
law 13622
subst 13621 9014 5 9040 13623
mp 13619 13620 13624
mp 13605 13618 13625
= 13610 153
imp 13627 89
all 13628
imp 13629 89
imp 234 13630
imp 3273 13631
= 152 1114
imp 13633 89
all 13634
imp 13635 89
imp 113 13636
imp 8559 13637
all 13638
= 1875 153
imp 13640 89
all 13641
imp 13642 89
imp 113 13643
imp 2686 13644
all 13645
all 13646
spec 162 5 1266
spec 13647 5 13648
spec 13639 51 13649
spec 13632 1 13650
mp 6922 13651 6924
mp 234 13652 1266
mp 13601 13626 13653
intro 13654
gen 13655
gen 13656
mp 265 13596 13657
intro 13658
+ 11519 1
= 13660 11517
imp 13661 89
all 13662
imp 13663 89
= 1709 18
imp 13665 89
all 13666
imp 13667 89
imp 13668 8507
all 13669
spec 171 5 1266
spec 13670 1 13671
spec 169 51 13672
= 174 11517
imp 13674 89
all 13675
imp 13676 89
= 13660 173
imp 13678 89
all 13679
imp 13680 89
+ 9963 1
= 13682 288
imp 13683 89
all 13684
imp 13685 89
= 13682 5
imp 13687 89
all 13688
imp 13689 89
imp 2861 13690
imp 13686 13691
+ 9189 1
= 13693 17
imp 13694 89
all 13695
imp 13696 89
= 13693 5
imp 13698 89
all 13699
imp 13700 89
imp 113 13701
imp 13697 13702
all 13703
spec 130 11517 1266
spec 13704 6 13705
spec 13692 11546 13706
= 11517 6
imp 11521 13690
spec 115 11517 1266
spec 13709 6 13710
subst 13327 6 9177 11535 13329
subst 11521 9177 6 13712 11518
mp 13708 13711 13713
mp 13681 13707 13714
= 7 11517
imp 13716 89
all 13717
imp 13718 89
imp 191 2861
imp 2703 13720
spec 6992 198 6993
spec 13721 11546 13722
mp 178 13723 1266
= 198 11546
imp 11545 191
spec 115 198 1266
spec 13726 11546 13727
subst 11549 11546 221 11548 11563
subst 11545 221 11546 13729 11565
mp 13725 13728 13730
mp 13719 13724 13731
mp 13677 13715 13732
mp 13664 13673 13733
intro 13734
gen 13735
gen 13736
mp 258 13659 13737
intro 13738
= 1226 353
imp 13740 89
all 13741
imp 13742 89
* 117 64
= 13744 69
spec 13741 64 1266
* 132 5178
= 13747 1
* 243 5
* 1114 17
= 13750 1452
refl 13749
law 13752
subst 13751 243 17 1266 13753
= 1 13750
spec 10313 1 10314
spec 5119 5 13756
subst 13755 13749 13744 13757 13753
subst 13748 13749 69 13754 13758
mp 13745 13746 13759
intro 13760
mp 13743 1266 13761
intro 13762
gen 13763
mp 246 1266 13764
intro 13765
dne 13766
intro 13767
gen 13768
gen 13769
gen 13770
mp 255 13739 13771
intro 13772
+ 11082 1
= 13774 69
imp 13775 89
all 13776
imp 13777 89
= 221 11082
imp 13779 89
all 13780
imp 13781 89
= 13774 5
imp 13783 89
all 13784
imp 13785 89
imp 13786 234
imp 13782 13787
spec 2643 11082 2644
spec 13788 59 13789
= 51 11082
= 51 1
imp 13792 234
spec 115 51 1266
spec 13793 11082 13794
= 1 11082
refl 11082
law 13797
subst 13796 11082 51 11097 13798
mp 13791 13795 13799
mp 13782 13790 13800
= 13774 153
imp 13802 89
all 13803
imp 13804 89
imp 234 13805
imp 498 13806
= 8571 1114
imp 13808 89
all 13809
imp 13810 89
imp 113 13811
imp 364 13812
all 13813
spec 8586 5 8587
spec 13814 51 13815
spec 13807 1 13816
mp 230 13817 1266
mp 234 13818 1266
mp 13778 13801 13819
intro 13820
intro 13821
gen 13822
gen 13823
mp 242 13773 13824
intro 13825
gen 3027
mp 226 13826 13827
intro 13828
spec 6992 1 6993
spec 10583 5 13830
spec 7375 1 7376
mp 113 13832 1266
mp 192 13833 1266
mp 191 13831 13834
mp 209 13835 1266
mp 6978 6979 13836
intro 13837
dne 13838
intro 13839
intro 13840
gen 13841
gen 13842
mp 220 13829 13843
intro 13844
mp 197 13069 1266
= 567 117
imp 13847 89
all 13848
imp 13849 89
spec 13848 1 1266
+ 566 5
= 13852 1
= 1 138
refl 140
law 13855
subst 13854 140 17 1266 13856
subst 1133 17 140 13857 1692
= 13852 133
+ 51 5795
+ 117 198
+ 132 6
= 1 13862
= 13862 1
+ 117 221
+ 132 9177
= 13866 1
+ 51 118
+ 51 1556
= 13869 221
spec 1785 1 1786
refl 13868
law 13872
subst 13870 118 5795 13871 13873
+ 132 221
+ 51 133
= 13875 13876
spec 9414 51 9415
spec 13877 1 13878
subst 13867 13868 13860 13874 13879
= 13862 133
refl 13861
law 13882
subst 13881 198 221 11565 13883
subst 13864 13865 13860 13880 13884
subst 13863 13861 13860 13885 13883
+ 9767 1
+ 9160 5
= 13888 1
+ 9160 1
= 13890 13876
spec 10973 117 10974
spec 13891 1 13892
subst 13889 13868 13860 13874 13893
= 13852 13
refl 670
law 13896
subst 13895 288 9767 9978 13897
subst 13853 13887 13860 13894 13898
subst 13853 13860 13861 13886 13899
subst 13859 198 5 3065 13900
subst 13853 140 17 13858 13901
mp 10578 13851 13902
intro 13903
mp 13850 1266 13904
intro 13905
gen 13906
mp 201 13846 13907
intro 13908
dne 13909
mp 10581 1266 13910
intro 13911
= 117 118
= 1 2264
refl 11523
law 13915
subst 13914 11523 17 11932 13916
subst 13913 0 1 2999 13917
subst 2420 25 5 1266 13918
mp 37 1266 13919
intro 13920
dne 13921
mp 10581 1266 13922
intro 13923
mp 197 13912 13924
intro 13925
dne 13926
mp 10581 1266 13927
intro 13928
gen 13929
mp 112 1266 13930
intro 13931
dne 13932
intro 13933
intro 13934
gen 13935
gen 13936
mp 216 13845 13937
intro 13938
imp 191 89
= 8 173
imp 13941 89
all 13942
imp 13943 89
imp 13940 13944
all 13945
imp 211 13946
all 13947
imp 102 89
imp 13949 1189
all 13950
ind 211
mp 102 1266 2067
intro 13953
dne 13954
intro 13955
gen 13956
mp 13951 13952 13957
= 25 288
imp 13959 89
all 13960
imp 13961 89
spec 180 1 1266
spec 179 17 13963
imp 13452 368
spec 13965 1 1266
imp 640 2666
spec 180 17 1266
spec 13967 1 13968
mp 126 13969 1266
subst 2638 198 5 3065 13970
mp 10581 1266 13971
intro 13972
mp 277 13966 13973
mp 269 13964 13974
subst 13448 198 5 3065 13975
mp 13962 1266 13976
intro 13977
gen 13978
mp 201 13846 13979
intro 13980
dne 13981
mp 13944 1266 13982
intro 13983
spec 102 6 1266
subst 13382 0 1 2999 13985
mp 13944 1266 13986
intro 13987
mp 197 13984 13988
intro 13989
dne 13990
intro 13991
gen 13992
intro 13993
gen 13994
mp 13948 13958 13995
mp 212 13939 13996
intro 13997
= 198 0
imp 13999 89
= 6 198
imp 14001 89
all 14002
imp 14003 89
imp 14000 14004
imp 203 14005
all 14006
imp 2974 89
= 0 198
imp 14009 89
all 14010
imp 14011 89
imp 14008 14012
ind 203
mp 2974 1266 2337
intro 14015
dne 14016
intro 14017
mp 14013 14014 14018
= 198 198
spec 14002 1 1266
refl 198
law 14022
mp 14020 14021 14023
intro 14024
intro 14025
intro 14026
gen 14027
mp 14007 14019 14028
mp 204 13998 14029
intro 14030
mp 191 13831 1266
spec 115 1 1266
spec 114 5 14033
subst 1160 5 1 1266 3064
mp 2996 14034 14035
mp 209 14032 14036
mp 6978 6979 14037
intro 14038
intro 14039
gen 14040
gen 14041
mp 195 14031 14042
intro 14043
nz 1
law 14045
+ 5 198
= 14047 1474
+ 1 6
= 14049 11551
= 6 0
imp 14050 14051
+ 1 173
= 14053 13
= 173 5
imp 14054 14055
all 14056
spec 46 198 1266
spec 14057 0 14058
spec 14052 5 14059
+ 17 6
= 14061 1
= 1 11523
refl 1474
law 14064
subst 14063 1474 5 1476 14065
subst 11500 5 1474 14066 1266
+ 17 9177
= 14068 1
+ 17 221
= 14070 11510
spec 9264 51 9265
spec 14071 1 14072
subst 14069 10439 11497 11508 14073
= 14061 25
refl 14047
law 14076
subst 14075 198 221 11565 14077
subst 14062 10438 11497 14074 14078
subst 14062 11497 7 11540 14079
subst 14062 7 1474 14067 14080
mp 14048 14060 14081
mp 13999 14046 14082
mp 89 1266 14083
intro 14084
gen 14085
mp 184 1266 14086
intro 14087
dne 14088
intro 14089
gen 14090
mp 187 14044 14091
intro 14092
spec 2701 1 1266
+ 288 5
= 14095 198
= 1 140
refl 25
law 14098
subst 14097 25 5 1266 14099
subst 1160 5 25 14100 3064
= 14095 1
+ 51 42
s 25
s 140
= 1 14105
= 14105 1
+ 42 51
+ 5966 51
= 14109 1
+ 1 11501
spec 10440 17 10442
+ 1 11519
+ 5 9963
= 14114 8
refl 14113
law 14116
subst 14115 11519 11501 11927 14117
+ 5966 1
= 14119 9262
spec 22 17 8964
spec 14120 51 14121
subst 14110 14113 14111 14118 14122
subst 14110 14111 14103 14112 14123
s 42
= 1 14109
+ 42 0
s 14127
+ 5966 0
s 14129
= 14130 198
add0 42
law 14132
refl 14128
law 14134
subst 14131 14127 42 14133 14135
addS 42 0
law 14137
subst 14110 14128 14125 14136 14138
refl 14108
law 14140
subst 14126 14108 14125 14139 14141
= 14105 198
refl 14104
law 14144
subst 14143 25 42 6003 14145
subst 14107 14125 14108 14142 14146
subst 14107 14108 14103 14124 14147
subst 14106 14104 14103 14148 14145
+ 9767 5
= 14150 1
+ 51 140
= 14152 221
refl 11510
law 14154
subst 14153 25 42 6003 14155
= 13887 13868
spec 10973 17 10974
spec 14157 1 14158
subst 14151 11510 14103 14156 14159
= 14095 13
refl 174
law 14162
subst 14161 173 11501 11942 14163
subst 14102 11509 14103 14160 14164
subst 14102 14103 14104 14149 14165
subst 14096 25 5 14101 14166
mp 175 14094 14167
intro 14168
mp 2703 1266 14169
intro 14170
gen 14171
mp 112 1266 14172
intro 14173
dne 14174
intro 14175
gen 14176
gen 14177
mp 181 14093 14178
intro 14179
spec 135 1 1266
+ 118 5
= 14182 18
= 1709 118
= 1556 117
imp 14184 14185
= 6358 8
= 5520 5
imp 14187 14188
all 14189
spec 40 118 1266
spec 14190 17 14191
spec 14186 5 14192
+ 1556 17
= 14194 1
+ 1 5966
+ 138 5
= 1 14197
= 14197 1
+ 781 5
= 14200 1
+ 5 5795
spec 32 117 9280
+ 17 1556
= 14204 25
refl 9262
law 14206
subst 14205 118 5795 13871 14207
+ 781 1
+ 17 133
= 14209 14210
spec 8928 117 8929
spec 14211 1 14212
subst 14201 9262 14202 14208 14213
subst 14201 14202 14196 14203 14214
= 14197 13
refl 164
law 14217
subst 14216 140 5966 6290 14218
subst 14199 14119 14196 14215 14219
subst 14198 164 14196 14220 14218
+ 5795 5
+ 5 132
+ 14223 17
= 14224 1
+ 1 140
+ 5 138
= 14227 8
refl 14226
law 14229
subst 14228 140 5966 6290 14230
+ 14223 1
= 14232 5655
spec 22 117 8964
spec 14233 5 14234
subst 14225 14226 14196 14231 14235
= 14194 42
refl 14182
law 14238
subst 14237 118 5795 13871 14239
subst 14195 14222 14196 14236 14240
subst 14195 14196 164 14221 14241
subst 14195 164 18 1266 14242
mp 14183 14193 14243
mp 119 14181 14244
intro 14245
mp 137 1266 14246
intro 14247
gen 14248
mp 167 1266 14249
intro 14250
dne 14251
intro 14252
gen 14253
gen 14254
gen 14255
mp 172 14180 14256
intro 14257
+ 864 1
= 14259 151
imp 14260 89
all 14261
imp 14262 89
+ 4785 1
= 14264 864
imp 14265 89
all 14266
imp 14267 89
+ 5037 1226
+ 864 14269
= 14270 151
spec 14266 14269 1266
+ 848 64
+ 4785 14273
= 14274 1459
= 1 5518
refl 480
law 14277
subst 14276 480 132 1266 14278
subst 2210 132 480 14279 2829
* 5518 5
+ 848 14281
+ 4785 14282
* 5518 1
= 14283 14284
= 1 1556
refl 118
law 14287
subst 14286 118 17 1266 14288
subst 1133 17 118 14289 1692
= 14283 1
+ 5037 4979
+ 2890 14292
+ 64 14293
* 480 118
* 5518 1556
= 1 14296
= 14296 1
+ 5 369
* 14299 5795
+ 17 517
* 14301 14223
= 14302 1
+ 64 5037
+ 2890 4979
+ 14304 14305
+ 5178 848
+ 5051 4990
+ 14307 14308
= 14309 1
+ 5037 14305
+ 64 14311
+ 848 14308
+ 5178 14313
= 14314 9652
+ 848 5130
+ 5051 10958
= 14316 14317
spec 11985 2890 11986
spec 14318 4979 14319
refl 14312
law 14321
subst 14315 14311 14293 14320 14322
+ 14307 1
+ 5178 10958
= 14324 14325
spec 9758 5037 9759
spec 14326 14305 14327
subst 14310 14312 14294 14323 14328
* 5 5795
* 369 5795
+ 14330 14331
* 17 14223
* 517 14223
+ 14333 14334
= 14335 1
+ 14304 14331
+ 14307 14334
= 14338 14324
= 14334 1
+ 735 864
+ 797 4785
= 14342 1
+ 2890 864
+ 5051 4785
= 14345 5130
spec 5044 117 5045
refl 14344
law 14348
subst 14346 864 4979 14347 14349
+ 1 4785
= 14342 14351
refl 14341
law 14353
subst 14352 735 2890 5061 14354
subst 14343 14344 14305 14350 14355
* 517 8
+ 797 799
= 14357 14358
spec 2016 1 2017
spec 14359 117 14360
subst 14340 14341 14305 14356 14361
refl 14337
law 14363
subst 14339 14331 14305 14362 14364
+ 1 14334
= 14335 14366
= 14333 1
+ 59 5037
+ 69 848
= 14370 11806
refl 14369
law 14372
subst 14371 59 64 11018 14373
spec 9031 1 9032
spec 72 117 14375
subst 14368 14369 14304 14374 14376
refl 14332
law 14378
subst 14367 14330 14304 14377 14379
subst 14336 14337 14306 14365 14380
* 14301 1
+ 70 799
= 14382 14383
* 140 1
+ 243 59
= 14385 14386
all 14387
spec 80 5 1266
spec 14388 369 14389
spec 14384 5795 14390
subst 14303 14332 14306 14381 14391
subst 14303 14306 14294 14329 14392
* 14299 118
* 14301 1556
= 14395 14382
refl 14394
law 14397
subst 14396 118 5795 13871 14398
* 1 1556
= 14296 14400
spec 6073 5 6074
refl 14295
law 14403
subst 14401 480 14299 14402 14404
subst 14298 14394 14300 14399 14405
subst 14298 14300 14294 14393 14406
subst 14297 14295 14294 14407 14404
+ 2890 5037
+ 64 14409
+ 4979 14410
+ 5051 848
+ 5178 14412
+ 4990 14413
= 14414 1
+ 4979 14409
+ 64 14416
+ 4990 14412
+ 5178 14418
= 14419 9652
= 14418 1
+ 4979 5037
+ 2890 14422
+ 4990 848
+ 5051 14424
= 14425 5130
+ 4990 1
+ 1 4990
= 14427 14428
spec 15 4979 1266
spec 14429 5037 14430
refl 14423
law 14432
subst 14426 14422 14292 14431 14433
+ 4990 5130
+ 5051 14427
= 14435 14436
* 369 524
+ 14438 8
+ 14438 1
+ 5 14440
= 14439 14441
all 14442
spec 34 4979 1266
spec 14443 2890 14444
spec 14437 5037 14445
subst 14421 14423 14293 14434 14446
refl 14417
law 14448
subst 14420 14416 14293 14447 14449
+ 4990 9652
+ 5178 14427
= 14451 14452
spec 14443 64 14444
spec 14453 14409 14454
subst 14415 14417 14294 14450 14455
* 480 1
+ 5037 14457
+ 4979 14458
+ 4990 14282
= 14460 14427
= 14282 1
+ 64 2890
+ 5037 14463
+ 5178 5051
+ 848 14465
= 14466 1
+ 5037 2890
+ 64 14468
+ 848 5051
+ 5178 14470
= 14471 9652
spec 11807 2890 11808
refl 14469
law 14474
subst 14472 14468 14409 14473 14475
+ 848 9652
= 14477 14325
spec 11985 64 11986
spec 14478 2890 14479
subst 14467 14469 14410 14476 14480
= 14282 10958
= 14281 1
* 14299 1
* 14301 5
= 14485 1
+ 59 735
+ 69 797
= 14488 1
+ 64 735
+ 5178 797
= 14491 9652
refl 14490
law 14493
subst 14492 735 2890 5061 14494
= 14488 1985
refl 14487
law 14497
subst 14496 59 64 11018 14498
subst 14489 14490 14463 14495 14499
spec 14384 1 14390
subst 14486 14487 14463 14500 14501
= 14281 64
refl 14457
law 14504
subst 14503 480 14299 14402 14505
subst 14483 14484 14463 14502 14506
refl 14458
law 14508
subst 14482 14457 14463 14507 14509
subst 14462 14464 14410 14481 14510
refl 14459
law 14512
subst 14461 14458 14410 14511 14513
+ 1 14282
= 14283 14515
+ 864 14458
refl 14517
law 14518
subst 14516 864 4979 14347 14519
subst 14291 14459 14411 14514 14520
subst 14291 14411 14294 14456 14521
subst 14291 14294 14295 14408 14522
subst 14285 118 17 14290 14523
subst 14275 480 132 14280 14524
mp 14271 14272 14525
intro 14526
mp 14268 1266 14527
intro 14528
gen 14529
mp 121 1266 14530
intro 14531
dne 14532
mp 14263 1266 14533
intro 14534
gen 14535
mp 136 1266 14536
intro 14537
dne 14538
intro 14539
intro 14540
gen 14541
gen 14542
gen 14543
gen 14544
mp 163 14258 14545
intro 14546
+ 817 1
= 14548 138
imp 14549 89
all 14550
imp 14551 89
+ 5469 1
= 14553 817
imp 14554 89
all 14555
imp 14556 89
+ 817 8
= 14558 138
spec 14555 8 1266
+ 5469 18
= 14561 5795
+ 5518 1
= 14561 14563
= 14561 1
+ 5 5609
+ 1 14566
+ 480 118
+ 5518 1556
= 1 14569
= 14569 1
+ 14299 5795
+ 14301 14223
= 14573 1
+ 1 5609
+ 5 14575
spec 32 5609 9280
+ 369 5795
+ 5 14578
+ 517 14223
+ 17 14580
= 14581 25
= 14580 1
+ 1 817
+ 5 5469
= 14585 8
spec 6073 117 6074
refl 14584
law 14588
subst 14586 817 5609 14587 14589
+ 524 8
+ 5 1927
= 14591 14592
all 14593
spec 34 369 1266
spec 14594 1 14595
spec 5957 117 14596
subst 14583 14584 14575 14590 14597
refl 14579
law 14599
subst 14582 14578 14575 14598 14600
+ 14301 1
+ 17 1916
= 14602 14603
spec 8928 369 8929
spec 14604 5795 14605
subst 14574 14579 14576 14601 14606
subst 14574 14576 14567 14577 14607
+ 14299 118
+ 14301 1556
= 14610 14602
refl 14609
law 14612
subst 14611 118 5795 13871 14613
+ 1 1556
= 14569 14615
refl 14568
law 14617
subst 14616 480 14299 14402 14618
subst 14571 14609 14572 14614 14619
subst 14571 14572 14567 14608 14620
subst 14570 14568 14567 14621 14618
+ 5609 13
+ 5619 1636
= 14624 1
+ 1 14299
+ 117 14626
+ 5 14301
+ 132 14628
= 14629 1
+ 117 14299
+ 1 14631
+ 132 14301
+ 5 14633
= 14634 8
+ 132 25
= 14636 14210
spec 9414 5 9415
spec 14637 369 14638
refl 14632
law 14640
subst 14635 14631 14566 14639 14641
spec 5656 14299 9422
subst 14630 14632 14567 14642 14643
+ 369 13
+ 117 14645
+ 517 1636
+ 132 14647
= 14648 133
= 14647 1
+ 1 480
+ 5 5518
= 14652 8
refl 14651
law 14654
subst 14653 480 14299 14402 14655
spec 5957 5 14596
subst 14650 14651 14626 14656 14657
refl 14646
law 14659
subst 14649 14645 14626 14658 14660
+ 5619 1
+ 132 1916
= 14662 14663
= 1720 9411
all 14665
spec 23 117 1266
spec 14666 369 14667
spec 14664 13 14668
subst 14625 14646 14627 14661 14669
subst 14625 14627 14567 14644 14670
+ 5609 8
+ 5619 18
= 14673 14662
refl 14672
law 14675
subst 14674 8 13 1668 14676
+ 1 18
= 14561 14678
refl 14558
law 14680
subst 14679 817 5609 14587 14681
subst 14565 14672 14623 14677 14682
subst 14565 14623 14567 14671 14683
subst 14565 14567 14568 14622 14684
subst 14564 118 17 14290 14685
subst 14562 480 132 14280 14686
mp 14559 14560 14687
intro 14688
mp 14557 1266 14689
intro 14690
gen 14691
mp 121 1266 14692
intro 14693
dne 14694
mp 14552 1266 14695
intro 14696
gen 14697
mp 136 1266 14698
intro 14699
dne 14700
intro 14701
intro 14702
gen 14703
gen 14704
gen 14705
gen 14706
mp 150 14547 14707
intro 14708
= 5654 17
spec 2684 8 1266
+ 369 18
= 14712 1
= 14712 13
= 1 5520
subst 14715 1556 117 1266 6532
subst 2173 117 1556 14716 4192
+ 1 14223
+ 5520 5
= 1 14719
= 14719 1
+ 5570 5
= 14722 1
+ 5 1784
spec 32 132 9280
+ 17 480
= 14726 25
spec 5215 1 5216
refl 5655
law 14729
subst 14727 133 1784 14728 14730
+ 5570 1
+ 17 1725
= 14732 14733
spec 8928 132 8929
spec 14734 1 14735
subst 14723 5655 14724 14731 14736
subst 14723 14724 14718 14725 14737
= 14719 13
spec 5215 5 5216
refl 1709
law 14741
subst 14739 1556 14223 14740 14742
subst 14721 14232 14718 14738 14743
subst 14720 1709 14718 14744 14742
+ 132 13
+ 369 1636
= 14747 1
+ 5 5520
= 14749 8
refl 14615
law 14751
subst 14750 1556 14223 14740 14752
spec 5958 1 5959
spec 9413 5 14754
subst 14748 14615 14718 14753 14755
= 14712 1725
refl 5654
law 14758
subst 14757 8 13 1668 14759
subst 14713 14746 14718 14756 14760
subst 14713 14718 1709 14745 14761
subst 14714 1556 117 14717 14762
subst 14713 118 17 14290 14763
mp 14710 14711 14764
intro 14765
mp 2686 1266 14766
intro 14767
gen 14768
mp 121 1266 14769
intro 14770
dne 14771
mp 8507 1266 14772
intro 14773
gen 14774
mp 121 1266 14775
intro 14776
dne 14777
intro 14778
intro 14779
gen 14780
gen 14781
gen 14782
mp 131 14709 14783
intro 14784
= 1474 1
spec 111 0 1266
= 11523 1
subst 14788 5 1 1266 1476
mp 14786 14787 14789
intro 14790
intro 14791
gen 14792
gen 14793
mp 116 14785 14794
intro 14795
= 11546 198
spec 105 51 1266
= 1 6
subst 14799 198 221 11565 14023
subst 11550 221 198 14800 11548
mp 14797 14798 14801
intro 14802
gen 14803
mp 108 14796 14804
intro 14805
spec 100 1 1266
mp 3 14807 2361
intro 14808
gen 14809
mp 103 14806 14810
intro 14811
= 11551 1
spec 95 0 1266
mp 14813 14814 11555
intro 14815
gen 14816
mp 98 14812 14817
intro 14818
* 1 0
= 14820 0
spec 90 0 1266
mul0 1
law 14823
mp 14821 14822 14824
intro 14825
gen 14826
mp 93 14819 14827
intro 14828
* 69 198
* 5 198
* 17 14831
= 14830 14832
imp 84 14833
all 14834
* 59 0
* 5 14820
= 14836 14837
ind 84
* 69 0
= 14840 1
= 1445 70
= 1 2976
refl 14820
law 14844
subst 14843 14820 0 14824 14845
refl 2976
law 14847
subst 14842 0 14820 14846 14848
= 1 1445
mul0 5
law 14851
subst 14850 2976 0 14852 14848
subst 2328 2976 14837 14849 14853
mul0 59
law 14855
subst 14841 0 14837 14854 14856
mp 14838 14839 14857
* 353 6
= 14859 1
+ 82 69
* 353 5
+ 14862 353
= 14863 1
+ 83 69
+ 12233 353
= 14866 1
+ 59 5
* 17 14868
+ 69 17
* 117 14870
= 14871 243
* 17 6
= 1 14873
mulS 5 1
law 14875
refl 14831
law 14877
subst 14874 14831 14868 14876 14878
refl 14869
law 14880
subst 14872 14868 14831 14879 14881
= 1 14871
* 117 1052
+ 12233 243
= 14884 14885
spec 5137 59 5138
spec 14886 5 14887
subst 14883 14869 14865 14888 14881
subst 14867 14869 14832 14882 14889
= 14863 11306
refl 14861
law 14892
subst 14891 82 83 1266 14893
subst 14864 14865 14832 14890 14894
mulS 69 1
law 14896
subst 14860 14861 14832 14895 14897
intro 14898
gen 14899
mp 14835 14858 14900
gen 14901
gen 14902
mp 87 14829 14903
intro 14904
* 767 5
= 14906 1
* 1 18
* 5 767
= 14909 1
+ 1452 64
+ 5037 5178
= 14912 1
+ 70 64
+ 153 5178
= 14915 2074
spec 66 1 1266
spec 65 5 14917
refl 14914
law 14919
subst 14916 64 59 14918 14920
+ 1 5178
= 14912 14922
spec 65 17 14917
refl 14911
law 14925
subst 14923 1452 70 14924 14926
subst 14913 14914 77 14921 14927
* 5 118
+ 5037 59
= 14929 14930
spec 73 17 9068
spec 14931 5 14932
subst 14910 14911 77 14928 14933
* 767 1
* 1 767
= 14935 14936
spec 66 18 1266
spec 14937 1 14938
subst 14907 14908 77 14934 14939
gen 14940
gen 14941
gen 14942
mp 81 14905 14943
intro 14944
* 17 14047
* 17 198
+ 69 14947
= 14946 14948
imp 72 14949
all 14950
* 5 11551
+ 59 2976
= 14952 14953
ind 72
* 17 1474
= 14956 1
= 69 1
+ 59 0
+ 69 0
= 14960 1052
refl 14959
law 14962
subst 14961 0 2976 14853 14963
= 1 14960
add0 59
law 14966
subst 14965 14959 59 14967 14963
subst 14958 14959 14953 14964 14968
= 14956 70
refl 14952
law 14971
subst 14970 11551 1 11555 14972
subst 14957 59 14953 14969 14973
mp 14954 14955 14974
* 117 14061
= 14976 1
* 17 9
s 18
* 117 14979
= 14980 1
+ 68 17
* 117 18
+ 14983 117
= 14984 1
+ 71 17
+ 353 153
+ 14987 117
= 14988 1
+ 70 17
+ 69 14990
+ 153 117
+ 353 14992
= 14993 1073
* 117 6
= 1 14995
mulS 17 1
law 14997
refl 14947
law 14999
subst 14996 14947 14990 14998 15000
refl 14991
law 15002
subst 14994 14990 14947 15001 15003
+ 14987 1
+ 353 2074
= 15005 15006
+ 2424 1
+ 1104 8
= 15008 15009
all 15010
spec 23 69 1266
spec 15011 70 15012
spec 15007 17 15013
subst 14989 14991 14948 15004 15014
= 14984 5795
refl 14982
law 15017
subst 15016 68 71 1266 15018
subst 14985 14986 14948 15015 15019
mulS 17 8
law 15021
subst 14981 14982 14948 15020 15022
= 14976 243
addS 5 1
law 15025
refl 14946
law 15027
subst 15024 14047 9 15026 15028
subst 14977 14978 14948 15023 15029
intro 15030
gen 15031
mp 14951 14975 15032
gen 15033
gen 15034
mp 75 14945 15035
intro 15036
= 14831 13087
imp 65 15038
all 15039
= 14820 48
ind 65
= 2976 1
= 1 2364
spec 49 1 1266
refl 48
law 15046
subst 15044 48 0 15045 15047
subst 15043 0 48 15048 14824
mp 15041 15042 15049
= 14873 1
= 14870 1
+ 64 5
* 6 17
= 1 15054
spec 62 1 1266
spec 61 5 15056
refl 13087
law 15058
subst 15055 13087 15053 15057 15059
= 14870 42
refl 14868
law 15062
subst 15061 59 64 1266 15063
subst 15052 15053 13087 15060 15064
subst 15051 14868 13087 15065 14876
intro 15066
gen 15067
mp 15040 15050 15068
gen 15069
mp 67 15037 15070
intro 15071
* 6 198
+ 14831 198
= 15073 15074
imp 61 15075
all 15076
+ 14820 0
= 13205 15078
ind 61
= 13209 1
+ 2976 0
= 1 15082
add0 14820
law 15084
refl 15078
law 15086
subst 15083 15078 14820 15085 15087
subst 2328 14820 15078 15088 14846
subst 15081 0 15078 15089 13213
mp 15079 15080 15090
* 173 6
= 15092 1
+ 2716 173
= 15094 1
+ 60 6
+ 69 5
+ 15097 173
= 15098 1
+ 60 5
s 15100
+ 15097 17
s 15102
= 15103 1
+ 14868 1
s 15105
+ 14870 5
s 15107
= 15108 1
+ 14868 198
+ 14870 6
= 15111 14049
refl 15110
law 15113
subst 15112 14868 14831 14879 15114
= 1 15111
addS 14868 1
law 15117
subst 15116 15110 15106 15118 15114
subst 15109 15110 15074 15115 15119
= 15103 198
+ 15097 1
+ 1052 5
= 15122 15123
+ 450 1
+ 1073 5
= 15125 15126
all 15127
spec 29 59 1266
spec 15128 1 15129
spec 15124 5 15130
refl 15101
law 15132
subst 15121 15100 15105 15131 15133
subst 15104 15106 15074 15120 15134
addS 60 5
law 15136
subst 15099 15101 15074 15135 15137
= 15094 14053
subst 15139 58 60 1266 13336
subst 15095 15096 15074 15138 15140
mulS 6 1
law 15142
subst 15093 13334 15074 15141 15143
intro 15144
gen 15145
mp 15077 15091 15146
gen 15147
mp 63 15072 15148
intro 15149
* 51 198
= 15151 198
imp 56 15152
all 15153
* 51 0
= 15155 0
ind 56
mul0 51
law 15158
mp 15156 15157 15159
* 51 6
= 15161 1
+ 55 51
+ 9464 51
= 15164 1
+ 55 0
s 15166
+ 9464 0
s 15168
= 15169 1
s 55
s 9464
= 15172 198
refl 15171
law 15174
subst 15173 55 1 1266 15175
= 15169 198
add0 55
law 15178
refl 15167
law 15180
subst 15177 15166 55 15179 15181
subst 15170 15171 198 15176 15182
addS 55 0
law 15184
subst 15165 15167 198 15183 15185
mulS 51 1
law 15187
subst 15162 15163 198 15186 15188
intro 15189
gen 15190
mp 15154 15160 15191
mp 57 15150 15192
intro 15193
= 9014 1
+ 14820 1
+ 2976 5
= 15197 1
= 15197 13
refl 15196
law 15200
subst 15199 14820 0 14824 15201
subst 15198 2 1 2361 15202
mulS 1 0
law 15204
subst 15195 15196 1 15203 15205
gen 15206
mp 54 15194 15207
intro 15208
* 0 198
= 15210 0
imp 49 15211
all 15212
* 0 0
= 15214 0
ind 49
mul0 0
law 15217
mp 15215 15216 15218
* 0 6
= 15220 1
+ 48 0
+ 2364 0
= 15223 1
add0 48
law 15225
subst 15224 48 0 1266 15226
mulS 0 1
law 15228
subst 15221 15222 0 15227 15229
intro 15230
gen 15231
mp 15213 15219 15232
mp 50 15209 15233
intro 15234
= 118 25
imp 15236 7820
= 133 8
imp 15238 2438
all 15239
spec 40 17 1266
spec 15240 5 15241
spec 15237 1 15242
= 140 1
= 5966 1
spec 14 5 11547
subst 15245 13 8 15246 1266
subst 15244 42 8 15247 6003
mp 36 15243 15248
intro 15249
gen 15250
gen 15251
gen 15252
mp 47 15235 15253
intro 15254
+ 17 198
= 15256 14047
imp 15257 37
imp 38 15258
all 15259
= 1474 11551
imp 15261 109
ind 38
subst 14788 11551 1 11555 1266
subst 1121 1474 1 15264 14066
intro 15265
mp 15262 15263 15266
= 14104 9
inj 25 8
law 15269
+ 117 6
= 15271 1
subst 15272 14047 9 15026 1266
= 1 15271
addS 17 1
law 15275
refl 15256
law 15277
subst 15274 15256 14104 15276 15278
subst 14107 15256 9 15273 15279
mp 15268 15270 15280
mp 36 1266 15281
intro 15282
intro 15283
gen 15284
mp 15260 15267 15285
gen 15286
gen 15287
mp 41 15255 15288
intro 15289
+ 117 18
= 15291 1
+ 767 5
= 15293 1
+ 1636 1
+ 783 1
= 15296 9679
spec 8928 17 8929
spec 15297 1 15298
= 15293 13
spec 6001 5 6002
refl 19
law 15302
subst 15300 18 1636 15301 15303
subst 15294 15295 31 15299 15304
= 1 15293
+ 767 1
= 15307 9678
spec 5671 5 5672
spec 15308 1 15309
subst 15306 19 20 15310 15303
subst 15292 19 31 15305 15311
gen 15312
gen 15313
gen 15314
mp 35 15290 15315
intro 15316
+ 17 13
+ 140 17
= 1 15319
spec 5671 1 5672
spec 8927 5 15321
refl 26
law 15323
subst 15320 26 15318 15322 15324
= 15291 118
refl 20
law 15327
subst 15326 8 13 1668 15328
subst 15292 15318 26 15325 15329
subst 15294 20 26 15330 15310
gen 15331
gen 15332
gen 15333
mp 30 15317 15334
intro 15335
+ 18 198
+ 17 14047
= 15337 15338
imp 21 15339
all 15340
+ 8 0
+ 5 11551
= 15342 15343
ind 21
+ 18 0
= 15346 1
= 18 25
= 1 1474
refl 11551
law 15350
subst 15349 11551 1 11555 15351
refl 8
law 15353
subst 15348 1 11551 15352 15354
add0 8
law 15356
subst 15347 8 15343 15355 15357
mp 15344 15345 15358
+ 767 6
= 15360 1
s 19
s 15293
= 15363 1
s 20
s 15291
= 15366 1
+ 17 9
+ 117 14979
= 15369 118
= 1 14061
subst 15371 14047 9 15026 14077
refl 15368
law 15373
subst 15370 9 14047 15372 15374
= 1 15369
addS 17 8
law 15377
subst 15376 15368 15365 15378 15374
subst 15367 15368 15338 15375 15379
= 15363 198
refl 15362
law 15382
subst 15381 19 20 1266 15383
subst 15364 15365 15338 15380 15384
addS 18 1
law 15386
subst 15361 15362 15338 15385 15387
intro 15388
gen 15389
mp 15341 15359 15390
gen 15391
gen 15392
mp 24 15336 15393
intro 15394
= 14047 11492
imp 14 15396
all 15397
= 11551 2
ind 14
= 1 1710
refl 2
law 15402
subst 15401 2 1 2361 15403
subst 14786 1 2 15404 11555
mp 15399 15400 15405
= 14979 1
s 13
= 1 11495
spec 11 1 1266
spec 10 5 15410
subst 15409 11492 15408 15411 11567
= 14979 198
refl 9
law 15414
subst 15413 8 13 1266 15415
subst 15407 15408 11492 15412 15416
subst 14062 9 11492 15417 15026
intro 15418
gen 15419
mp 15398 15406 15420
gen 15421
mp 16 15395 15422
intro 15423
+ 6 198
s 14047
= 15425 15426
imp 10 15427
all 15428
+ 198 0
= 15430 11552
ind 10
+ 6 0
= 15433 1
subst 14001 1 11551 15352 14023
add0 198
law 15436
subst 15434 198 11552 15435 15437
mp 15431 15432 15438
+ 173 6
= 15440 1
s 7
s 11498
= 15443 1
s 9
s 14979
= 15446 198
refl 15445
law 15448
subst 15447 9 14047 15372 15449
= 15443 198
refl 15442
law 15452
subst 15451 7 9 1266 15453
subst 15444 15445 15426 15450 15454
addS 6 1
law 15456
subst 15441 15442 15426 15455 15457
intro 15458
gen 15459
mp 15429 15439 15460
gen 15461
mp 12 15424 15462
intro 15463
+ 0 198
= 15465 198
imp 3 15466
all 15467
+ 0 0
= 15469 0
ind 3
add0 0
law 15472
mp 15470 15471 15473
+ 0 6
= 15475 1
s 2
s 1710
= 15478 198
refl 15477
law 15480
subst 15479 2 1 1266 15481
addS 0 1
law 15483
subst 15476 15477 198 15482 15484
intro 15485
gen 15486
mp 15468 15474 15487
mp 4 15464 15488"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((n0 + (n2 * n10)) = (n1 + (n2 * n11))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n10 : Nat, ((n3 = ((n10 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n4))) → False)) → False) → (((∀ n10 : Nat, ((n3 = ((n10 * (Nat.succ ((Nat.succ n7) * n4))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n7) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n4))) → False)) → False) → (((∀ n13 : Nat, ((n3 = ((n13 * (Nat.succ ((Nat.succ n10) * n4))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n6))) → False)) → False) → (((∀ n13 : Nat, ((n5 = ((n13 * (Nat.succ ((Nat.succ n10) * n6))) + n12)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (n13 + (n0 * n11))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n4))) → False)) → False) → (((∀ n14 : Nat, ((n3 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n4))) + (n13 + (n0 * n11)))) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n13 + (n1 * n12))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n6))) + (n13 + (n1 * n12)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n8 + (n2 * n10)) = (n9 + (n2 * n11))) → False)) → False) → False)) → False))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n0 + (n1 * n3)) = (n2 + (n1 * n4))) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False)) → ((((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False)) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, ((n0 + (n2 * n10)) = (n1 + (n2 * n11))))) → (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n10 : Nat, (n3 = ((n10 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) → (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n4)))) ∧ (∃ n10 : Nat, (n3 = ((n10 * (Nat.succ ((Nat.succ n7) * n4))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n9)))) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n7)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n4)))) ∧ (∃ n13 : Nat, (n3 = ((n13 * (Nat.succ ((Nat.succ n10) * n4))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n6)))) ∧ (∃ n13 : Nat, (n5 = ((n13 * (Nat.succ ((Nat.succ n10) * n6))) + n12)))) → (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (n13 + (n0 * n11))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n4)))) ∧ (∃ n14 : Nat, (n3 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n4))) + (n13 + (n0 * n11)))))) ∧ ((∃ n14 : Nat, (((Nat.succ (n13 + (n1 * n12))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n6))) + (n13 + (n1 * n12)))))))))))))) → (∃ n10 : Nat, (∃ n11 : Nat, ((n8 + (n2 * n10)) = (n9 + (n2 * n11))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n0 + (n1 * n3)) = (n2 + (n1 * n4))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))) → (((∃ n3 : Nat, ((n0 * n3) = n1)) → (∃ n3 : Nat, ((n0 * n3) = n2))) ∧ ((∃ n3 : Nat, ((n0 * n3) = n2)) → (∃ n3 : Nat, ((n0 * n3) = n1))))))))))) :=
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
