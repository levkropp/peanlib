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
* 6 33
s 101
+ 102 2
s 24
* 104 0
s 105
= 103 106
imp 107 10
all 108
imp 109 10
* 2 106
+ 111 101
= 4 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 110 117
imp 118 10
imp 64 119
imp 30 120
all 121
all 122
imp 23 10
imp 123 124
imp 125 10
imp 126 10
imp 100 127
imp 128 10
imp 129 10
all 130
imp 131 10
imp 132 10
all 133
imp 134 10
imp 135 10
all 136
imp 137 10
all 138
all 139
= 25 33
imp 141 10
all 142
imp 143 10
v n9
= 25 145
imp 146 10
all 147
imp 148 10
* 6 84
s 150
+ 151 2
= 152 106
imp 153 10
all 154
imp 155 10
+ 111 150
= 4 157
imp 158 10
all 159
imp 160 10
imp 161 10
imp 156 162
imp 163 10
imp 64 164
imp 149 165
all 166
all 167
+ 5 2
s 33
* 170 6
s 171
= 169 172
imp 173 10
all 174
imp 175 10
* 2 172
+ 177 4
= 14 178
imp 179 10
all 180
imp 181 10
imp 182 10
imp 176 183
imp 184 10
imp 185 10
imp 168 186
imp 187 10
imp 188 10
imp 100 189
imp 190 10
imp 191 10
all 192
imp 193 10
imp 194 10
all 195
imp 196 10
imp 30 165
all 198
all 199
imp 200 124
imp 201 10
imp 202 10
imp 100 203
imp 204 10
imp 205 10
all 206
imp 207 10
imp 208 10
all 209
imp 210 10
s 2
= 14 212
imp 213 10
imp 211 214
imp 215 10
imp 216 10
imp 197 217
imp 218 10
imp 219 10
all 220
imp 221 10
imp 222 10
all 223
imp 224 10
* 6 14
s 226
+ 227 2
s 1
* 229 4
s 230
= 228 231
imp 232 10
all 233
imp 234 10
v n5
* 2 231
+ 237 226
= 236 238
imp 239 10
all 240
imp 241 10
imp 242 10
imp 235 243
imp 244 10
imp 245 10
imp 225 246
imp 247 10
imp 248 10
all 249
imp 250 10
imp 64 251
imp 144 252
all 253
all 254
s 236
* 256 6
s 257
= 169 258
imp 259 10
all 260
imp 261 10
* 2 258
+ 263 4
= 14 264
imp 265 10
all 266
imp 267 10
imp 268 10
imp 262 269
imp 270 10
imp 271 10
imp 255 272
imp 273 10
imp 274 10
imp 100 275
imp 276 10
imp 277 10
all 278
imp 279 10
imp 280 10
all 281
imp 282 10
+ 6 84
= 2 284
imp 225 285
imp 283 286
all 287
all 288
all 289
= 25 40
imp 291 10
all 292
imp 293 10
imp 294 252
all 295
all 296
+ 256 2
s 26
* 299 6
s 300
= 298 301
imp 302 10
all 303
imp 304 10
* 2 301
+ 306 236
= 14 307
imp 308 10
all 309
imp 310 10
imp 311 10
imp 305 312
imp 313 10
imp 314 10
imp 297 315
imp 316 10
imp 317 10
imp 100 318
imp 319 10
imp 320 10
all 321
imp 322 10
imp 323 10
all 324
imp 325 10
v n10
= 25 327
imp 328 10
all 329
imp 330 10
imp 331 165
all 332
all 333
s 40
* 335 6
s 336
= 169 337
imp 338 10
all 339
imp 340 10
* 2 337
+ 342 4
= 14 343
imp 344 10
all 345
imp 346 10
imp 347 10
imp 341 348
imp 349 10
imp 350 10
imp 334 351
imp 352 10
imp 353 10
imp 100 354
imp 355 10
imp 356 10
all 357
imp 358 10
imp 359 10
all 360
imp 361 10
= 0 212
imp 363 10
imp 211 364
imp 365 10
imp 366 10
imp 362 367
imp 368 10
imp 369 10
all 370
imp 371 10
imp 372 10
all 373
imp 374 10
= 85 14
imp 376 10
all 377
imp 378 10
= 85 6
imp 379 380
+ 14 2
= 382 84
imp 383 10
all 384
imp 385 10
= 2 82
imp 386 387
imp 388 10
imp 381 389
imp 390 10
= 14 2
imp 391 392
imp 375 393
imp 326 394
all 395
all 396
all 397
all 398
= 236 4
imp 400 10
v n12
= 25 402
imp 403 10
all 404
imp 405 10
imp 406 165
all 407
all 408
s 327
* 410 6
s 411
= 169 412
imp 413 10
all 414
imp 415 10
* 2 412
+ 417 4
= 14 418
imp 419 10
all 420
imp 421 10
imp 422 10
imp 416 423
imp 424 10
imp 425 10
imp 409 426
imp 427 10
imp 428 10
imp 100 429
imp 430 10
imp 431 10
all 432
imp 433 10
imp 434 10
all 435
imp 436 10
= 236 212
imp 438 10
imp 211 439
imp 440 10
imp 441 10
imp 437 442
imp 443 10
imp 444 10
all 445
imp 446 10
imp 447 10
all 448
imp 449 10
v n11
= 25 451
imp 452 10
all 453
imp 454 10
imp 455 165
all 456
all 457
s 145
* 459 6
s 460
= 169 461
imp 462 10
all 463
imp 464 10
* 2 461
+ 466 4
= 14 467
imp 468 10
all 469
imp 470 10
imp 471 10
imp 465 472
imp 473 10
imp 474 10
imp 458 475
imp 476 10
imp 477 10
imp 100 478
imp 479 10
imp 480 10
all 481
imp 482 10
imp 483 10
all 484
imp 485 10
= 4 212
imp 487 10
imp 211 488
imp 489 10
imp 490 10
imp 486 491
imp 492 10
imp 493 10
all 494
imp 495 10
imp 496 10
all 497
imp 498 10
imp 331 252
all 500
all 501
imp 502 351
imp 503 10
imp 504 10
imp 100 505
imp 506 10
imp 507 10
all 508
imp 509 10
imp 510 10
all 511
imp 512 10
imp 149 252
all 514
all 515
= 3 172
imp 517 10
all 518
imp 519 10
+ 177 0
= 14 521
imp 522 10
all 523
imp 524 10
imp 525 10
imp 520 526
imp 527 10
imp 528 10
imp 516 529
imp 530 10
imp 531 10
imp 100 532
imp 533 10
imp 534 10
all 535
imp 536 10
imp 537 10
all 538
imp 539 10
* 6 2
= 541 236
imp 542 10
all 543
imp 544 10
= 541 4
imp 546 10
all 547
imp 548 10
= 2 83
imp 549 550
imp 545 551
all 552
imp 540 553
imp 513 554
imp 499 555
imp 450 556
imp 401 557
all 558
all 559
all 560
all 561
all 562
all 563
imp 564 10
imp 399 565
imp 566 10
imp 567 10
imp 290 568
imp 569 10
imp 570 10
imp 140 571
imp 572 10
imp 573 10
imp 81 574
imp 575 10"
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
+ 51 1
= 231 6
imp 232 89
all 233
imp 234 89
all 235
= 231 17
imp 237 89
all 238
imp 239 89
= 231 5
imp 241 89
all 242
imp 243 89
= 231 69
imp 245 89
all 246
imp 247 89
imp 244 248
imp 240 249
all 250
all 251
* 127 1
= 253 17
imp 254 89
all 255
imp 256 89
= 253 69
imp 258 89
all 259
imp 260 89
imp 257 261
all 262
all 263
all 264
imp 188 123
all 266
all 267
= 25 69
imp 269 89
all 270
imp 271 89
imp 244 272
all 273
all 274
= 8 127
imp 276 89
all 277
imp 278 89
= 59 17
imp 280 89
all 281
imp 282 89
imp 279 283
imp 244 284
all 285
imp 136 89
imp 286 287
imp 288 89
imp 289 89
imp 244 290
imp 291 89
imp 292 89
all 293
imp 294 89
all 295
all 296
s 127
= 7 298
imp 299 89
all 300
imp 301 89
* 298 1
+ 303 5
= 304 17
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 311 89
all 312
imp 313 89
all 314
all 315
* 183 127
s 317
= 7 318
imp 319 89
all 320
imp 321 89
* 318 1
+ 323 5
= 324 142
imp 325 89
all 326
imp 327 89
imp 328 89
imp 322 329
imp 330 89
* 1 318
+ 332 5
= 142 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 322 338
imp 339 89
imp 331 340
all 341
all 342
all 343
all 344
imp 340 89
all 346
imp 347 89
all 348
all 349
all 350
imp 244 212
all 352
* 5 5
* 5 354
s 355
= 58 356
imp 357 89
all 358
imp 359 89
imp 244 360
all 361
* 127 17
* 363 59
* 163 70
= 364 365
all 366
all 367
all 368
all 369
= 231 142
imp 371 89
all 372
imp 373 89
= 8 142
imp 375 89
all 376
imp 377 89
v n5
= 59 379
imp 380 89
all 381
imp 382 89
imp 378 383
imp 244 384
all 385
= 25 127
imp 387 89
all 388
imp 389 89
= 7 17
imp 391 89
all 392
imp 393 89
* 183 379
s 395
* 396 5
* 298 379
s 398
* 399 1
s 400
= 397 401
imp 402 89
all 403
imp 404 89
imp 405 89
all 406
imp 407 89
imp 394 408
imp 390 409
imp 386 410
imp 374 411
all 412
all 413
all 414
all 415
s 70
* 5 417
+ 418 1
* 17 419
s 420
s 69
* 422 417
= 421 423
all 424
all 425
all 426
= 59 127
imp 428 89
all 429
imp 430 89
imp 219 431
imp 244 432
all 433
= 7 127
imp 435 89
all 436
imp 437 89
* 6 142
s 439
* 440 1
* 298 142
s 442
* 443 17
s 444
= 441 445
imp 446 89
all 447
imp 448 89
imp 438 449
all 450
imp 451 89
all 452
imp 453 89
imp 434 454
imp 240 455
all 456
all 457
s 303
+ 363 5
* 459 460
+ 17 461
* 1 460
+ 463 17
* 464 298
+ 465 5
= 462 466
all 467
all 468
all 469
all 470
= 184 443
imp 472 89
all 473
imp 474 89
* 1 443
+ 476 17
= 379 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
* 443 1
= 485 5
imp 486 89
all 487
imp 488 89
+ 379 5
= 490 477
imp 491 89
all 492
imp 493 89
imp 494 89
imp 475 495
imp 496 89
imp 489 497
imp 484 498
all 499
all 500
all 501
all 502
all 503
= 231 127
imp 505 89
all 506
imp 507 89
= 59 142
imp 509 89
all 510
imp 511 89
imp 279 512
imp 244 513
all 514
= 5 477
imp 516 89
all 517
imp 518 89
imp 519 89
imp 475 520
imp 521 89
= 184 379
imp 523 89
all 524
imp 525 89
v n6
* 183 527
s 528
= 7 529
imp 530 89
all 531
imp 532 89
v n7
* 1 529
+ 535 5
= 534 536
imp 537 89
all 538
imp 539 89
imp 540 89
imp 533 541
imp 542 89
= 127 536
imp 544 89
all 545
imp 546 89
imp 547 89
imp 533 548
imp 549 89
imp 543 550
imp 526 551
all 552
all 553
imp 554 89
imp 522 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 279 560
imp 515 561
imp 508 562
all 563
all 564
all 565
all 566
imp 340 378
all 568
all 569
all 570
all 571
imp 215 394
all 573
all 574
s 142
+ 576 1
s 379
= 577 578
imp 579 89
all 580
imp 581 89
* 576 5
+ 583 127
= 584 379
* 576 1
+ 586 17
= 587 379
imp 588 219
imp 585 589
imp 582 590
all 591
all 592
all 593
all 594
all 595
all 596
= 184 298
imp 598 89
all 599
imp 600 89
+ 303 17
= 602 142
imp 603 89
all 604
imp 605 89
imp 606 89
imp 601 607
imp 608 89
= 304 142
imp 610 89
all 611
imp 612 89
imp 613 89
imp 302 614
imp 615 89
imp 616 119
imp 609 617
all 618
all 619
all 620
all 621
imp 340 331
all 623
all 624
all 625
all 626
= 7 443
imp 628 89
all 629
imp 630 89
+ 476 5
= 379 632
imp 633 89
all 634
imp 635 89
imp 636 89
imp 631 637
imp 638 89
imp 639 119
imp 484 640
all 641
all 642
all 643
all 644
all 645
= 143 5
imp 647 89
all 648
imp 649 89
* 183 142
s 651
= 7 652
imp 653 89
all 654
imp 655 89
* 1 652
+ 657 5
= 127 658
imp 659 89
all 660
imp 661 89
imp 662 89
imp 656 663
imp 664 89
imp 543 665
imp 526 666
all 667
all 668
imp 669 89
all 670
imp 671 89
imp 650 672
imp 286 673
imp 244 674
all 675
all 676
all 677
all 678
+ 298 1
s 583
= 680 681
imp 682 89
all 683
imp 684 89
* 1 681
+ 686 127
= 17 687
imp 688 89
all 689
imp 690 89
imp 691 89
imp 685 692
imp 693 89
= 184 527
imp 695 89
all 696
imp 697 89
* 183 534
s 699
= 7 700
imp 701 89
all 702
imp 703 89
v n8
* 1 700
+ 706 5
= 705 707
imp 708 89
all 709
imp 710 89
imp 711 89
imp 704 712
imp 713 89
imp 714 340
imp 698 715
all 716
all 717
imp 718 89
imp 694 719
imp 720 89
imp 721 89
all 722
imp 723 89
imp 724 89
all 725
imp 726 89
all 727
all 728
all 729
all 730
s 51
+ 732 1
* 51 5
s 734
= 733 735
imp 736 89
all 737
imp 738 89
* 1 735
+ 740 51
= 17 741
imp 742 89
all 743
imp 744 89
imp 745 89
imp 739 746
imp 747 89
= 184 0
imp 749 89
all 750
imp 751 89
* 5 379
s 753
+ 754 1
s 183
* 756 127
s 757
= 755 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 753
= 142 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
imp 340 771
imp 752 772
all 773
all 774
imp 748 89
imp 775 776
imp 777 89
imp 778 89
imp 748 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
all 787
* 183 705
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n9
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 543
imp 526 805
all 806
all 807
= 184 127
imp 809 89
all 810
imp 811 89
= 379 658
imp 813 89
all 814
imp 815 89
imp 816 89
imp 656 817
imp 818 89
imp 819 543
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
* 5 534
s 830
+ 831 1
= 832 758
imp 833 89
all 834
imp 835 89
+ 763 830
= 142 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 340 844
imp 698 845
all 846
all 847
imp 694 89
imp 848 849
imp 850 89
imp 851 89
imp 748 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
s 527
= 184 861
imp 862 89
all 863
imp 864 89
imp 865 845
all 866
all 867
* 127 379
s 869
+ 870 1
s 576
* 872 5
s 873
= 871 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 869
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 868 888
imp 889 89
imp 890 89
imp 748 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 860 899
all 900
all 901
all 902
imp 860 89
all 904
imp 905 89
all 906
all 907
* 5 527
s 909
+ 910 1
= 911 758
imp 912 89
all 913
imp 914 89
+ 763 909
= 142 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 340 923
imp 752 924
all 925
all 926
= 680 735
imp 928 89
all 929
imp 930 89
+ 740 127
= 17 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 931 937
imp 938 89
imp 939 89
imp 927 940
imp 941 89
imp 942 89
imp 748 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 948 89
all 949
imp 950 89
= 1 51
imp 951 952
all 953
all 954
= 680 874
imp 956 89
all 957
imp 958 89
+ 879 127
= 17 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 959 965
imp 966 89
imp 967 89
imp 868 968
imp 969 89
imp 970 89
imp 748 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
= 184 534
imp 980 89
all 981
imp 982 89
* 5 705
s 984
+ 985 1
= 986 758
imp 987 89
all 988
imp 989 89
+ 763 984
= 142 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 990 996
imp 997 89
imp 340 998
imp 983 999
all 1000
all 1001
* 578 5
s 1003
= 680 1004
imp 1005 89
all 1006
imp 1007 89
* 1 1004
+ 1009 127
= 17 1010
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 1008 1015
imp 1016 89
imp 1017 89
imp 1002 1018
imp 1019 89
imp 1020 89
imp 748 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
* 1 127
= 5 1030
imp 1031 89
imp 1029 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 979 1037
all 1038
all 1039
all 1040
= 577 1004
imp 1042 89
all 1043
imp 1044 89
+ 1009 142
= 17 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1045 1051
imp 1052 89
imp 1053 89
imp 1002 1054
imp 1055 89
imp 1056 89
imp 748 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 1029 119
imp 1065 1066
all 1067
all 1068
all 1069
all 1070
* 5 732
s 1072
+ 1073 1
= 1074 758
imp 1075 89
all 1076
imp 1077 89
+ 763 1072
= 142 1079
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 1078 1084
imp 1085 89
imp 340 1086
imp 752 1087
all 1088
all 1089
= 577 735
imp 1091 89
all 1092
imp 1093 89
+ 740 142
= 17 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1094 1100
imp 1101 89
imp 1102 89
imp 1090 1103
imp 1104 89
imp 1105 89
imp 748 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
imp 698 1087
all 1115
all 1116
imp 1117 849
imp 1118 89
imp 1119 89
imp 748 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
= 17 208
imp 1129 89
imp 1128 1130
imp 1131 89
imp 1132 89
imp 1114 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
s 732
= 1 1142
imp 1141 1143
all 1144
imp 390 216
imp 132 206
imp 1147 89
imp 1146 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
all 1153
all 1154
s 534
= 184 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 999
all 1161
all 1162
s 578
* 1164 5
s 1165
= 680 1166
imp 1167 89
all 1168
imp 1169 89
* 1 1166
+ 1171 127
= 17 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1170 1177
imp 1178 89
imp 1179 89
imp 1163 1180
imp 1181 89
imp 1182 89
imp 748 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
* 5 127
= 1 1192
imp 1191 1193
imp 1065 1194
all 1195
all 1196
all 1197
all 1198
* 5 795
s 1200
+ 1201 1
= 1202 758
imp 1203 89
all 1204
imp 1205 89
+ 763 1200
= 142 1207
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
imp 1206 1212
imp 1213 89
imp 340 1214
imp 698 1215
all 1216
all 1217
imp 1218 849
imp 1219 89
imp 1220 89
imp 748 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
+ 705 527
= 184 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 1215
all 1235
all 1236
* 379 127
s 1238
+ 1239 1
+ 527 142
s 1241
* 1242 5
s 1243
= 1240 1244
imp 1245 89
all 1246
imp 1247 89
* 1 1244
+ 1249 1238
= 17 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
imp 1248 1255
imp 1256 89
imp 1257 89
imp 1237 1258
imp 1259 89
imp 1260 89
imp 748 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1229 1269
all 1270
all 1271
imp 860 1272
all 1273
all 1274
all 1275
v n10
= 184 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 1087
all 1282
all 1283
s 705
* 1285 5
s 1286
= 577 1287
imp 1288 89
all 1289
imp 1290 89
* 1 1287
+ 1292 142
= 17 1293
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
imp 1291 1298
imp 1299 89
imp 1300 89
imp 1284 1301
imp 1302 89
imp 1303 89
imp 748 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
= 142 208
imp 1313 89
imp 1128 1314
imp 1315 89
imp 1316 89
imp 1312 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
s 1277
= 184 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 1087
all 1331
all 1332
s 1285
* 1334 5
s 1335
= 577 1336
imp 1337 89
all 1338
imp 1339 89
* 1 1336
+ 1341 142
= 17 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 1340 1347
imp 1348 89
imp 1349 89
imp 1333 1350
imp 1351 89
imp 1352 89
imp 748 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
= 127 208
imp 1362 89
imp 1128 1363
imp 1364 89
imp 1365 89
imp 1361 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 508 237
= 128 51
imp 1376 89
all 1377
imp 1378 89
imp 1379 206
imp 1380 89
imp 1375 1381
imp 1382 89
* 1 1
s 1384
= 5 1385
imp 1383 1386
imp 1374 1387
imp 1325 1388
all 1389
all 1390
all 1391
all 1392
+ 1 732
= 17 1394
* 1 17
+ 1396 732
= 5 1397
imp 1395 1398
imp 1374 1399
imp 1325 1400
all 1401
all 1402
all 1403
all 1404
= 184 795
imp 1406 89
all 1407
imp 1408 89
imp 1409 1087
all 1410
all 1411
* 1156 5
s 1413
= 577 1414
imp 1415 89
all 1416
imp 1417 89
* 1 1414
+ 1419 142
= 17 1420
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
imp 1418 1425
imp 1426 89
imp 1427 89
imp 1412 1428
imp 1429 89
imp 1430 89
imp 748 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 1439 1133
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
* 5 17
s 1448
+ 1449 1
s 298
* 1451 142
s 1452
= 1450 1453
imp 1454 89
all 1455
imp 1456 89
* 1 1453
+ 1458 1448
= 379 1459
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1457 1464
imp 1465 89
imp 1466 89
imp 1447 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 340 1472
imp 983 1473
all 1474
all 1475
v n11
= 184 1477
imp 1478 89
all 1479
imp 1480 89
imp 1481 1087
all 1482
all 1483
s 795
* 1485 5
s 1486
= 577 1487
imp 1488 89
all 1489
imp 1490 89
* 1 1487
+ 1492 142
= 17 1493
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1491 1498
imp 1499 89
imp 1500 89
imp 1484 1501
imp 1502 89
imp 1503 89
imp 748 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 1512 1317
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
+ 127 732
= 17 1521
imp 1520 1522
imp 1053 1523
imp 1476 1524
imp 748 1525
all 1526
all 1527
all 1528
all 1529
all 1530
imp 1476 1054
imp 1532 89
imp 1533 89
imp 748 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
+ 5 732
= 1 1543
imp 1447 1544
imp 1542 1545
all 1546
all 1547
all 1548
= 70 5
imp 1550 89
all 1551
imp 1552 89
imp 207 123
imp 1553 1554
all 1555
all 1556
= 184 705
imp 1558 89
all 1559
imp 1560 89
imp 1561 1215
all 1562
all 1563
* 861 5
s 1565
= 577 1566
imp 1567 89
all 1568
imp 1569 89
* 1 1566
+ 1571 142
= 17 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1570 1577
imp 1578 89
imp 1579 89
imp 1564 1580
imp 1581 89
imp 1582 89
imp 748 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 983 1215
all 1592
all 1593
imp 1594 1018
imp 1595 89
imp 1596 89
imp 748 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 1553
imp 1591 1606
imp 147 1607
all 1608
all 1609
all 1610
all 1611
all 1612
imp 860 244
all 1614
all 1615
imp 244 1616
all 1617
= 231 379
imp 1619 89
all 1620
imp 1621 89
imp 1605 123
imp 1591 1623
imp 147 1624
imp 1622 1625
all 1626
all 1627
all 1628
all 1629
all 1630
= 184 51
imp 1632 89
all 1633
imp 1634 89
imp 1635 772
all 1636
all 1637
* 732 5
s 1639
= 680 1640
imp 1641 89
all 1642
imp 1643 89
* 1 1640
+ 1645 127
= 17 1646
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 1644 1651
imp 1652 89
imp 1653 89
imp 1638 1654
imp 1655 89
imp 1656 89
imp 748 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
all 1665
imp 1561 1087
all 1667
all 1668
imp 1669 1580
imp 1670 89
imp 1671 89
imp 748 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 1133
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
+ 1142 1
= 1689 5
imp 1690 89
all 1691
imp 1692 89
imp 1688 1693
all 1694
all 1695
imp 1561 1473
all 1697
all 1698
+ 578 1
= 1700 1566
imp 1701 89
all 1702
imp 1703 89
+ 1571 379
= 17 1705
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 1704 1710
imp 1711 89
imp 1712 89
imp 1699 1713
imp 1714 89
imp 1715 89
imp 748 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1312 1366
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
= 733 17
imp 1733 89
all 1734
imp 1735 89
= 733 5
imp 1736 1737
= 25 732
imp 1739 89
all 1740
imp 1741 89
imp 1742 206
imp 1743 89
imp 1738 1744
imp 1745 89
= 17 1
imp 1746 1747
imp 1732 1748
imp 1724 1749
all 1750
all 1751
all 1752
all 1753
imp 283 952
imp 431 1755
all 1756
imp 431 952
imp 283 1758
all 1759
imp 1757 1760
all 1761
all 1762
= 8 0
imp 1764 89
all 1765
imp 1766 89
imp 1767 206
all 1768
= 253 18
imp 1770 89
all 1771
imp 1772 89
= 253 5
imp 1774 89
all 1775
imp 1776 89
imp 1773 1777
imp 257 1778
all 1779
all 1780
all 1781
imp 1773 257
imp 1777 1783
all 1784
all 1785
all 1786
+ 17 163
+ 0 253
= 1788 1789
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 1553
all 1797
all 1798
* 379 5
+ 142 1800
* 379 1
+ 127 1802
= 1801 1803
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
+ 127 1800
+ 17 1802
= 1811 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
= 1801 1812
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1819 1826
imp 1810 1827
all 1828
all 1829
all 1830
all 1831
* 142 5
+ 127 1833
* 142 1
+ 17 1835
= 1834 1836
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
+ 17 1833
+ 127 1835
= 1844 1845
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1843 1852
all 1853
all 1854
all 1855
= 1835 127
imp 1857 89
all 1858
imp 1859 89
imp 1843 1819
imp 1860 1861
all 1862
all 1863
all 1864
all 1865
imp 1553 1796
all 1867
all 1868
imp 512 952
imp 431 1870
all 1871
imp 283 1870
all 1873
imp 1872 1874
imp 1843 1875
all 1876
all 1877
all 1878
imp 512 1758
all 1880
imp 512 1755
all 1882
imp 1881 1883
imp 1883 1881
imp 1885 89
imp 1884 1886
imp 1887 89
imp 1843 1888
all 1889
all 1890
all 1891
+ 127 17
= 59 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 952
imp 512 1898
all 1899
imp 1900 1883
imp 1883 1900
imp 1902 89
imp 1901 1903
imp 1904 89
imp 257 1905
all 1906
all 1907
all 1908
imp 1439 1366
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1447 119
imp 1917 1918
all 1919
all 1920
all 1921
+ 861 1
= 1923 379
imp 1924 89
all 1925
imp 1926 89
v n12
= 184 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 1087
all 1933
all 1934
* 1326 5
s 1936
= 577 1937
imp 1938 89
all 1939
imp 1940 89
* 1 1937
+ 1942 142
= 17 1943
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
imp 1941 1948
imp 1949 89
imp 1950 89
imp 1935 1951
imp 1952 89
imp 1953 89
imp 748 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 1317
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
= 253 142
imp 1971 89
all 1972
imp 1973 89
imp 1053 1974
imp 1476 1975
imp 748 1976
imp 1970 1977
imp 1927 1978
all 1979
all 1980
all 1981
all 1982
all 1983
all 1984
= 577 127
imp 1986 89
all 1987
imp 1988 89
imp 1312 1133
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 1542 283
imp 1997 1998
imp 1989 1999
all 2000
all 2001
all 2002
all 2003
+ 69 1
= 2005 127
imp 2006 89
imp 438 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 244 2015
all 2016
all 2017
= 17 0
= 5 0
imp 2019 2020
= 7 142
imp 2022 89
all 2023
imp 2024 89
+ 363 1
= 2026 142
imp 2027 89
imp 2025 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 508 2033
imp 2034 89
imp 2021 2035
imp 2036 89
imp 2009 2037
all 2038
all 2039
all 2040
all 2041
imp 2020 206
imp 240 2012
imp 2044 89
imp 2043 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
all 2050
all 2051
= 1 127
imp 2019 2053
+ 253 5
= 2055 142
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
imp 438 2060
imp 2061 89
imp 508 2062
imp 2063 89
imp 2054 2064
imp 2065 89
imp 2009 2066
all 2067
all 2068
all 2069
all 2070
= 1 17
imp 2020 2072
+ 70 5
= 2074 127
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 394 2079
imp 2080 89
imp 240 2081
imp 2082 89
imp 2073 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
all 2088
all 2089
= 732 0
= 1 5
imp 2091 2092
= 231 732
imp 2094 89
all 2095
imp 2096 89
= 7 732
imp 2098 89
all 2099
imp 2100 89
* 732 1
+ 2102 5
= 2103 17
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
imp 2101 2108
imp 2109 89
imp 2097 2110
imp 2111 89
imp 2093 2112
imp 2113 89
imp 207 952
imp 2114 2115
all 2116
all 2117
+ 1 1
= 5 2119
imp 2120 89
all 2121
imp 2122 89
= 2102 5
imp 2124 89
all 2125
imp 2126 89
imp 2123 2127
imp 2127 2123
imp 2129 89
imp 2128 2130
imp 2131 89
all 2132
= 680 379
imp 2134 89
all 2135
imp 2136 89
* 142 127
+ 2138 17
= 2139 379
imp 2140 89
imp 2137 2141
imp 2142 89
= 7 379
imp 2144 89
all 2145
imp 2146 89
+ 1833 1
= 2148 379
imp 2149 89
imp 2147 2150
imp 2151 89
= 127 5
imp 1747 89
imp 2153 2154
imp 2155 89
imp 2152 2156
imp 2143 2157
all 2158
all 2159
all 2160
all 2161
all 2162
all 2163
imp 2066 2009
imp 2037 2165
imp 508 2166
all 2167
all 2168
all 2169
all 2170
imp 2066 2006
imp 2037 2172
all 2173
all 2174
all 2175
all 2176
+ 142 253
= 1788 2178
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2085 2185
all 2186
all 2187
all 2188
+ 17 142
+ 2190 1800
+ 17 127
+ 2192 1802
= 2191 2193
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 1810
all 2201
all 2202
all 2203
all 2204
imp 1810 2200
all 2206
all 2207
all 2208
all 2209
+ 1893 1835
= 1834 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 1777
imp 1777 2218
imp 2220 89
imp 2219 2221
imp 2222 89
all 2223
all 2224
all 2225
+ 2192 1
= 2227 5
imp 2228 89
all 2229
imp 2230 89
imp 201 2231
imp 1843 2232
all 2233
all 2234
all 2235
+ 5 127
= 184 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 123
imp 1843 2242
all 2243
all 2244
all 2245
imp 438 119
imp 812 2247
imp 1843 2248
all 2249
all 2250
all 2251
+ 17 253
= 1788 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
all 2260
all 2261
* 0 5
+ 127 2263
+ 17 48
= 2264 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 119
imp 119 2272
imp 2274 89
imp 2273 2275
imp 2276 89
all 2277
all 2278
= 142 0
= 5 127
imp 2280 2281
+ 1802 17
= 2283 142
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
imp 526 2288
imp 2289 89
imp 1622 2290
imp 2291 89
imp 2282 2292
imp 2293 89
imp 2280 2072
+ 1802 5
= 2296 127
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2147 2301
imp 2302 89
imp 1622 2303
imp 2304 89
imp 2295 2305
imp 2306 89
* 527 5
+ 379 2308
* 527 1
+ 142 2310
= 2309 2311
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 119
imp 119 2318
imp 2320 89
imp 2319 2321
imp 2322 89
imp 2307 2323
imp 2294 2324
all 2325
all 2326
all 2327
all 2328
all 2329
imp 2019 2281
+ 253 17
= 2332 142
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 812 2337
imp 2338 89
imp 508 2339
imp 2340 89
imp 2331 2341
imp 2342 89
imp 2066 119
imp 2343 2344
all 2345
all 2346
all 2347
all 2348
= 2074 0
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
imp 394 2354
imp 2355 89
imp 240 2356
imp 2357 89
imp 2043 2358
imp 2359 89
imp 2360 206
all 2361
all 2362
= 70 127
imp 2364 89
all 2365
imp 2366 89
imp 206 2367
imp 2367 206
imp 2369 89
imp 2368 2370
imp 2371 89
imp 2085 2372
all 2373
all 2374
all 2375
+ 142 69
+ 127 70
= 2377 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2020 2053
= 2074 142
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
imp 394 2391
imp 2392 89
imp 240 2393
imp 2394 89
imp 2386 2395
imp 2396 89
imp 2397 2072
all 2398
imp 201 2399
imp 2385 2400
all 2401
all 2402
all 2403
imp 2114 206
all 2405
imp 2123 2406
imp 2406 2123
imp 2408 89
imp 2407 2409
imp 2410 89
all 2411
imp 2123 89
imp 2114 952
all 2414
imp 2413 2415
imp 2415 2413
imp 2417 89
imp 2416 2418
imp 2419 89
all 2420
+ 1639 51
= 2102 2422
imp 2423 89
all 2424
all 2425
imp 2425 89
imp 2427 89
all 2428
= 2422 2119
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
all 2434
+ 2102 51
= 5 2436
imp 2437 89
all 2438
imp 2439 89
imp 2413 2440
imp 2440 2413
imp 2442 89
imp 2441 2443
imp 2444 89
all 2445
= 48 5
imp 2447 89
all 2448
imp 2449 89
imp 2450 206
all 2451
imp 283 119
imp 1553 2453
all 2454
all 2455
= 59 51
imp 2457 89
all 2458
imp 2459 89
imp 2460 952
all 2461
+ 363 51
= 59 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 1755
all 2468
all 2469
all 2470
= 59 732
imp 2472 89
all 2473
imp 2474 89
imp 2475 1755
all 2476
imp 2477 2440
imp 2440 2477
imp 2479 89
imp 2478 2480
imp 2481 89
all 2482
imp 2475 952
imp 283 2484
all 2485
imp 2486 2440
imp 2440 2486
imp 2488 89
imp 2487 2489
imp 2490 89
all 2491
imp 1688 2440
all 2493
all 2494
= 1700 142
imp 2496 89
all 2497
imp 2498 89
= 680 1566
imp 2500 89
all 2501
imp 2502 89
+ 1571 127
= 17 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2503 2509
imp 2510 89
imp 2511 89
imp 1699 2512
imp 2513 89
imp 2514 89
imp 748 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 1881
imp 1732 2524
imp 1520 2525
imp 2499 2526
all 2527
all 2528
all 2529
all 2530
all 2531
imp 201 89
imp 2533 219
all 2534
all 2535
= 379 142
imp 2537 89
= 379 208
imp 2539 89
imp 1128 2540
imp 2541 89
imp 2542 89
imp 1962 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 1281 1473
all 2552
all 2553
imp 2554 1301
imp 2555 89
imp 2556 89
imp 748 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 1409 1473
all 2566
all 2567
= 680 1414
imp 2569 89
all 2570
imp 2571 89
+ 1419 127
= 17 2573
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 2572 2578
imp 2579 89
imp 2580 89
imp 2568 2581
imp 2582 89
imp 2583 89
imp 748 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 383 1870
all 2593
imp 2592 2594
imp 2565 2595
imp 1520 2596
imp 2551 2597
imp 2538 2598
all 2599
all 2600
all 2601
all 2602
all 2603
all 2604
imp 2605 89
imp 1754 2606
imp 2607 89
imp 2608 89
imp 1549 2609
imp 2610 89
imp 2611 89
imp 908 2612
imp 2613 89
hyp
mp 731 2615 2615
mp 908 2615 2615
mp 1549 2615 2615
mp 1754 2615 2615
mp 2605 2619 2615
intro 2620
mp 2608 2618 2621
intro 2622
mp 2611 2617 2623
intro 2624
mp 2614 2616 2625
intro 2626
intro 2627
imp 1927 89
imp 383 952
imp 512 2630
all 2631
imp 383 1755
all 2633
imp 283 2630
all 2635
imp 2634 2636
spec 1762 17 2615
spec 2637 127 2638
= 1700 527
imp 2640 89
all 2641
imp 2642 89
= 1923 534
imp 2644 89
all 2645
imp 2646 89
v n13
= 184 2648
imp 2649 89
all 2650
imp 2651 89
imp 2652 1087
all 2653
all 2654
s 1477
* 2656 5
s 2657
= 577 2658
imp 2659 89
all 2660
imp 2661 89
* 1 2658
+ 2663 142
= 17 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 2662 2669
imp 2670 89
imp 2671 89
imp 2655 2672
imp 2673 89
imp 2674 89
imp 748 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
= 527 208
imp 2684 89
imp 1128 2685
imp 2686 89
imp 2687 89
imp 2683 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 1481 1473
all 2697
all 2698
= 680 1487
imp 2700 89
all 2701
imp 2702 89
+ 1492 127
= 17 2704
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
imp 2703 2709
imp 2710 89
imp 2711 89
imp 2699 2712
imp 2713 89
imp 2714 89
imp 748 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
= 59 527
imp 2724 89
all 2725
imp 2726 89
imp 2727 952
imp 383 2728
all 2729
imp 2723 2730
imp 2696 2731
imp 2551 2732
imp 2647 2733
+ 1156 1
= 2735 705
imp 2736 89
all 2737
imp 2738 89
v n14
= 184 2740
imp 2741 89
all 2742
imp 2743 89
imp 2744 1087
all 2745
all 2746
s 1928
* 2748 5
s 2749
= 577 2750
imp 2751 89
all 2752
imp 2753 89
* 1 2750
+ 2755 142
= 17 2756
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
imp 2754 2761
imp 2762 89
imp 2763 89
imp 2747 2764
imp 2765 89
imp 2766 89
imp 748 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 1366
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 1932 1473
all 2784
all 2785
= 680 1937
imp 2787 89
all 2788
imp 2789 89
+ 1942 127
= 17 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
imp 2790 2796
imp 2797 89
imp 2798 89
imp 2786 2799
imp 2800 89
imp 2801 89
imp 748 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2727 1758
all 2811
imp 2810 2812
imp 2783 2813
imp 2696 2814
imp 2739 2815
all 2816
+ 1285 1
= 2818 795
imp 2819 89
all 2820
imp 2821 89
imp 2775 1317
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
v n15
= 184 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 1087
all 2836
all 2837
s 2648
* 2839 5
s 2840
= 577 2841
imp 2842 89
all 2843
imp 2844 89
* 1 2841
+ 2846 142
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
imp 748 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 1366
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2652 1473
all 2875
all 2876
= 680 2658
imp 2878 89
all 2879
imp 2880 89
+ 2663 127
= 17 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2881 2887
imp 2888 89
imp 2889 89
imp 2877 2890
imp 2891 89
imp 2892 89
imp 748 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 1881
imp 2874 2902
imp 2830 2903
imp 2822 2904
all 2905
all 2906
+ 1485 1
= 2908 142
imp 2909 89
all 2910
imp 2911 89
imp 2866 1317
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 2525
imp 2912 2921
all 2922
all 2923
all 2924
spec 2531 142 2615
spec 2925 379 2926
spec 2907 17 2927
spec 2817 127 2928
spec 2734 5 2929
= 142 379
imp 2931 89
+ 379 1
= 2933 527
imp 2934 89
all 2935
imp 2936 89
+ 527 1
= 2938 5
imp 2939 89
all 2940
imp 2941 89
= 379 1
imp 2943 89
= 1923 5
imp 2945 89
all 2946
imp 2947 89
imp 2944 2948
imp 2942 2949
spec 225 142 2615
spec 2950 379 2951
= 2735 5
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
= 8 534
imp 2958 89
all 2959
imp 2960 89
imp 2957 2961
spec 2535 379 2615
spec 2962 142 2963
mp 2629 2964 2615
mp 2937 2952 2965
= 1 379
refl 142
law 2968
subst 2967 142 379 2615 2969
mp 2537 2615 2970
intro 2971
mp 2932 2966 2972
mp 2643 2930 2973
mp 1520 2974 2615
mp 2551 2975 2615
mp 2565 2976 2615
mp 2632 2639 2977
mp 2594 2615 2978
intro 2979
= 2735 527
imp 2981 89
all 2982
imp 2983 89
= 680 1287
imp 2985 89
all 2986
imp 2987 89
+ 1292 127
= 17 2989
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
imp 2988 2994
imp 2995 89
imp 2996 89
imp 2554 2997
imp 2998 89
imp 2999 89
imp 748 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 2727 2630
all 3009
imp 3008 3010
imp 2551 3011
imp 2696 3012
imp 2984 3013
= 2818 534
imp 3015 89
all 3016
imp 3017 89
= 534 208
imp 3019 89
imp 1128 3020
imp 3021 89
imp 3022 89
imp 2775 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 2683 1366
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
= 59 534
imp 3040 89
all 3041
imp 3042 89
imp 3043 1758
all 3044
imp 2723 3045
imp 3039 3046
imp 3031 3047
imp 3018 3048
all 3049
= 2908 705
imp 3051 89
all 3052
imp 3053 89
imp 2810 1881
imp 2783 3055
imp 2920 3056
imp 3054 3057
all 3058
all 3059
+ 1326 1
= 3061 142
imp 3062 89
all 3063
imp 3064 89
v n16
= 184 3066
imp 3067 89
all 3068
imp 3069 89
imp 3070 1087
all 3071
all 3072
s 2740
* 3074 5
s 3075
= 577 3076
imp 3077 89
all 3078
imp 3079 89
* 1 3076
+ 3081 142
= 17 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3080 3087
imp 3088 89
imp 3089 89
imp 3073 3090
imp 3091 89
imp 3092 89
imp 748 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 1317
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 2525
imp 3065 3110
all 3111
all 3112
all 3113
spec 2531 379 2615
spec 3114 142 3115
spec 3060 127 3116
spec 3050 17 3117
spec 3014 1 3118
mp 1927 3119 2615
mp 2551 3120 2615
mp 1520 3121 2615
mp 2592 3122 2615
mp 2594 2615 3123
intro 3124
mp 2629 2980 3125
intro 3126
dne 3127
intro 3128
intro 3129
intro 3130
intro 3131
intro 3132
gen 3133
gen 3134
gen 3135
gen 3136
gen 3137
gen 3138
mp 2605 2628 3139
intro 3140
imp 219 89
spec 574 1 2615
spec 573 5 3143
mp 3142 3144 2615
mp 201 2615 3145
intro 3146
dne 3147
intro 3148
gen 3149
gen 3150
mp 2536 3141 3151
intro 3152
imp 2568 1428
imp 3154 89
imp 3155 89
imp 748 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 1512 1133
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 1544
imp 3164 3173
imp 1962 1133
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 1544
imp 2565 3183
all 3184
spec 1548 127 2615
spec 3185 1 3186
spec 3174 5 3187
mp 2523 3188 2615
mp 1732 3189 2615
refl 5
law 3191
subst 2072 5 1394 3190 3192
imp 512 2484
all 3194
+ 17 732
= 59 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 952
imp 512 3201
all 3202
imp 3203 3195
imp 3195 3203
imp 3205 89
imp 3204 3206
= 1835 17
imp 3208 89
all 3209
imp 3210 89
imp 383 1898
all 3212
imp 3213 2634
imp 2634 3213
imp 3215 89
imp 3214 3216
imp 3217 89
imp 3211 3218
= 1802 17
imp 3220 89
all 3221
imp 3222 89
imp 2727 1898
all 3224
imp 2727 1755
all 3226
imp 3225 3227
imp 3227 3225
imp 3229 89
imp 3228 3230
imp 3231 89
imp 3223 3232
all 3233
spec 1908 17 2615
spec 3234 1 3235
spec 3219 732 3236
imp 3164 283
imp 3182 3238
imp 1927 3239
imp 2683 1133
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 2565 283
imp 3248 3249
imp 2984 3250
all 3251
= 2818 127
imp 3253 89
all 3254
imp 3255 89
imp 2775 1133
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 1998
imp 3256 3265
all 3266
all 3267
spec 2003 142 2615
spec 3268 127 3269
spec 3252 1 3270
spec 3240 17 3271
mp 2499 3272 2615
mp 1520 3273 2615
mp 2523 3274 2615
mp 1777 3237 3275
mp 3205 2615 2615
intro 3277
intro 3278
mp 3207 3276 3279
intro 3280
dne 3281
= 127 2436
imp 3283 89
all 3284
imp 3285 89
imp 3195 3286
imp 3286 3195
imp 3288 89
imp 3287 3289
spec 2491 17 2615
mp 3288 2615 2615
intro 3292
intro 3293
mp 3290 3291 3294
intro 3295
dne 3296
imp 3182 2440
spec 2494 142 2615
spec 3298 17 3299
mp 1520 3300 2615
mp 3286 3297 3301
mp 3195 3282 3302
subst 2634 1394 5 3193 3303
intro 3304
intro 3305
intro 3306
intro 3307
gen 3308
gen 3309
gen 3310
gen 3311
gen 3312
mp 2532 3153 3313
intro 3314
= 17 2436
imp 3316 89
all 3317
imp 3318 89
all 1130
spec 352 5 2615
imp 1412 2581
imp 3322 89
imp 3323 89
imp 748 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 244
imp 1128 244
all 3334
spec 1617 732 2615
spec 235 51 2615
mp 2097 3336 3337
spec 3335 127 3338
spec 3333 5 3339
mp 1680 3340 2615
mp 240 3321 3341
= 142 2436
imp 3343 89
all 3344
imp 3345 89
* 1 732
= 17 3347
imp 3348 89
imp 1128 3349
imp 3350 89
imp 3351 89
all 3352
= 184 578
imp 3354 89
all 3355
imp 3356 89
imp 3357 1087
all 3358
all 3359
* 1451 5
s 3361
= 577 3362
imp 3363 89
all 3364
imp 3365 89
* 1 3362
+ 3367 142
= 17 3368
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 3366 3373
imp 3374 89
imp 3375 89
imp 3360 3376
imp 3377 89
imp 3378 89
imp 748 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 865 1087
all 3388
all 3389
imp 3390 968
imp 3391 89
imp 3392 89
imp 748 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 983 1087
all 3402
all 3403
imp 3404 1018
imp 3405 89
imp 3406 89
imp 748 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
= 5 3347
imp 3416 89
imp 3415 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3401 3422
all 3423
spec 1040 732 2615
spec 3424 1 3425
spec 3423 5 3426
imp 526 1087
all 3428
all 3429
* 298 5
s 3431
= 1700 3432
imp 3433 89
all 3434
imp 3435 89
* 1 3432
+ 3437 379
= 17 3438
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
imp 3436 3443
imp 3444 89
imp 3445 89
imp 3430 3446
imp 3447 89
imp 3448 89
imp 748 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
subst 3457 17 208 2615 2615
mp 3387 3427 3458
= 379 2436
imp 3460 89
all 3461
imp 3462 89
spec 3461 1 2615
= 298 1
s 3347
= 1073 1
+ 51 2119
= 1 2422
= 2422 1
+ 2119 51
+ 5 5
+ 3472 51
= 3473 1
+ 1 231
+ 5 231
+ 51 8
= 3476 3477
spec 34 1 2615
spec 33 51 3479
spec 3478 1 3480
+ 1 51
+ 1 3482
+ 5 51
+ 5 3484
= 3485 8
spec 15 1 2615
spec 14 51 3487
refl 3483
law 3489
subst 3486 3482 231 3488 3490
+ 3472 1
+ 5 8
= 3492 3493
spec 23 1 2615
spec 22 1 3495
spec 3494 51 3496
subst 3474 3483 3475 3491 3497
subst 3474 3475 3468 3481 3498
= 2422 3482
= 1639 1
+ 51 51
* 3502 1
* 3502 5
= 3504 1
+ 55 55
+ 734 734
= 3507 1
+ 1 55
+ 5 734
= 3510 8
spec 56 1 2615
refl 3509
law 3513
subst 3511 55 1 3512 3514
+ 1 734
= 3507 3516
refl 3506
law 3518
subst 3517 55 1 3512 3519
subst 3508 3509 2119 3515 3520
= 3503 3506
+ 51 5
* 3523 1
+ 55 59
= 3524 3525
all 3526
spec 80 51 2615
spec 3527 51 3528
spec 3522 1 3529
subst 3505 3506 2119 3521 3530
= 1639 64
= 1 3502
= 3502 1
+ 51 0
s 3535
= 3536 208
add0 51
law 3538
refl 3536
law 3540
subst 3537 3535 51 3539 3541
addS 51 0
law 3543
subst 3534 3536 732 3542 3544
refl 3502
law 3546
subst 3533 3502 732 3545 3547
refl 2102
law 3549
subst 3532 732 3502 3548 3550
subst 3501 3503 2119 3531 3551
refl 2436
law 3553
subst 3500 2102 2119 3552 3554
subst 3470 3471 3468 3499 3555
subst 3469 2436 3468 3556 3554
s 2119
= 1 3473
+ 2119 0
s 3560
+ 3472 0
s 3562
= 3563 208
add0 2119
law 3565
refl 3561
law 3567
subst 3564 3560 2119 3566 3568
addS 2119 0
law 3570
subst 3474 3561 3558 3569 3571
refl 3471
law 3573
subst 3559 3471 3558 3572 3574
= 1073 208
= 1072 1
* 1 3502
* 5 3502
= 3579 1
+ 52 52
* 5 51
+ 3582 3582
= 3583 1
+ 1 52
+ 5 3582
= 3586 8
spec 53 1 2615
refl 3585
law 3589
subst 3587 52 1 3588 3590
+ 1 3582
= 3583 3592
refl 3581
law 3594
subst 3593 52 1 3588 3595
subst 3584 3585 2119 3591 3596
* 5 231
+ 3582 59
= 3598 3599
spec 74 1 2615
spec 73 51 3601
spec 3600 51 3602
subst 3580 3581 2119 3597 3603
= 1072 59
refl 3347
law 3606
subst 3605 732 3502 3548 3607
subst 3577 3578 2119 3604 3608
refl 3466
law 3610
subst 3576 3347 2119 3609 3611
subst 3467 3558 3471 3575 3612
subst 3467 3471 3468 3499 3613
subst 3467 3468 2436 3557 3614
= 298 208
refl 183
law 3617
subst 3616 17 3347 2615 3618
subst 3465 3466 2436 3615 3619
subst 2943 183 2436 3620 2615
mp 3343 3464 3621
intro 3622
intro 3623
mp 3348 2615 2615
intro 3625
intro 3626
mp 3350 2615 3627
intro 3628
dne 3629
mp 3348 3624 3630
intro 3631
mp 1128 2615 2615
intro 3633
intro 3634
mp 3350 2615 3635
intro 3636
dne 3637
mp 1128 3632 3638
intro 3639
mp 3351 3640 2615
mp 3463 2615 3641
intro 3642
gen 3643
mp 3353 3459 3644
intro 3645
dne 3646
mp 3346 2615 3647
intro 3648
gen 3649
mp 3320 3342 3650
intro 3651
dne 3652
intro 3653
mp 1129 2615 2615
intro 3655
intro 3656
mp 1131 2615 3657
intro 3658
dne 3659
mp 1129 3654 3660
intro 3661
mp 1131 2615 3635
intro 3663
dne 3664
mp 1128 3662 3665
intro 3666
mp 1132 2615 2615
intro 3668
intro 3669
mp 1681 2615 3670
intro 3671
dne 3672
mp 1132 3667 3673
intro 3674
mp 1680 2615 2615
intro 3676
intro 3677
mp 1681 2615 3678
intro 3679
dne 3680
mp 1680 3675 3681
intro 3682
mp 1682 3683 2615
mp 3286 2615 3684
intro 3685
gen 3686
mp 1684 2615 3687
intro 3688
dne 3689
mp 3319 2615 3690
intro 3691
gen 3692
mp 1687 2615 3693
intro 3694
dne 3695
intro 3696
gen 3697
gen 3698
mp 2495 3315 3699
intro 3700
spec 2482 1 2615
mp 2478 2615 2615
intro 3703
intro 3704
mp 2481 3702 3705
intro 3706
dne 3707
spec 1762 1 2615
spec 1761 732 3709
mp 2486 3710 2615
mp 2477 3708 3711
intro 3712
mp 2487 2615 3713
imp 2477 2486
spec 1762 732 2615
spec 3715 1 3716
mp 2479 2615 2615
intro 3718
intro 3719
mp 2481 3702 3720
intro 3721
dne 3722
mp 2440 3723 2615
mp 2477 3717 3724
intro 3725
mp 2488 3714 3726
intro 3727
gen 3728
mp 2492 3701 3729
intro 3730
spec 2445 1 2615
mp 2441 2615 2615
intro 3733
intro 3734
mp 2444 3732 3735
intro 3736
dne 3737
= 51 732
= 733 732
imp 3740 89
all 3741
imp 3742 89
imp 1737 89
all 3744
imp 3745 89
= 51 1
imp 3747 89
imp 3746 3748
spec 204 51 2615
spec 3749 732 3750
+ 732 0
= 3752 732
spec 3741 0 2615
= 3752 1
= 1 732
refl 732
law 3757
subst 3756 732 3502 3548 3758
+ 3502 0
add0 3502
law 3761
+ 1 0
= 3752 3763
refl 3752
law 3765
subst 3764 732 3502 3548 3766
subst 3755 3760 3502 3762 3767
subst 3755 3502 732 3759 3768
mp 3753 3754 3769
intro 3770
mp 3743 3751 3771
= 2102 732
imp 3773 89
all 3774
imp 3775 89
spec 2476 732 2615
spec 92 732 2615
mp 3776 3777 3778
spec 2132 1 2615
mp 2128 2615 2615
intro 3781
intro 3782
mp 2131 3780 3783
intro 3784
dne 3785
mp 2123 3786 2615
mp 2127 3779 3787
subst 3756 732 51 3788 3758
mp 3739 3772 3789
intro 3790
mp 2413 3738 3791
intro 3792
mp 2478 2615 3793
imp 2475 1758
all 3795
+ 3347 51
+ 1072 51
= 3798 1
subst 2072 5 2436 2615 3192
= 3798 3482
refl 3797
law 3802
subst 3801 3347 2119 3609 3803
subst 3799 3471 3468 3499 3804
subst 3799 3468 2436 3557 3805
subst 3799 2436 5 3800 3806
* 17 732
+ 3808 51
= 59 3809
imp 3810 89
all 3811
imp 3812 89
imp 3813 2484
all 3814
* 127 732
+ 3816 51
= 59 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 1755
all 3822
imp 3821 952
imp 283 3824
all 3825
imp 3823 3826
spec 1762 3797 2615
spec 3827 732 3828
spec 2470 1 2615
spec 2469 732 3830
mp 3815 3829 3831
subst 2477 3797 5 3807 3832
mp 3796 2615 3833
intro 3834
gen 3835
mp 2439 2615 3836
intro 3837
dne 3838
intro 3839
mp 2479 3794 3840
intro 3841
gen 3842
mp 2483 3731 3843
intro 3844
spec 2461 1 2615
= 59 363
imp 3847 89
all 3848
imp 3849 89
= 70 2138
imp 3851 89
all 3852
imp 3853 89
+ 2138 5
= 70 3855
imp 3856 89
all 3857
imp 3858 89
imp 3859 1553
imp 3854 3860
spec 1781 1 2615
spec 1780 69 3862
spec 3861 51 3863
= 1 363
= 253 1030
spec 66 17 2615
spec 3866 5 3867
refl 69
law 3869
subst 3865 69 1448 3868 3870
= 70 163
imp 3872 89
all 3873
imp 3874 89
imp 2367 3875
spec 264 1 2615
spec 263 5 3877
spec 3876 17 3878
mp 283 3879 2615
subst 1553 1448 69 3871 3880
mp 3850 3864 3881
mp 2467 3882 2615
mp 2460 3846 3883
intro 3884
intro 3885
gen 3886
gen 3887
gen 3888
mp 2471 3845 3889
intro 3890
spec 2455 1 2615
spec 2454 51 3892
mp 2460 3893 2615
spec 97 1 2615
mp 97 3894 3895
intro 3896
gen 3897
mp 2462 3891 3898
intro 3899
imp 2020 89
imp 279 1747
imp 136 3902
spec 229 5 2615
spec 3903 1 3904
imp 207 136
imp 1777 3906
spec 1556 5 2615
spec 3907 1 3908
mp 1553 3909 2615
mp 207 3910 2615
mp 123 3905 3911
spec 1556 1 2615
spec 1555 5 3913
mp 283 3914 2615
mp 3901 3915 2615
mp 219 3912 3916
mp 119 2615 3917
intro 3918
subst 2072 5 0 2615 3192
subst 119 0 5 3920 2615
intro 3921
= 48 17
imp 3923 89
all 3924
imp 3925 89
spec 2451 5 2615
subst 431 1 0 2615 2615
mp 3926 3927 3928
mp 2020 3922 3929
refl 1
law 3931
subst 2092 1 5 3930 3932
mp 119 2615 3933
intro 3934
mp 207 3919 3935
intro 3936
dne 3937
mp 119 2615 3938
intro 3939
subst 2092 1 0 2615 3932
subst 1747 0 1 3941 2615
intro 3942
spec 2451 1 2615
subst 283 5 0 2615 2615
mp 2450 3944 3945
mp 206 3943 3946
mp 119 2615 3947
intro 3948
mp 3901 3940 3949
intro 3950
dne 3951
intro 3952
intro 3953
gen 3954
gen 3955
mp 2456 3900 3956
intro 3957
spec 49 1 2615
= 1 2263
refl 48
law 3961
subst 3960 48 5 2615 3962
subst 1747 48 0 3959 3963
mp 2020 2615 3964
intro 3965
gen 3966
mp 2449 2615 3967
intro 3968
dne 3969
intro 3970
gen 3971
mp 2452 3958 3972
intro 3973
imp 2091 206
+ 1639 1
= 3976 17
imp 3977 89
imp 2101 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 2097 3983
imp 3984 89
imp 3975 3985
imp 3986 89
imp 3987 89
all 3988
spec 2051 1 2615
spec 2050 732 3990
imp 2091 2072
= 2103 127
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
imp 2101 3997
imp 3998 89
imp 2097 3999
imp 4000 89
imp 3992 4001
imp 4002 89
imp 4003 89
all 4004
imp 2397 89
all 4006
imp 4007 89
spec 2089 5 2615
spec 4008 732 4009
= 17 2422
spec 3284 5 2615
* 732 17
+ 4013 51
= 1 4014
= 4014 1
imp 2091 2020
+ 4013 1
= 4018 127
imp 4019 89
imp 2101 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 2097 4025
imp 4026 89
imp 4017 4027
imp 4028 89
imp 2091 2019
* 732 127
+ 4031 1
= 4032 142
imp 4033 89
imp 2101 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 2097 4039
imp 4040 89
imp 4030 4041
imp 4042 89
imp 2091 2053
= 2103 142
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
imp 2101 4049
imp 4050 89
imp 2097 4051
imp 4052 89
imp 4044 4053
imp 4054 89
imp 4055 4019
imp 4043 4056
= 4018 379
imp 4058 89
imp 2101 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 2097 4064
imp 4065 89
imp 4017 4066
imp 4067 89
= 1 142
imp 2091 4069
= 2103 379
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
imp 2101 4075
imp 4076 89
imp 2097 4077
imp 4078 89
imp 4070 4079
imp 4080 89
= 3976 142
imp 4081 4082
imp 4068 4083
all 4084
= 2026 527
imp 4086 89
imp 2025 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 508 4092
imp 4093 89
imp 2021 4094
imp 4095 89
imp 2019 2967
= 2055 527
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
imp 438 4102
imp 4103 89
imp 508 4104
imp 4105 89
imp 4097 4106
imp 4107 89
= 2005 379
imp 4108 4109
imp 4096 4110
all 4111
all 4112
spec 2176 17 2615
spec 4113 732 4114
spec 4085 5 4115
spec 4057 1 4116
mp 4029 4117 2615
mp 4003 4118 2615
= 4014 4018
imp 4055 952
= 127 2119
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
all 4121
imp 4126 4127
imp 4127 4126
imp 4129 89
imp 4128 4130
spec 2420 17 2615
mp 4128 2615 2615
intro 4133
intro 4134
mp 4131 4132 4135
intro 4136
dne 4137
mp 4126 4138 2615
spec 4121 1 4139
mp 4003 4140 2615
subst 2092 1 51 4141 3932
refl 2422
law 4143
subst 4120 51 1 4142 4144
subst 4016 3976 17 4119 4145
subst 4015 2422 17 4146 4144
mp 4011 4012 4147
intro 4148
mp 3286 2615 4149
intro 4150
gen 4151
mp 4005 4010 4152
intro 4153
dne 4154
mp 3319 2615 4155
intro 4156
gen 4157
mp 3989 3991 4158
intro 4159
dne 4160
intro 4161
mp 2441 2615 4162
= 17 2119
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
spec 2434 1 2615
subst 2413 2436 5 3800 4169
mp 4168 2615 4170
intro 4171
gen 4172
mp 2439 2615 4173
intro 4174
dne 4175
intro 4176
mp 2442 4163 4177
intro 4178
gen 4179
mp 2446 3974 4180
intro 4181
spec 2428 1 2615
imp 2433 2427
imp 2427 2433
imp 4185 89
imp 4184 4186
spec 2132 2436 2615
mp 4184 2615 2615
intro 4189
intro 4190
mp 4187 4188 4191
intro 4192
dne 4193
mp 2433 4194 2615
mp 2427 4183 4195
intro 4196
gen 4197
mp 2435 4182 4198
intro 4199
= 2102 4014
imp 4201 89
spec 2425 5 2615
spec 4202 1 4203
mp 2423 4204 2615
mp 89 2615 4205
intro 4206
gen 4207
mp 2425 2615 4208
intro 4209
dne 4210
intro 4211
gen 4212
mp 2429 4200 4213
intro 4214
s 4014
+ 4216 1
= 4217 4014
imp 4218 89
all 4219
imp 4220 89
spec 196 2422 2615
+ 4014 1
= 4223 4014
imp 4224 89
all 4225
imp 4226 89
+ 4031 51
s 4228
+ 4229 1
= 4230 4228
imp 4231 89
all 4232
imp 4233 89
+ 4228 1
= 4235 5
imp 4236 89
all 4237
imp 4238 89
= 4230 5
imp 4240 89
all 4241
imp 4242 89
imp 4239 4243
imp 4234 4244
* 732 142
+ 4246 51
s 4247
+ 4248 1
= 4249 17
imp 4250 89
all 4251
imp 4252 89
= 4249 5
imp 4254 89
all 4255
imp 4256 89
imp 123 4257
imp 4253 4258
all 4259
s 2422
spec 140 4261 2615
spec 4260 2422 4262
spec 4245 2422 4263
* 732 183
+ 4265 1
= 4266 4014
imp 4267 89
all 4268
imp 4269 89
= 4217 4265
imp 4271 89
all 4272
imp 4273 89
* 732 298
= 4230 4275
imp 4276 89
all 4277
imp 4278 89
+ 4275 1
= 4280 5
imp 4281 89
all 4282
imp 4283 89
imp 4284 4243
imp 4279 4285
* 732 6
spec 4260 4287 4262
spec 4286 2422 4288
= 4261 4287
= 4216 1
imp 4291 4243
spec 125 4261 2615
spec 4292 4287 4293
+ 51 3472
+ 51 4295
= 1 4265
= 4265 1
* 3502 3523
+ 51 17
* 3502 4300
= 4301 1
+ 3523 3523
+ 4300 4300
= 4304 1
+ 5 3523
+ 51 4306
+ 17 4300
+ 51 4308
= 4309 231
+ 17 231
+ 51 25
= 4311 4312
+ 127 8
+ 5 128
= 4314 4315
all 4316
spec 34 5 2615
spec 4317 51 4318
spec 4313 5 4319
refl 4307
law 4321
subst 4310 4306 4295 4320 4322
+ 4300 1
= 4324 4312
+ 3523 1
= 4326 3477
all 4327
spec 23 51 2615
spec 4328 5 4329
spec 4325 3523 4330
subst 4305 4307 4296 4323 4331
* 51 3523
+ 4333 4333
* 51 4300
+ 4335 4335
= 4336 1
+ 3523 4333
+ 4300 4335
= 4339 4324
= 4335 1
* 51 51
+ 4342 734
* 51 17
+ 4342 4344
= 4345 1
+ 51 734
+ 51 4344
= 4348 231
spec 56 5 2615
refl 4347
law 4351
subst 4349 734 5 4350 4352
+ 1 4344
= 4345 4354
spec 56 51 2615
refl 4343
law 4357
subst 4355 4342 51 4356 4358
subst 4346 4347 3523 4353 4359
* 51 231
+ 4342 55
= 4361 4362
* 51 8
+ 734 55
= 4364 4365
all 4366
spec 74 51 2615
spec 4367 51 4368
spec 4363 5 4369
subst 4341 4343 3523 4360 4370
refl 4338
law 4372
subst 4340 4333 3523 4371 4373
+ 1 4335
= 4336 4375
refl 4334
law 4377
subst 4376 4333 3523 4371 4378
subst 4337 4338 4303 4374 4379
spec 3522 3523 3529
subst 4302 4334 4303 4380 4381
subst 4302 4303 4296 4332 4382
* 3502 6
* 3502 183
= 4385 3503
= 183 1
= 25 42
spec 15 5 2615
spec 4388 51 4389
+ 17 51
= 1 4391
= 4391 1
+ 5 0
s 4394
+ 17 0
s 4396
= 4397 208
add0 5
law 4399
refl 4395
law 4401
subst 4398 4394 5 4400 4402
addS 5 0
law 4404
subst 4393 4395 6 4403 4405
refl 3484
law 4407
subst 4392 3484 6 4406 4408
subst 4387 3484 3523 4390 4409
refl 4384
law 4411
subst 4386 6 3523 4410 4412
* 1 183
= 4265 4414
refl 4287
law 4416
subst 4415 732 3502 3548 4417
subst 4298 4384 4299 4413 4418
subst 4298 4299 4296 4383 4419
subst 4297 4287 4296 4420 4417
+ 4295 51
+ 17 17
+ 51 4423
+ 4424 51
= 4425 1
+ 51 3473
+ 4423 51
+ 51 4428
= 4429 231
= 4428 1
+ 17 4391
= 4432 25
refl 3485
law 4434
subst 4433 3484 3523 4390 4435
+ 4423 1
+ 17 25
= 4437 4438
= 174 4314
all 4440
spec 23 5 2615
spec 4441 5 4442
spec 4439 51 4443
subst 4431 3485 4306 4436 4444
subst 4431 4306 4295 4320 4445
refl 4427
law 4447
subst 4430 3473 4295 4446 4448
+ 4424 1
+ 51 4437
= 4450 4451
spec 4328 3472 4329
spec 4452 51 4453
subst 4426 4427 4296 4449 4454
s 4295
= 1 4425
+ 4295 0
s 4458
+ 4424 0
s 4460
= 4461 208
add0 4295
law 4463
refl 4459
law 4465
subst 4462 4458 4295 4464 4466
addS 4295 0
law 4468
subst 4426 4459 4456 4467 4469
refl 4422
law 4471
subst 4457 4422 4456 4470 4472
= 4216 208
= 4014 3482
= 4013 1
* 3502 17
= 4477 1
+ 4344 4344
= 4479 1
+ 17 4344
= 4481 25
refl 3510
law 4483
subst 4482 734 5 4350 4484
= 4479 4354
refl 3507
law 4487
subst 4486 734 5 4350 4488
subst 4480 3510 3472 4485 4489
spec 3522 5 3529
subst 4478 3507 3472 4490 4491
= 4013 1396
refl 1639
law 4494
subst 4493 732 3502 3548 4495
subst 4476 3504 3472 4492 4496
subst 4475 1639 3472 4497 4144
subst 4016 3473 4295 4446 4498
refl 4261
law 4500
subst 4474 2422 4295 4499 4501
subst 4291 4456 4422 4473 4502
subst 4291 4422 4296 4455 4503
subst 4291 4296 4287 4421 4504
mp 4290 4294 4505
mp 4274 4289 4506
= 3976 4014
imp 4508 89
all 4509
imp 4510 89
= 4266 1639
imp 4512 89
all 4513
imp 4514 89
= 4280 4013
imp 4516 89
all 4517
imp 4518 89
= 4018 5
imp 4520 89
all 4521
imp 4522 89
imp 4523 4284
imp 4519 4524
* 732 576
+ 4526 1
= 4527 17
imp 4528 89
all 4529
imp 4530 89
= 4527 5
imp 4532 89
all 4533
imp 4534 89
imp 123 4535
imp 4531 4536
all 4537
spec 140 4287 2615
spec 4538 2102 4539
spec 4525 2422 4540
= 680 5
imp 4542 89
all 4543
imp 4544 89
= 4280 1639
imp 4546 89
all 4547
imp 4548 89
imp 4545 4549
imp 3743 4550
= 4018 1639
imp 4552 89
all 4553
imp 4554 89
imp 123 4555
imp 3743 4556
all 4557
= 733 127
imp 4559 89
all 4560
imp 4561 89
= 4018 163
imp 4563 89
all 4564
imp 4565 89
imp 123 4566
imp 4562 4567
all 4568
all 4569
spec 172 732 2615
spec 4570 732 4571
spec 4558 6 4572
spec 4551 1 4573
spec 107 732 2615
mp 3743 4574 4575
mp 201 4576 3145
mp 4515 4541 4577
imp 3501 4523
spec 125 2102 2615
spec 4579 2422 4580
mp 2423 4581 2615
mp 4511 4578 4582
mp 4270 4507 4583
mp 4221 4264 4584
spec 107 2422 2615
mp 4227 4585 4586
mp 4221 4222 4587
mp 89 2615 4588
intro 4589
s 4013
+ 4591 1
= 4592 4013
imp 4593 89
all 4594
imp 4595 89
spec 196 1639 2615
= 4018 4013
imp 4598 89
all 4599
imp 4600 89
s 4031
+ 4602 1
= 4603 4031
imp 4604 89
all 4605
imp 4606 89
= 4032 5
imp 4608 89
all 4609
imp 4610 89
= 4603 5
imp 4612 89
all 4613
imp 4614 89
imp 4611 4615
imp 4607 4616
s 4246
+ 4618 1
= 4619 17
imp 4620 89
all 4621
imp 4622 89
= 4619 5
imp 4624 89
all 4625
imp 4626 89
imp 123 4627
imp 4623 4628
all 4629
spec 140 1640 2615
spec 4630 1639 4631
spec 4617 1639 4632
= 3976 4013
imp 4634 89
all 4635
imp 4636 89
= 4592 1639
imp 4638 89
all 4639
imp 4640 89
= 4603 4013
imp 4642 89
all 4643
imp 4644 89
imp 4523 4615
imp 4645 4646
spec 4630 2102 4631
spec 4647 1639 4648
= 1640 2102
= 4591 1
imp 4651 4615
spec 125 1640 2615
spec 4652 2102 4653
= 1 1639
subst 4655 2102 2422 2615 3550
subst 4015 2422 4295 4499 4144
s 3472
= 1 4428
+ 4423 0
s 4660
= 4661 208
add0 3472
law 4663
refl 3563
law 4665
subst 4662 3562 3472 4664 4666
addS 3472 0
law 4668
subst 4431 3563 4658 4667 4669
refl 3473
law 4671
subst 4659 3473 4658 4670 4672
= 4591 208
refl 1640
law 4675
subst 4674 1639 3472 4497 4676
subst 4651 4658 3473 4673 4677
subst 4651 3473 4295 4446 4678
subst 4651 4295 2422 4657 4679
subst 4651 2422 2102 4656 4680
mp 4650 4654 4681
mp 4641 4649 4682
spec 4558 1 4572
spec 4557 5 4684
mp 3743 4685 4575
mp 219 4686 2615
mp 4637 4683 4687
mp 4596 4633 4688
spec 107 1639 2615
mp 4601 4689 4690
mp 4596 4597 4691
mp 89 2615 4692
intro 4693
mp 3142 4590 4694
intro 4695
dne 4696
intro 4697
gen 4698
gen 4699
mp 2426 4215 4700
intro 4701
imp 4003 2115
spec 2117 5 2615
spec 4703 1 4704
mp 2114 4705 2615
= 2102 17
imp 4707 89
all 4708
imp 4709 89
imp 4167 4710
imp 4710 4167
imp 4712 89
imp 4711 4713
spec 2132 5 2615
mp 4712 2615 2615
intro 4716
intro 4717
mp 4714 4715 4718
intro 4719
dne 4720
imp 206 4710
imp 4710 206
imp 4723 89
imp 4722 4724
= 2102 127
imp 4726 89
all 4727
imp 4728 89
imp 206 4729
imp 4729 206
imp 4731 89
imp 4730 4732
imp 4733 89
imp 4003 4734
= 70 142
imp 4736 89
all 4737
imp 4738 89
imp 206 4739
imp 4739 206
imp 4741 89
imp 4740 4742
imp 4743 89
imp 2397 4744
all 4745
spec 2375 5 2615
spec 4746 732 4747
spec 4735 1 4748
mp 2114 4749 2615
mp 4722 2615 2615
intro 4751
intro 4752
mp 4725 4750 4753
intro 4754
dne 4755
mp 206 4756 2615
mp 4710 4721 4757
mp 4167 2615 4758
intro 4759
mp 207 4706 4760
intro 4761
gen 4762
intro 4763
mp 2416 2615 4764
imp 2114 89
all 4766
spec 2089 1 2615
spec 2088 732 4768
= 0 51
= 231 51
imp 4771 89
all 4772
imp 4773 89
= 0 1
imp 4775 89
imp 244 4776
spec 204 0 2615
spec 4777 51 4778
spec 235 0 2615
mp 4774 4779 4780
imp 4003 952
spec 4782 1 2615
mp 2114 4783 2615
imp 4003 206
all 4785
imp 4167 4786
imp 4786 4167
imp 4788 89
imp 4787 4789
spec 2411 5 2615
mp 4787 2615 2615
intro 4792
intro 4793
mp 4790 4791 4794
intro 4795
dne 4796
mp 4167 4797 2615
spec 4785 1 4798
mp 2114 4799 2615
subst 2092 1 0 4800 3932
subst 4775 1 51 4784 4801
mp 4770 4781 4802
mp 89 2615 4803
intro 4804
gen 4805
mp 4767 4769 4806
intro 4807
dne 4808
intro 4809
intro 4810
mp 2417 4765 4811
intro 4812
gen 4813
mp 2421 4702 4814
intro 4815
+ 17 1639
+ 0 2102
= 4817 4818
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
+ 127 69
+ 0 70
= 4826 4827
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 2085 206
all 4835
imp 244 4836
imp 4834 4837
spec 2403 1 2615
spec 2402 0 4839
spec 4838 732 4840
imp 2127 4825
spec 1868 732 2615
spec 4842 1 4843
mp 2127 4844 3787
mp 4825 4841 4845
= 3502 732
spec 2095 51 2615
mp 4847 4848 3759
intro 4849
mp 2097 4846 4850
intro 4851
mp 2407 2615 4852
mp 2129 2615 2615
intro 4854
intro 4855
mp 2131 3780 4856
intro 4857
dne 4858
imp 4825 2127
spec 1798 732 2615
spec 4860 1 4861
+ 127 1639
= 4863 4818
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
+ 142 1639
+ 17 2102
= 4871 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
spec 4785 1 2615
mp 2114 4880 2615
+ 127 2102
= 4817 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
= 4863 4872
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 4889
all 4897
spec 1855 732 2615
spec 4898 1 4899
spec 4897 5 4900
+ 142 2102
= 4817 4902
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4003 4909
+ 379 253
= 1788 4911
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 2397 4918
all 4919
spec 2188 5 2615
spec 4920 732 4921
spec 4910 1 4922
mp 2114 4923 2615
mp 4889 4901 4924
subst 4879 1 0 4881 4925
mp 4870 2615 4926
intro 4927
gen 4928
mp 4767 4769 4929
intro 4930
dne 4931
mp 4825 4862 4932
mp 2127 4859 4933
intro 4934
mp 2408 4853 4935
intro 4936
gen 4937
mp 2412 4816 4938
intro 4939
= 680 17
imp 4941 89
all 4942
imp 4943 89
= 184 142
imp 4945 89
all 4946
imp 4947 89
imp 2025 119
imp 4948 4949
imp 1819 4950
all 4951
spec 2251 5 2615
spec 4952 1 4953
spec 2249 17 4954
+ 379 163
= 4956 2178
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
+ 527 1835
= 1834 4964
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
+ 527 1833
= 4972 1836
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 1843
imp 4971 4980
+ 142 2308
+ 127 2310
= 4982 4983
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
+ 127 2308
+ 17 2310
= 4991 4992
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
= 4982 4992
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 4999 5006
imp 4990 5007
all 5008
all 5009
spec 1831 5 2615
spec 5010 1 5011
spec 1829 127 5012
spec 4981 17 5013
imp 2019 4069
= 2055 379
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
imp 438 5020
imp 5021 89
imp 508 5022
imp 5023 89
imp 5015 5024
imp 5025 89
= 1844 4964
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5026 5033
imp 2020 2967
= 2074 527
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
imp 394 5040
imp 5041 89
imp 240 5042
imp 5043 89
imp 5035 5044
imp 5045 89
+ 534 253
= 1788 5047
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 5046 5054
all 5055
spec 2188 127 2615
spec 5056 5 5057
spec 5034 1 5058
mp 2397 5059 2615
mp 4918 5014 5060
mp 4963 5061 2615
mp 2185 4955 5062
mp 2394 2615 2615
intro 5064
intro 5065
mp 2396 2615 5066
intro 5067
dne 5068
= 231 298
imp 5070 89
all 5071
imp 5072 89
= 231 576
imp 5074 89
all 5075
imp 5076 89
= 577 5
imp 5078 89
all 5079
imp 5080 89
imp 5081 244
imp 5077 5082
imp 123 244
imp 240 5084
all 5085
spec 140 51 2615
spec 5086 183 5087
spec 5083 5 5088
= 2 127
imp 5090 89
all 5091
imp 5092 89
imp 112 235
spec 190 0 2615
spec 5094 17 5095
spec 112 17 2615
mp 5093 5096 5097
mp 5073 5089 5098
mp 4944 5099 2615
mp 240 5069 5100
mp 394 2615 2615
intro 5102
intro 5103
mp 2392 5101 5104
intro 5105
dne 5106
mp 394 5063 5107
mp 4944 5108 2615
intro 5109
gen 5110
intro 5111
intro 5112
gen 5113
gen 5114
gen 5115
mp 2404 4940 5116
intro 5117
+ 142 163
= 5119 1789
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
+ 0 1835
= 1844 5127
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 1777
spec 1798 5 2615
spec 5135 17 5136
+ 379 1833
= 5138 1836
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
+ 17 1800
= 5146 1803
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 1819 5153
all 5154
spec 1855 5 2615
spec 5155 1 5156
spec 1853 17 5157
+ 379 1835
= 1844 5159
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 2066 5166
imp 2020 4069
= 2074 379
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
imp 394 5173
imp 5174 89
imp 240 5175
imp 5176 89
imp 5168 5177
imp 5178 89
+ 527 253
= 1788 5180
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5179 5187
all 5188
spec 2188 17 2615
spec 5189 5 5190
spec 5167 1 5191
mp 2085 5192 2615
mp 2185 5158 5193
subst 5145 1 0 2615 5194
mp 5126 5137 5195
intro 5196
mp 2368 2615 5197
imp 2019 206
= 2055 0
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
imp 438 5204
imp 5205 89
imp 508 5206
imp 5207 89
imp 5199 5208
imp 5209 89
imp 5210 89
all 5211
imp 2360 89
all 5213
imp 5214 89
spec 2089 0 2615
spec 5215 5 5216
= 127 0
imp 5218 206
+ 1835 5
= 5220 0
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 2025 5225
imp 5226 89
imp 374 5227
imp 5228 89
imp 5219 5229
imp 5230 89
imp 5231 206
spec 2362 17 2615
spec 5232 1 5233
mp 5210 5234 2615
= 5138 5127
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 119
imp 119 5242
imp 5244 89
imp 5243 5245
= 17 142
imp 5218 5247
= 680 142
imp 5249 89
all 5250
imp 5251 89
+ 1835 127
= 5253 379
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
imp 5252 5258
imp 5259 89
imp 374 5260
imp 5261 89
imp 5248 5262
imp 5263 89
+ 527 1800
+ 0 1802
= 5265 5266
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5273 1747
imp 1747 5273
imp 5275 89
imp 5274 5276
imp 5277 89
imp 5231 5278
imp 5264 5279
= 5 379
imp 2280 5281
= 2283 527
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
imp 526 5287
imp 5288 89
imp 1622 5289
imp 5290 89
imp 5282 5291
imp 5292 89
imp 2280 206
= 2296 0
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
imp 2147 5299
imp 5300 89
imp 1622 5301
imp 5302 89
imp 5294 5303
imp 5304 89
+ 534 2308
+ 0 2310
= 5306 5307
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 119
imp 119 5314
imp 5316 89
imp 5315 5317
imp 5318 89
imp 5305 5319
imp 5293 5320
all 5321
= 379 0
= 5 527
imp 5323 5324
= 231 527
imp 5326 89
all 5327
imp 5328 89
+ 2310 17
= 5330 534
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
imp 698 5335
imp 5336 89
imp 5329 5337
imp 5338 89
imp 5325 5339
imp 5340 89
imp 5323 2072
= 7 527
imp 5343 89
all 5344
imp 5345 89
+ 2310 5
= 5347 127
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 5346 5352
imp 5353 89
imp 5329 5354
imp 5355 89
imp 5342 5356
imp 5357 89
* 534 5
+ 705 5359
* 534 1
+ 142 5361
= 5360 5362
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 119
imp 119 5369
imp 5371 89
imp 5370 5372
imp 5373 89
imp 5358 5374
imp 5341 5375
all 5376
all 5377
= 527 0
imp 5379 2281
= 231 534
imp 5381 89
all 5382
imp 5383 89
+ 5361 17
= 5385 142
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
imp 983 5390
imp 5391 89
imp 5384 5392
imp 5393 89
imp 5380 5394
imp 5395 89
imp 5379 2072
= 7 534
imp 5398 89
all 5399
imp 5400 89
+ 5361 5
= 5402 127
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
imp 5401 5407
imp 5408 89
imp 5384 5409
imp 5410 89
imp 5397 5411
imp 5412 89
* 705 5
+ 379 5414
* 705 1
+ 142 5416
= 5415 5417
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5424 119
imp 119 5424
imp 5426 89
imp 5425 5427
imp 5428 89
imp 5413 5429
imp 5396 5430
all 5431
all 5432
all 5433
spec 2329 17 2615
spec 5434 127 5435
spec 5378 0 5436
spec 5322 5 5437
spec 5280 1 5438
mp 2343 5439 2615
mp 5210 5440 2615
mp 5243 2615 2615
intro 5442
intro 5443
mp 5246 5441 5444
intro 5445
dne 5446
= 1835 5
imp 5448 89
all 5449
imp 5450 89
= 5146 5266
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 5451 5458
spec 1868 17 2615
spec 5459 127 5460
mp 1974 5461 2615
mp 5242 5447 5462
subst 1747 1 0 5235 5463
mp 2020 2615 5464
intro 5465
gen 5466
mp 5212 5217 5467
intro 5468
dne 5469
intro 5470
mp 2369 5198 5471
intro 5472
intro 5473
gen 5474
gen 5475
gen 5476
mp 2376 5118 5477
intro 5478
= 0 0
imp 2020 5480
+ 70 0
= 5482 0
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 240 5487
imp 5488 89
imp 240 5489
imp 5490 89
imp 5481 5491
imp 5492 89
= 2332 0
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
imp 812 5498
imp 5499 89
imp 508 5500
imp 5501 89
imp 2021 5502
imp 5503 89
imp 5210 119
imp 5504 5505
imp 5218 2020
+ 1835 17
= 5508 0
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
imp 4948 5513
imp 5514 89
imp 374 5515
imp 5516 89
imp 5507 5517
imp 5518 89
imp 5231 119
imp 5519 5520
all 5521
all 5506
all 5523
spec 2348 0 2615
spec 5524 5 5525
spec 5522 1 5526
spec 5506 0 5527
mp 2360 5528 2615
refl 0
law 5530
intro 5531
mp 5481 2615 5532
mp 240 2615 2615
* 5 0
+ 5535 0
= 5536 0
spec 5484 0 2615
* 17 0
+ 5539 0
= 5540 1
+ 0 0
add0 0
law 5543
= 5540 3763
mul0 5
law 5546
refl 5536
law 5548
subst 5545 5535 0 5547 5549
subst 5541 5542 0 5544 5550
mp 5537 5538 5551
intro 5552
mp 5486 5534 5553
intro 5554
intro 5555
mp 5490 5533 5556
intro 5557
mp 5493 5529 5558
intro 5559
gen 5560
gen 5561
mp 2363 5479 5562
intro 5563
imp 2019 89
imp 5252 2334
imp 5566 89
= 5508 379
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
imp 4948 5572
imp 5573 89
= 127 17
imp 2137 5569
imp 5576 89
imp 5575 89
imp 119 5578
= 577 379
imp 5580 89
all 5581
imp 5582 89
+ 1833 127
= 5584 379
imp 5585 89
imp 5583 5586
imp 5587 89
* 379 17
+ 5589 142
= 5590 527
imp 5591 89
imp 2643 5592
imp 5593 89
+ 1800 1
= 5595 527
imp 5596 89
imp 5346 5597
imp 5598 89
= 142 1
imp 5600 89
imp 37 5601
imp 5602 89
imp 5599 5603
imp 5594 5604
* 527 127
+ 5606 379
= 5607 534
imp 5608 89
imp 2647 5609
imp 5610 89
+ 2308 1
= 5612 534
imp 5613 89
imp 5401 5614
imp 5615 89
imp 2153 2944
imp 5617 89
imp 5616 5618
imp 5611 5619
all 5620
= 680 705
imp 5622 89
all 5623
imp 5624 89
* 534 142
+ 5626 17
= 5627 705
imp 5628 89
imp 5625 5629
imp 5630 89
= 7 705
imp 5632 89
all 5633
imp 5634 89
+ 5359 1
= 5636 705
imp 5637 89
imp 5635 5638
imp 5639 89
= 142 5
imp 5641 2154
imp 5642 89
imp 5640 5643
imp 5631 5644
all 5645
all 5646
= 680 795
imp 5648 89
all 5649
imp 5650 89
* 705 127
+ 5652 17
= 5653 795
imp 5654 89
imp 5651 5655
imp 5656 89
= 7 795
imp 5658 89
all 5659
imp 5660 89
+ 5414 1
= 5662 795
imp 5663 89
imp 5661 5664
imp 5665 89
imp 5666 2156
imp 5657 5667
all 5668
all 5669
all 5670
= 2139 1277
imp 5672 89
imp 2137 5673
imp 5674 89
= 2148 1277
imp 5676 89
imp 2147 5677
imp 5678 89
imp 5679 2156
imp 5675 5680
all 5681
all 5682
all 5683
all 5684
spec 2163 379 2615
spec 5685 142 5686
spec 5671 5 5687
spec 5647 127 5688
spec 5621 1 5689
spec 5605 17 5690
mp 5588 5691 2615
mp 5577 5692 2615
mp 5575 2615 2615
intro 5694
intro 5695
mp 5579 5693 5696
intro 5697
dne 5698
intro 5699
mp 2137 2615 2615
mp 5568 5701 2615
intro 5702
mp 5577 5700 5703
mp 5575 2615 5704
intro 5705
gen 5706
mp 5570 2615 5707
intro 5708
dne 5709
intro 5710
mp 5571 2615 2615
intro 5712
intro 5713
mp 5573 2615 5714
intro 5715
dne 5716
mp 5571 5711 5717
intro 5718
mp 4948 2615 2615
intro 5720
intro 5721
mp 5573 2615 5722
intro 5723
dne 5724
mp 4948 5719 5725
intro 5726
= 5 142
imp 5218 5728
imp 374 5574
imp 5730 89
imp 5729 5731
mp 5730 2615 2615
intro 5733
intro 5734
mp 5732 2615 5735
intro 5736
dne 5737
= 0 127
imp 5739 89
= 2 142
imp 5741 89
all 5742
imp 5743 89
imp 4776 244
imp 112 5745
spec 225 0 2615
spec 5746 127 5747
spec 112 127 2615
mp 5744 5748 5749
subst 206 0 127 2615 5531
mp 5218 2615 5751
intro 5752
mp 5740 5750 5753
mp 374 5738 5754
mp 5574 5727 5755
intro 5756
mp 5252 2615 2615
mp 2333 5758 2615
intro 5759
mp 5567 5757 5760
mp 37 2615 5761
intro 5762
gen 5763
mp 2335 2615 5764
intro 5765
dne 5766
intro 5767
mp 2336 2615 2615
intro 5769
intro 5770
mp 2338 2615 5771
intro 5772
dne 5773
mp 2336 5768 5774
intro 5775
mp 812 2615 2615
intro 5777
intro 5778
mp 2338 2615 5779
intro 5780
dne 5781
mp 812 5776 5782
intro 5783
mp 2340 2615 2615
intro 5785
intro 5786
mp 2342 2615 5787
intro 5788
dne 5789
= 0 17
imp 5791 89
spec 5746 17 5747
mp 5093 5793 5097
subst 206 0 17 2615 5531
mp 2019 2615 5795
intro 5796
mp 5792 5794 5797
mp 508 5790 5798
mp 2339 5784 5799
mp 119 2615 5800
intro 5801
mp 2054 2615 2615
intro 5803
intro 5804
mp 2065 2615 5805
intro 5806
dne 5807
mp 2019 5808 2615
subst 2092 1 127 5809 3932
mp 2331 2615 2615
intro 5811
intro 5812
mp 2342 2615 5813
intro 5814
dne 5815
mp 2019 5816 2615
subst 1747 127 1 5810 5817
mp 119 2615 5818
intro 5819
mp 5565 5802 5820
intro 5821
dne 5822
intro 5823
intro 5824
gen 5825
gen 5826
gen 5827
gen 5828
mp 2349 5564 5829
intro 5830
imp 2280 89
+ 142 5359
+ 17 5361
= 5833 5834
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
= 680 527
imp 5842 89
all 5843
imp 5844 89
imp 5346 1747
imp 5845 5846
imp 5841 5847
+ 127 5414
+ 17 5416
= 5849 5850
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 5401 119
imp 983 5858
imp 5857 5859
all 5860
spec 2251 142 2615
spec 5861 5 5862
spec 5848 1 5863
= 2309 4992
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
+ 379 2310
= 4991 5872
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
+ 527 5361
= 5833 5880
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
+ 527 5359
= 5888 5834
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 5841
imp 5887 5896
+ 127 5416
= 5415 5898
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
= 5415 5850
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 5857 5912
imp 5905 5913
all 5914
* 795 5
+ 142 5916
* 795 1
+ 127 5918
= 5917 5919
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
+ 127 5916
+ 17 5918
= 5927 5928
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
= 5917 5928
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 5935 5942
imp 5926 5943
all 5944
all 5945
spec 1831 142 2615
spec 5946 5 5947
spec 5915 127 5948
spec 5897 1 5949
imp 5323 4069
= 5347 379
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
imp 5346 5956
imp 5957 89
imp 5329 5958
imp 5959 89
imp 5951 5960
imp 5961 89
+ 17 5359
= 5963 5880
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 5962 5970
spec 5056 142 5057
spec 5971 5 5972
mp 2294 5973 2615
mp 5879 5950 5974
+ 379 5361
= 5888 5976
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
+ 379 5359
= 5984 5834
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 5895
imp 5983 5992
+ 534 5414
= 5994 5898
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
= 5994 5850
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 5857 6008
imp 6001 6009
all 6010
spec 5946 127 5947
spec 6011 17 6012
spec 5993 1 6013
mp 2318 6014 2615
+ 17 2308
= 6016 2311
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
+ 127 5359
= 6024 5834
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
+ 127 5361
= 5963 6032
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6031 6039
+ 17 5414
= 6041 5898
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 5857 6048
all 6049
spec 1855 142 2615
spec 6050 1 6051
spec 6040 17 6052
imp 5323 2053
= 5347 142
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
imp 5346 6059
imp 6060 89
imp 5329 6061
imp 6062 89
imp 6054 6063
imp 6064 89
= 5963 5976
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 6065 6072
spec 5189 142 5190
spec 6073 1 6074
mp 2307 6075 2615
mp 6023 6053 6076
mp 5006 6015 6077
mp 5871 5975 6078
mp 4999 5864 6079
mp 2291 2615 2615
intro 6081
intro 6082
mp 2293 2615 6083
intro 6084
dne 6085
= 0 142
imp 6087 89
= 2 379
imp 6089 89
all 6090
imp 6091 89
spec 5746 142 5747
spec 112 142 2615
mp 6092 6093 6094
subst 206 0 142 2615 5531
mp 2280 2615 6096
intro 6097
mp 6088 6095 6098
mp 1622 6086 6099
mp 526 2615 2615
intro 6101
intro 6102
mp 2289 6100 6103
intro 6104
dne 6105
mp 526 6080 6106
mp 2304 2615 2615
intro 6108
intro 6109
mp 2306 2615 6110
intro 6111
dne 6112
mp 1622 6113 6099
mp 2147 2615 2615
intro 6115
intro 6116
mp 2302 6114 6117
intro 6118
dne 6119
mp 2147 6107 6120
mp 119 2615 6121
intro 6122
mp 2295 2615 2615
intro 6124
intro 6125
mp 2306 2615 6126
intro 6127
dne 6128
mp 2280 6129 2615
subst 2092 1 17 6130 3932
+ 379 2263
+ 142 48
= 6132 6133
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 6140 5575
imp 5575 6140
imp 6142 89
imp 6141 6143
+ 527 2263
= 6145 2265
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 5600
imp 5600 6152
imp 6154 89
imp 6153 6155
imp 6156 89
spec 2278 127 2615
spec 6157 17 6158
mp 6141 2615 2615
intro 6160
intro 6161
mp 6144 6159 6162
intro 6163
dne 6164
+ 527 69
+ 379 70
= 6166 6167
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
subst 6174 142 0 2615 2615
mp 6140 6165 6175
subst 5600 17 1 6131 6176
mp 2282 2615 2615
intro 6178
intro 6179
mp 2293 2615 6180
intro 6181
dne 6182
mp 2280 6183 2615
subst 1747 127 1 6177 6184
mp 119 2615 6185
intro 6186
mp 5832 6123 6187
intro 6188
dne 6189
intro 6190
mp 2319 2615 6191
= 4991 2311
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
= 2309 4983
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
= 5888 5362
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
imp 5841 5895
imp 6213 6214
spec 6011 5 6012
spec 6215 17 6216
= 5963 5362
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 5841 6224
spec 6050 5 6051
spec 6225 127 6226
mp 5879 6227 5974
mp 6206 6217 6228
subst 2072 5 1 2615 3192
subst 6072 1 5 6230 6076
mp 6199 6229 6231
intro 6232
mp 2320 6192 6233
intro 6234
intro 6235
intro 6236
gen 6237
gen 6238
gen 6239
gen 6240
gen 6241
mp 2330 5831 6242
intro 6243
* 0 17
+ 142 6245
= 6246 1
= 2264 1
add0 17
law 6249
= 2264 128
refl 2265
law 6252
subst 6251 48 0 3959 6253
subst 6248 4396 17 6250 6254
subst 6247 2265 17 6255 2615
= 1 6246
+ 127 0
add0 127
law 6259
= 6246 143
spec 49 5 2615
refl 2264
law 6263
subst 6261 2263 0 6262 6264
subst 6247 6258 127 6260 6265
subst 6257 2264 127 6266 6264
subst 5600 2264 17 6256 6267
mp 5575 2615 6268
intro 6269
gen 6270
mp 2268 2615 6271
intro 6272
dne 6273
mp 37 2615 6274
intro 6275
gen 6276
mp 2271 2615 6277
intro 6278
dne 6279
intro 6280
mp 2273 2615 6281
+ 142 2263
= 6283 2265
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
+ 17 2263
= 6291 2265
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
spec 2261 0 2615
spec 6298 5 6299
subst 6290 5 1 2615 6300
intro 6301
mp 2274 6282 6302
intro 6303
gen 6304
gen 6305
mp 2279 6244 6306
intro 6307
+ 5 5539
+ 5 70
= 6309 6310
imp 6311 89
all 6312
imp 6313 89
spec 2258 0 2615
+ 1 5535
= 6316 6316
spec 6312 0 2615
refl 6316
law 6319
mp 6317 6318 6320
intro 6321
mp 6314 6315 6322
intro 6323
gen 6324
gen 6325
mp 2262 6308 6326
intro 6327
+ 5 142
= 680 6329
imp 6330 89
all 6331
imp 6332 89
imp 6333 136
imp 1826 6334
+ 5 379
= 184 6336
imp 6337 89
all 6338
imp 6339 89
imp 6340 123
imp 4999 6341
all 6342
spec 2245 17 2615
spec 6343 5 6344
spec 6335 1 6345
mp 1843 6346 2615
= 128 2237
imp 6348 89
all 6349
imp 6350 89
imp 650 4545
imp 5252 6352
= 577 17
imp 6354 89
all 6355
imp 6356 89
imp 123 5081
imp 6357 6358
all 6359
spec 140 6 2615
spec 6360 17 6361
spec 6353 42 6362
mp 812 6363 2615
spec 6349 1 2615
+ 1 127
= 128 6366
spec 15 17 2615
spec 6367 1 6368
mp 4388 6365 6369
intro 6370
mp 6351 6364 6371
mp 2241 6347 6372
mp 123 3905 6373
= 7 2192
imp 6375 89
all 6376
imp 6377 89
= 184 6329
imp 6379 89
all 6380
imp 6381 89
imp 6382 123
imp 1819 6383
spec 6343 1 6344
spec 6384 5 6385
+ 142 1802
= 5146 6387
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 1826 6394
= 6016 4983
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 4999 6402
all 6403
spec 1855 17 2615
spec 6404 5 6405
spec 6395 1 6406
mp 1843 6407 2615
mp 1852 6386 6408
= 128 2192
imp 6410 89
all 6411
imp 6412 89
imp 650 201
imp 4948 6414
+ 5 17
imp 123 4545
imp 4944 6417
all 6418
spec 140 208 2615
spec 6419 17 6420
spec 6415 6416 6421
mp 438 6422 2615
= 18 6416
spec 6411 5 2615
spec 6367 5 6368
mp 6424 6425 6426
intro 6427
mp 6413 6423 6428
mp 6378 6409 6429
mp 219 6374 6430
intro 6431
intro 6432
intro 6433
gen 6434
gen 6435
gen 6436
mp 2252 6328 6437
intro 6438
= 184 17
imp 6440 89
all 6441
imp 6442 89
spec 196 5 2615
+ 2237 1
= 6445 17
imp 6446 89
all 6447
imp 6448 89
= 680 2190
imp 6450 89
all 6451
imp 6452 89
+ 2190 1
= 6454 5
imp 6455 89
all 6456
imp 6457 89
imp 6458 4545
imp 6453 6459
spec 6360 42 6361
spec 6460 5 6461
mp 2241 6462 2615
imp 201 6458
imp 1819 6464
+ 17 379
+ 6466 1
= 6467 5
imp 6468 89
all 6469
imp 6470 89
imp 201 6471
imp 4999 6472
all 6473
spec 2235 17 2615
spec 6474 1 6475
spec 6465 5 6476
mp 1852 6477 6408
imp 287 438
spec 574 5 2615
spec 6479 1 6480
mp 215 6481 2615
mp 394 6478 6482
mp 6449 6463 6483
mp 6443 6444 6484
intro 6485
dne 6486
intro 6487
intro 6488
gen 6489
gen 6490
gen 6491
mp 2246 6439 6492
intro 6493
= 25 183
imp 6495 89
all 6496
imp 6497 89
= 128 298
imp 6499 89
all 6500
imp 6501 89
imp 4545 136
imp 6502 6503
= 143 17
imp 6505 89
all 6506
imp 6507 89
imp 123 650
imp 6508 6509
all 6510
spec 140 5 2615
spec 6511 6 6512
spec 6504 1 6513
spec 117 5 2615
mp 6498 6514 6515
mp 201 6516 2615
+ 127 142
+ 6518 1
= 6519 17
imp 6520 89
all 6521
imp 6522 89
= 174 17
imp 6524 89
all 6525
imp 6526 89
= 6519 150
imp 6528 89
all 6529
imp 6530 89
+ 142 379
+ 6532 1
= 6533 148
imp 6534 89
all 6535
imp 6536 89
= 149 5
imp 6538 89
all 6539
imp 6540 89
= 6533 5
imp 6542 89
all 6543
imp 6544 89
imp 6541 6545
imp 6537 6546
+ 379 527
+ 6548 1
= 6549 17
imp 6550 89
all 6551
imp 6552 89
= 6549 5
imp 6554 89
all 6555
imp 6556 89
imp 123 6557
imp 6553 6558
all 6559
spec 140 2192 2615
spec 6560 25 6561
spec 6547 5 6562
= 128 127
imp 6564 89
all 6565
imp 6566 89
= 143 142
imp 6568 89
all 6569
imp 6570 89
= 2933 5
imp 6572 89
all 6573
imp 6574 89
+ 142 5
= 6533 6576
imp 6577 89
all 6578
imp 6579 89
imp 6575 6580
imp 6571 6581
= 2933 379
imp 6583 89
all 6584
imp 6585 89
+ 379 17
+ 6587 1
= 6588 490
imp 6589 89
all 6590
imp 6591 89
imp 123 6592
imp 6586 6593
all 6594
= 2938 127
imp 6596 89
all 6597
imp 6598 89
+ 527 17
+ 6600 1
= 6601 150
imp 6602 89
all 6603
imp 6604 89
imp 123 6605
imp 6599 6606
all 6607
all 6608
spec 159 17 2615
spec 6609 17 6610
spec 6595 127 6611
spec 6582 1 6612
spec 107 17 2615
mp 6567 6613 6614
= 1802 5
imp 6616 89
all 6617
imp 6618 89
imp 207 6575
imp 6619 6620
spec 1556 127 2615
spec 6621 1 6622
+ 148 1802
= 1801 6624
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6631 5451
imp 5451 6631
imp 6633 89
imp 6632 6634
+ 6587 2310
= 2309 6636
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 6643 6619
imp 6619 6643
imp 6645 89
imp 6644 6646
imp 6647 89
+ 1893 5361
= 6024 6649
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
= 2310 5
imp 6657 89
all 6658
imp 6659 89
imp 6656 6660
imp 6660 6656
imp 6662 89
imp 6661 6663
imp 6664 89
all 6665
spec 2225 127 2615
spec 6666 17 6667
spec 6648 1 6668
mp 6632 2615 2615
intro 6670
intro 6671
mp 6635 6669 6672
intro 6673
dne 6674
= 1 150
refl 25
law 6677
subst 6676 25 5 2615 6678
subst 5871 5 25 6679 2615
mp 6631 6675 6680
mp 5451 6623 6681
mp 207 6682 2615
mp 650 6615 6683
mp 6531 6563 6684
= 150 1
imp 6686 6541
spec 125 25 2615
spec 6687 5 6688
mp 120 6689 2615
mp 6527 6685 6690
intro 6691
= 127 1
imp 6693 89
imp 5081 6694
spec 204 17 2615
spec 6695 5 6696
mp 4944 6697 2615
= 6258 1
= 6258 128
refl 4396
law 6701
subst 6700 0 1 3941 6702
subst 6699 25 5 2615 6703
= 1 6258
subst 6705 4396 17 6250 6702
subst 6693 4396 5 6704 6706
mp 37 6698 6707
intro 6708
mp 207 6692 6709
mp 6523 2615 6710
intro 6711
gen 6712
mp 122 6517 6713
intro 6714
dne 6715
intro 6716
intro 6717
gen 6718
gen 6719
gen 6720
mp 2236 6494 6721
intro 6722
imp 5458 5451
spec 1798 17 2615
spec 6724 1 6725
+ 1893 1833
+ 6258 1835
= 6727 6728
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
+ 2192 1800
+ 4396 1802
= 6736 6737
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
= 1811 5266
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6744 6751
+ 2190 2308
+ 2192 2310
= 6753 6754
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6761 4990
all 6762
+ 2190 5359
+ 2192 5361
= 6764 6765
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
= 5833 6032
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 6772 6779
all 6780
all 6781
spec 2204 17 2615
spec 6782 1 6783
spec 6763 0 6784
spec 6752 5 6785
+ 142 127
+ 6787 1800
= 6788 1812
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
= 1 4396
refl 4394
law 6797
subst 6796 4394 5 4400 6798
refl 8
law 6800
spec 6395 8 6406
mp 2218 6802 2615
subst 6394 8 8 6801 6803
subst 6795 5 4394 6799 6804
mp 6735 6786 6805
mp 5134 6726 6806
intro 6807
mp 2219 2615 6808
= 6727 1845
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
+ 6787 1802
= 5146 6817
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 6795 6824
spec 6404 8 6405
spec 6825 5 6826
+ 142 0
+ 6828 1802
= 5146 6829
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6751 6744
imp 4990 6761
all 6838
imp 6779 6772
all 6840
all 6841
spec 2209 17 2615
spec 6842 1 6843
spec 6839 0 6844
spec 6837 5 6845
spec 5459 1 5460
mp 1777 6847 2615
mp 5134 6846 6848
subst 6836 8 8 6801 6849
subst 6795 4394 5 4400 6850
mp 6816 6827 6851
intro 6852
mp 2220 6809 6853
intro 6854
gen 6855
gen 6856
gen 6857
mp 2226 6723 6858
intro 6859
+ 127 379
+ 6861 2308
+ 6518 2310
= 6862 6863
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
+ 142 527
+ 6871 5359
+ 6532 5361
= 6872 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
* 527 17
+ 6861 6881
= 6882 6863
imp 6883 89
all 6884
imp 6885 89
spec 6878 5 2615
spec 6884 1 2615
= 6882 1
+ 17 1801
+ 379 6881
+ 127 6891
= 6892 1
+ 17 1803
+ 127 4982
= 6895 1
* 1 379
+ 6897 2192
+ 6518 2308
= 1 6899
= 6899 1
+ 2192 6897
+ 6518 909
= 6903 1
+ 6897 127
+ 17 6905
+ 909 1
+ 127 6907
+ 909 128
= 6908 6909
+ 142 8
+ 5 143
= 6911 6912
all 6913
spec 34 17 2615
spec 6914 6897 6915
spec 6910 127 6916
+ 127 6897
+ 17 6918
+ 142 909
+ 127 6920
= 6921 128
+ 1 142
= 143 6923
spec 15 127 2615
spec 6924 6897 6925
refl 6919
law 6927
subst 6922 6918 6905 6926 6928
+ 127 143
= 6519 6930
+ 6576 1
= 6932 6911
all 6933
spec 23 17 2615
spec 6934 127 6935
spec 6931 6897 6936
subst 6904 6919 6906 6929 6937
subst 6904 6906 6898 6917 6938
= 6899 6519
* 1 527
= 2310 6941
spec 66 379 2615
spec 6942 1 6943
refl 2193
law 6945
subst 6940 1802 6897 6944 6946
subst 6901 6902 6898 6939 6947
subst 6900 2193 6898 6948 6946
= 6895 128
= 4982 1
= 4982 143
refl 1803
law 6953
subst 6952 1802 6897 6944 6954
subst 6951 6918 6905 6926 6955
refl 6894
law 6957
subst 6950 1803 6905 6956 6958
subst 6896 6906 6898 6917 6959
subst 6896 6898 2193 6949 6960
= 6892 128
refl 6890
law 6963
subst 6962 1801 1803 2615 6964
subst 6893 6894 2193 6961 6965
+ 753 2190
= 1 6892
+ 753 142
+ 17 6969
* 17 527
+ 6971 1
+ 127 6972
+ 6971 128
= 6973 6974
spec 6914 753 6915
spec 6975 142 6976
= 6891 1
+ 142 753
+ 1 379
= 2933 6980
spec 15 142 2615
spec 6981 753 6982
= 6891 2933
spec 6942 5 6943
refl 1801
law 6986
subst 6984 1800 753 6985 6987
subst 6978 6979 6969 6983 6988
subst 6962 1801 6969 6989 6964
subst 6893 6970 6967 6977 6990
subst 6968 6890 6967 6991 6964
+ 2190 753
+ 6861 6971
= 6994 1
+ 17 6979
+ 379 6971
+ 127 6997
= 6998 128
refl 6996
law 7000
subst 6999 6979 6969 6983 7001
+ 6861 1
+ 127 2933
= 7003 7004
spec 6934 142 6935
spec 7005 753 7006
subst 6995 6996 6970 7002 7007
subst 6995 6970 6967 6977 7008
= 6882 7003
refl 2191
law 7011
subst 7010 1800 753 6985 7012
subst 6889 6993 6967 7009 7013
subst 6889 6967 6890 6992 7014
subst 6889 6890 2193 6966 7015
mp 2194 6888 7016
intro 7017
mp 6886 6887 7018
intro 7019
mp 6880 2615 7020
intro 7021
gen 7022
mp 1806 2615 7023
intro 7024
dne 7025
mp 6870 2615 7026
intro 7027
gen 7028
mp 1809 2615 7029
intro 7030
dne 7031
intro 7032
gen 7033
gen 7034
gen 7035
gen 7036
mp 2210 6860 7037
intro 7038
= 6891 2311
imp 7040 89
all 7041
imp 7042 89
spec 5981 5 2615
spec 7041 1 2615
= 6890 6894
+ 1 6891
+ 1 4982
= 7047 7048
= 6891 4982
imp 7049 7050
* 534 127
+ 527 7052
+ 1 7053
= 7054 13
= 7053 5
imp 7055 7056
all 7057
spec 46 1801 2615
spec 7058 1803 7059
spec 7051 17 7060
= 1 6895
subst 7062 6894 6898 6960 6958
subst 6901 6898 6894 7063 6948
subst 6889 2193 6894 7064 2615
= 1 6882
subst 7066 2191 6967 7014 7012
subst 6893 6967 2191 7067 6991
subst 6893 2191 6894 7065 7068
mp 7046 7061 7069
mp 1804 7045 7070
intro 7071
mp 7043 7044 7072
intro 7073
mp 5983 2615 7074
intro 7075
gen 7076
mp 2196 2615 7077
intro 7078
dne 7079
mp 2318 2615 7080
intro 7081
gen 7082
mp 2199 2615 7083
intro 7084
dne 7085
intro 7086
gen 7087
gen 7088
gen 7089
gen 7090
mp 2205 7039 7091
intro 7092
+ 163 1
= 7094 142
imp 7095 89
imp 2025 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 508 7101
imp 7102 89
imp 5199 7103
imp 7104 89
imp 7105 89
all 7106
imp 4109 89
imp 438 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 240 7113
imp 7114 89
imp 2043 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
spec 2051 17 2615
spec 7120 5 7121
= 1834 5159
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
spec 7127 1 2615
+ 127 5539
= 6310 7131
spec 2180 0 2615
= 1788 1
+ 163 17
= 7135 1
* 127 0
+ 142 7137
= 1 7138
= 7138 1
= 7138 143
mul0 17
law 7142
refl 7131
law 7144
subst 7141 5539 0 7143 7145
subst 7140 6258 127 6260 7146
subst 7139 7131 127 7147 7145
= 162 379
imp 7149 89
imp 2147 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
imp 374 7155
imp 7156 89
imp 5507 7157
imp 7158 89
imp 5218 4069
= 5220 379
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 2025 7165
imp 7166 89
imp 374 7167
imp 7168 89
imp 7160 7169
imp 7170 89
imp 7171 7095
imp 7159 7172
imp 2280 2020
+ 5589 1
= 7175 527
imp 7176 89
imp 5346 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 1622 7182
imp 7183 89
imp 7174 7184
imp 7185 89
imp 2280 2967
= 2296 527
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
imp 2147 7192
imp 7193 89
imp 1622 7194
imp 7195 89
imp 7187 7196
imp 7197 89
imp 7198 2149
imp 7186 7199
all 7200
= 2026 534
imp 7202 89
imp 2025 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 508 7208
imp 7209 89
imp 2021 7210
imp 7211 89
= 1 527
imp 2019 7213
= 2055 534
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 438 7219
imp 7220 89
imp 508 7221
imp 7222 89
imp 7214 7223
imp 7224 89
= 2005 527
imp 7225 7226
imp 7212 7227
all 7228
all 7229
spec 2176 127 2615
spec 7230 17 7231
spec 7201 1 7232
spec 7173 5 7233
mp 7105 7234 2615
mp 2343 7235 2615
subst 7136 127 7131 7148 7236
+ 1396 5
= 1 7135
= 7135 42
spec 3866 1 3867
refl 2074
law 7242
subst 7240 70 1396 7241 7243
subst 7239 2074 7238 7244 7243
+ 5 1396
spec 4388 1396 4389
= 1788 25
refl 6310
law 7249
subst 7248 70 1396 7241 7250
subst 7134 7246 7238 7247 7251
subst 7134 7238 2074 7245 7252
subst 7134 2074 7131 7237 7253
mp 7132 7133 7254
intro 7255
mp 2182 7130 7256
intro 7257
mp 7129 2615 7258
intro 7259
gen 7260
mp 7107 7122 7261
intro 7262
dne 7263
intro 7264
gen 7265
gen 7266
gen 7267
mp 2189 7093 7268
intro 7269
imp 5218 2019
+ 2138 1
= 7272 379
imp 7273 89
imp 2147 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
imp 374 7279
imp 7280 89
imp 7271 7281
imp 7282 89
imp 7171 2030
imp 7283 7284
imp 374 7285
imp 7198 2152
imp 7186 7287
imp 1622 7288
all 7289
imp 7226 89
imp 438 7291
imp 7292 89
imp 7225 7293
imp 7212 7294
imp 508 7295
all 7296
all 7297
spec 2170 127 2615
spec 7298 17 7299
spec 7290 5 7300
spec 7286 1 7301
mp 508 7302 5798
mp 2037 7303 2615
mp 2066 7304 2615
mp 2006 2615 2615
intro 7306
intro 7307
mp 2008 7305 7308
intro 7309
dne 7310
mp 2006 2615 7311
intro 7312
= 460 1
spec 3 1 2615
= 460 13
= 363 1
= 363 1396
subst 7318 17 0 2615 3870
subst 7317 2263 0 6262 7319
refl 2005
law 7321
subst 7316 69 0 7320 7322
subst 7314 2 1 7315 7323
subst 7314 1 127 5809 7324
mp 2006 2615 7325
intro 7326
mp 5565 7313 7327
intro 7328
dne 7329
intro 7330
intro 7331
gen 7332
gen 7333
gen 7334
gen 7335
mp 2177 7270 7336
intro 7337
mp 2034 2615 2615
intro 7339
intro 7340
mp 2036 2615 7341
intro 7342
dne 7343
mp 508 7344 2615
= 460 142
imp 7346 89
imp 4948 7347
imp 7348 89
* 379 142
+ 7350 1
= 7351 527
imp 7352 89
imp 5346 7353
imp 7354 89
= 5 17
imp 7356 89
imp 6693 7357
= 3855 379
imp 7359 89
imp 526 7360
imp 7361 89
+ 7350 17
= 7363 527
imp 7364 89
imp 5845 7365
imp 7366 89
imp 5599 5643
imp 7367 7368
= 577 534
imp 7370 89
all 7371
imp 7372 89
* 527 379
+ 7374 127
= 7375 534
imp 7376 89
imp 7373 7377
imp 7378 89
= 379 5
imp 7380 6694
imp 7381 89
imp 5616 7382
imp 7379 7383
all 7384
* 534 527
+ 7386 17
= 7387 705
imp 7388 89
imp 5625 7389
imp 7390 89
= 527 5
imp 7392 2154
imp 7393 89
imp 5640 7394
imp 7391 7395
all 7396
all 7397
spec 5671 127 5687
spec 7398 5 7399
spec 7385 1 7400
spec 7369 17 7401
mp 7362 7402 2615
mp 5577 7403 2615
mp 7356 2615 2615
intro 7405
intro 7406
mp 7358 7404 7407
intro 7408
dne 7409
subst 7355 5 17 7410 2615
intro 7411
mp 5577 7412 5703
mp 2143 2615 7413
intro 7414
gen 7415
mp 5570 2615 7416
intro 7417
dne 7418
intro 7419
mp 5571 7420 5717
intro 7421
mp 4948 7422 5725
intro 7423
mp 374 5738 2615
mp 5574 7424 7425
intro 7426
mp 2027 2615 2615
intro 7428
intro 7429
mp 2029 2615 7430
intro 7431
dne 7432
mp 2027 7427 7433
intro 7434
mp 2025 2615 2615
intro 7436
intro 7437
mp 2029 2615 7438
intro 7439
dne 7440
mp 2025 7435 7441
intro 7442
mp 2030 7443 2615
mp 7349 2615 7444
intro 7445
gen 7446
mp 2032 7345 7447
intro 7448
dne 7449
intro 7450
intro 7451
intro 7452
gen 7453
gen 7454
gen 7455
gen 7456
mp 2171 7338 7457
intro 7458
all 2540
spec 352 142 2615
spec 5083 142 5088
mp 5073 7462 5098
intro 5701
intro 7464
mp 2142 2615 7465
intro 7466
dne 7467
mp 2137 7463 7468
mp 1622 7461 7469
= 142 17
imp 2153 89
imp 7471 7472
imp 7473 89
= 577 6
imp 7475 89
all 7476
imp 7477 89
* 208 142
+ 7479 127
= 7480 527
imp 7481 89
imp 7478 7482
imp 7483 89
* 208 17
+ 7485 5
= 7486 527
imp 7487 89
imp 188 7488
imp 7489 89
= 128 379
imp 7491 89
all 7492
imp 7493 89
= 2933 127
imp 7495 89
all 7496
imp 7497 89
= 8 527
imp 7499 89
all 7500
imp 7501 89
imp 7502 2943
imp 2942 7503
spec 229 142 2615
spec 7504 17 7505
= 680 183
imp 7507 89
all 7508
imp 7509 89
* 6 127
+ 7511 17
= 7512 534
+ 58 142
= 7514 534
imp 7515 378
imp 7513 7516
imp 7510 7517
= 577 298
imp 7519 89
all 7520
imp 7521 89
* 183 5
+ 7523 127
= 7524 705
* 183 1
+ 7526 379
= 7527 705
imp 7528 219
imp 7525 7529
imp 7522 7530
all 7531
= 1700 576
imp 7533 89
all 7534
imp 7535 89
+ 3431 142
= 7537 795
= 602 795
imp 7539 219
imp 7538 7540
imp 7536 7541
all 7542
all 7543
= 584 1277
= 587 1277
imp 7546 219
imp 7545 7547
imp 582 7548
all 7549
all 7550
all 7551
= 584 1477
= 587 1477
imp 7554 219
imp 7553 7555
imp 582 7556
all 7557
all 7558
all 7559
all 7560
spec 596 527 2615
spec 7561 1 7562
spec 7552 5 7563
spec 7544 127 7564
spec 7532 17 7565
spec 7518 142 7566
mp 188 7567 2615
mp 7487 7568 2615
mp 7481 7569 2615
mp 7498 7506 7570
= 1700 183
imp 7572 89
all 7573
imp 7574 89
* 6 379
+ 7576 142
= 7577 534
+ 58 17
= 7579 534
imp 7580 7502
imp 7578 7581
imp 7575 7582
= 1923 298
imp 7584 89
all 7585
imp 7586 89
+ 7523 379
= 7588 705
+ 7526 127
= 7590 705
imp 7591 219
imp 7589 7592
imp 7587 7593
all 7594
= 2735 576
imp 7596 89
all 7597
imp 7598 89
+ 3431 527
= 7600 795
imp 7601 7540
imp 7599 7602
all 7603
all 7604
spec 7552 127 7563
spec 7605 5 7606
spec 7595 142 7607
spec 7583 17 7608
mp 7478 7609 2615
mp 7481 7610 2615
mp 7487 7611 2615
mp 7494 7571 7612
mp 7471 2615 7613
+ 7479 5
= 7480 7615
= 6923 42
imp 7617 7471
= 6980 13
imp 7619 7380
all 7620
spec 46 127 2615
spec 7621 5 7622
spec 7618 7479 7623
= 7577 1
= 534 1
= 7512 7579
subst 2967 142 17 7613 2969
refl 7486
law 7629
subst 7627 17 142 7628 7630
= 1 7512
subst 7632 7486 527 2615 7630
subst 7626 7486 7615 7631 7633
subst 7625 527 7615 7634 2615
mp 7616 7624 7635
mp 2153 7614 7636
intro 7637
intro 7638
mp 7487 2615 2615
intro 7640
intro 7641
mp 7489 2615 7642
intro 7643
dne 7644
mp 7487 7639 7645
intro 7646
mp 188 2615 2615
intro 7648
intro 7649
mp 7489 2615 7650
intro 7651
dne 7652
mp 188 7647 7653
intro 7654
+ 1030 17
= 7656 534
imp 7657 89
imp 4545 7658
imp 7659 89
subst 7660 379 208 2615 2615
mp 7490 7655 7661
intro 7662
mp 7481 2615 2615
intro 7664
intro 7665
mp 7483 2615 7666
intro 7667
dne 7668
mp 7481 7663 7669
intro 7670
mp 7478 2615 2615
intro 7672
intro 7673
mp 7483 2615 7674
intro 7675
dne 7676
mp 7478 7671 7677
intro 7678
= 1700 5
imp 7680 89
all 7681
imp 7682 89
+ 6897 142
= 7684 534
imp 7685 89
imp 7683 7686
imp 7687 89
subst 7688 379 208 2615 2615
mp 7484 7679 7689
mp 7474 2615 7690
intro 7691
gen 7692
mp 7460 7470 7693
intro 7694
dne 7695
intro 7696
intro 7697
gen 7698
gen 7699
gen 7700
gen 7701
gen 7702
gen 7703
mp 2164 7459 7704
intro 7705
spec 4708 1 2615
subst 2072 5 2119 2615 3192
subst 3501 2119 5 7708 3552
mp 2124 7707 7709
intro 7710
mp 4710 2615 7711
intro 7712
gen 7713
mp 2122 2615 7714
intro 7715
dne 7716
intro 7717
mp 2128 2615 7718
spec 4165 1 2615
subst 4655 2102 5 2615 3550
subst 1747 2102 2119 3552 7721
mp 2120 7720 7722
intro 7723
mp 4167 2615 7724
intro 7725
gen 7726
mp 2126 2615 7727
intro 7728
dne 7729
intro 7730
mp 2129 7719 7731
intro 7732
gen 7733
mp 2133 7706 7734
intro 7735
= 8 51
imp 7737 89
all 7738
imp 7739 89
spec 229 1 2615
spec 228 51 7741
spec 267 1 2615
spec 266 51 7743
mp 2111 2615 2615
intro 7745
intro 7746
mp 2113 2615 7747
intro 7748
dne 7749
mp 2097 7750 3337
mp 2101 2615 2615
intro 7752
intro 7753
mp 2109 7751 7754
intro 7755
dne 7756
mp 2101 7744 7757
mp 7740 7742 7758
spec 5746 1 5747
spec 112 1 2615
mp 112 7760 7761
subst 206 0 1 2615 5531
mp 206 2615 7763
intro 7764
mp 4776 7762 7765
mp 244 7759 7766
intro 7767
intro 7768
gen 7769
gen 7770
mp 2118 7736 7771
intro 7772
= 2005 142
imp 7774 89
imp 438 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
imp 244 7783
spec 2017 5 2615
spec 7784 1 7785
mp 244 7786 7766
imp 2066 89
all 7788
imp 7789 89
imp 7171 89
all 7791
imp 7792 89
spec 7791 1 2615
imp 2030 7171
imp 2152 7198
all 7796
imp 7293 7225
all 7798
all 7799
spec 2070 127 2615
spec 7800 17 7801
spec 7797 5 7802
spec 7795 1 7803
mp 2009 7804 2615
mp 2066 7794 7805
intro 7806
mp 7793 2615 7807
intro 7808
gen 7809
mp 2011 2615 7810
intro 7811
dne 7812
mp 7790 2615 7813
intro 7814
gen 7815
mp 2014 7787 7816
intro 7817
dne 7818
mp 2088 2615 7819
intro 7820
= 5 5
imp 206 7822
+ 59 17
= 7824 17
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
imp 201 7829
imp 7830 89
imp 244 7831
imp 7832 89
imp 7823 7833
imp 7834 89
spec 2086 5 2615
intro 3192
mp 7823 2615 7837
spec 4777 1 4778
mp 244 7839 2615
mp 4775 7840 3941
intro 7841
dne 7842
intro 7843
mp 7832 7838 7844
intro 7845
mp 7835 7836 7846
intro 7847
mp 2088 2615 7848
intro 7849
mp 207 7821 7850
intro 7851
dne 7852
gen 7853
gen 7854
mp 2090 7773 7855
intro 7856
spec 4777 17 4778
= 231 183
imp 7859 89
all 7860
imp 7861 89
imp 201 244
imp 7862 7863
spec 5086 208 5087
spec 7864 17 7865
spec 5094 1 5095
mp 112 7867 7761
mp 235 7866 7868
mp 438 2615 2615
intro 7870
intro 7871
mp 2008 2615 7872
intro 7873
dne 7874
mp 438 7869 7875
mp 508 7858 7876
refl 17
law 7878
subst 2053 17 0 2615 7879
mp 5791 7877 7880
intro 7881
dne 7882
intro 7883
mp 2054 2615 7884
mp 438 2615 7875
spec 2057 5 2615
mp 2008 2615 7308
intro 7888
dne 7889
mp 2006 7887 7890
intro 7891
mp 2059 7886 7892
intro 7893
intro 7894
mp 2063 7885 7895
intro 7896
intro 7897
gen 7898
gen 7899
gen 7900
gen 7901
mp 2071 7857 7902
intro 7903
imp 7107 89
imp 2152 89
all 7906
imp 7907 89
imp 374 7908
imp 7909 89
imp 5219 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
spec 7913 5 2615
imp 2030 7283
imp 2152 7186
all 7918
imp 7293 7212
all 7920
all 7921
spec 2041 127 2615
spec 7922 17 7923
spec 7919 5 7924
spec 7917 1 7925
mp 2009 7926 2615
mp 2037 7916 7927
intro 7928
mp 7915 2615 7929
intro 7930
gen 7931
mp 2011 2615 7932
intro 7933
dne 7934
mp 7905 2615 7935
intro 7936
gen 7937
mp 2014 7787 7938
intro 7939
dne 7940
mp 2050 2615 7941
intro 7942
imp 206 5480
+ 5535 1
= 7945 17
imp 7946 89
imp 394 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
imp 244 7952
imp 7953 89
imp 7944 7954
imp 7955 89
spec 2048 0 2615
mp 7944 2615 5532
mp 7953 7958 7844
intro 7959
mp 7956 7957 7960
intro 7961
mp 2050 2615 7962
intro 7963
mp 207 7943 7964
intro 7965
dne 7966
gen 7967
gen 7968
mp 2052 7904 7969
intro 7970
mp 2021 2615 7884
spec 2031 1 2615
mp 2009 7973 2615
intro 7974
intro 7975
mp 2034 7972 7976
intro 7977
intro 7978
gen 7979
gen 7980
gen 7981
gen 7982
mp 2042 7971 7983
intro 7984
spec 352 1 2615
mp 244 7986 2615
imp 7101 89
all 7988
imp 7989 89
imp 7113 89
all 7991
imp 7992 89
subst 2072 5 208 2615 3192
= 7 183
imp 7995 89
all 7996
imp 7997 89
+ 7526 5
= 7999 142
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
imp 7998 8004
imp 8005 89
imp 8006 89
all 8007
spec 315 1 2615
spec 314 17 8009
= 7 576
imp 8011 89
all 8012
imp 8013 89
+ 3431 1
= 8015 379
imp 8016 89
imp 8014 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
= 7 578
imp 8026 89
all 8027
imp 8028 89
+ 583 1
= 8030 527
imp 8031 89
imp 8029 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
spec 8038 1 2615
imp 601 8001
imp 8042 89
spec 8020 5 2615
mp 601 2615 2615
mp 8000 8045 2615
intro 8046
mp 8043 8044 8047
intro 8048
mp 8022 8041 8049
intro 8050
mp 8040 2615 8051
intro 8052
gen 8053
mp 8002 2615 8054
intro 8055
dne 8056
intro 8057
mp 8003 2615 2615
intro 8059
intro 8060
mp 8005 2615 8061
intro 8062
dne 8063
mp 8003 8058 8064
intro 8065
mp 7998 2615 2615
intro 8067
intro 8068
mp 8005 2615 8069
intro 8070
dne 8071
mp 7998 8066 8072
intro 8073
mp 8006 8074 2615
mp 8025 2615 8075
intro 8076
gen 8077
mp 8008 8010 8078
intro 8079
dne 8080
subst 7993 208 5 7994 8081
mp 7990 2615 8082
intro 8083
gen 8084
mp 211 7987 8085
intro 8086
dne 8087
intro 8088
gen 8089
gen 8090
mp 2018 7985 8091
intro 8092
imp 2683 2543
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
all 8099
imp 8100 89
= 127 741
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
imp 739 8106
imp 8107 89
= 379 333
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
imp 322 8113
imp 8114 89
= 527 1459
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
imp 1457 8120
imp 8121 89
imp 8122 89
imp 1447 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 8115 8128
imp 1561 8129
all 8130
all 8131
= 127 1705
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
imp 1704 8137
imp 8138 89
= 1835 379
imp 8140 89
all 8141
imp 8142 89
imp 8139 8143
imp 8132 8144
imp 8108 8145
imp 8101 8146
imp 2984 8147
imp 2775 2688
imp 8149 89
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
= 1923 1414
imp 8157 89
all 8158
imp 8159 89
+ 1419 527
= 17 8161
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
imp 8160 8166
imp 8167 89
= 1802 527
imp 8169 89
all 8170
imp 8171 89
imp 8168 8172
imp 2568 8173
imp 748 8174
imp 8156 8175
imp 3018 8176
all 8177
= 2735 1287
imp 8179 89
all 8180
imp 8181 89
+ 1292 534
= 17 8183
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
imp 8182 8188
imp 8189 89
= 253 534
imp 8191 89
all 8192
imp 8193 89
imp 8190 8194
imp 2554 8195
imp 748 8196
imp 2920 8197
imp 3054 8198
all 8199
all 8200
= 3061 795
imp 8202 89
all 8203
imp 8204 89
imp 1500 1974
imp 2699 8206
imp 748 8207
imp 3109 8208
imp 8205 8209
all 8210
all 8211
all 8212
+ 2656 1
= 8214 379
imp 8215 89
all 8216
imp 8217 89
v n17
= 184 8219
imp 8220 89
all 8221
imp 8222 89
imp 8223 1087
all 8224
all 8225
s 2831
* 8227 5
s 8228
= 577 8229
imp 8230 89
all 8231
imp 8232 89
* 1 8229
+ 8234 142
= 17 8235
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
imp 8233 8240
imp 8241 89
imp 8242 89
imp 8226 8243
imp 8244 89
imp 8245 89
imp 748 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8254 1317
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
imp 8262 1977
imp 8218 8263
all 8264
all 8265
all 8266
all 8267
spec 1984 379 2615
spec 8268 142 8269
spec 8213 127 8270
spec 8201 17 8271
spec 8178 5 8272
spec 8148 1 8273
mp 1927 8274 2615
mp 1970 8275 2615
mp 748 8276 2615
mp 1476 8277 2615
mp 1053 8278 2615
intro 8279
mp 1053 2615 2615
intro 8281
intro 8282
mp 1532 2615 8283
intro 8284
dne 8285
mp 1053 8280 8286
intro 8287
mp 1476 2615 2615
intro 8289
intro 8290
mp 1532 2615 8291
intro 8292
dne 8293
mp 1476 8288 8294
intro 8295
mp 1533 2615 2615
intro 8297
intro 8298
mp 1535 2615 8299
intro 8300
dne 8301
mp 1533 8296 8302
intro 8303
mp 748 2615 2615
intro 8305
intro 8306
mp 1535 2615 8307
intro 8308
dne 8309
mp 748 8304 8310
intro 8311
mp 1536 8312 2615
mp 1974 2615 8313
intro 8314
gen 8315
mp 1538 2615 8316
intro 8317
dne 8318
mp 2367 2615 8319
intro 8320
gen 8321
mp 1541 2615 8322
intro 8323
dne 8324
intro 8325
intro 8326
intro 8327
gen 8328
gen 8329
gen 8330
gen 8331
mp 2004 8093 8332
intro 8333
= 2818 17
imp 8335 89
all 8336
imp 8337 89
imp 8338 6619
imp 340 8339
all 8340
imp 7502 8341
all 8342
* 861 17
s 8344
= 7 8345
imp 8346 89
all 8347
imp 8348 89
* 1 8345
+ 8350 5
= 127 8351
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
imp 8349 8356
imp 8357 89
imp 2984 5451
imp 8358 8359
spec 8342 142 2615
spec 107 142 2615
mp 6586 8361 8362
spec 8360 127 8363
mp 1053 8364 2615
mp 1927 8365 2615
intro 8366
= 7 758
imp 8368 89
all 8369
imp 8370 89
+ 763 5
= 142 8372
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
imp 8371 8377
imp 8378 89
= 2818 183
imp 8380 89
all 8381
imp 8382 89
imp 8383 6619
imp 8379 8384
all 8385
imp 5346 8386
imp 8342 8387
all 8388
s 4344
= 7 8390
imp 8391 89
all 8392
imp 8393 89
* 1 8390
+ 8395 5
= 127 8396
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
imp 8394 8401
imp 8402 89
= 2735 0
imp 8404 89
all 8405
imp 8406 89
imp 8407 5451
imp 8403 8408
all 8409
imp 6092 8410
ind 8342
= 2735 534
imp 8413 89
all 8414
imp 8415 89
spec 196 527 2615
= 2 534
imp 8418 89
all 8419
imp 8420 89
= 2818 0
imp 8422 89
all 8423
imp 8424 89
= 2818 5
imp 8426 89
all 8427
imp 8428 89
imp 112 8429
imp 8425 8430
= 2908 17
imp 8432 89
all 8433
imp 8434 89
= 2908 5
imp 8436 89
all 8437
imp 8438 89
imp 123 8439
imp 8435 8440
all 8441
spec 140 861 2615
spec 8442 0 8443
spec 8431 527 8444
mp 8407 8445 2615
spec 112 527 2615
mp 8421 8446 8447
mp 8416 8417 8448
intro 8449
dne 8450
intro 8451
intro 8452
gen 8453
intro 8454
mp 8411 8412 8455
imp 639 89
all 8457
= 7 396
imp 8459 89
all 8460
imp 8461 89
* 1 396
+ 8463 5
= 527 8464
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
imp 8462 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
= 534 333
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
imp 322 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
all 8484
spec 350 127 2615
spec 8485 17 8486
spec 8474 5 8487
= 2310 17
imp 8489 89
all 8490
imp 8491 89
* 872 379
s 8493
= 1450 8494
imp 8495 89
all 8496
imp 8497 89
* 1 8494
+ 8499 1448
= 527 8500
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
imp 8498 8505
imp 8506 89
imp 8507 89
imp 1997 8508
imp 8509 89
imp 8510 89
all 8511
= 577 795
imp 8513 89
all 8514
imp 8515 89
* 576 379
s 8517
= 7 8518
imp 8519 89
all 8520
imp 8521 89
* 1 8518
+ 8523 5
= 527 8524
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
imp 8522 8529
imp 8530 89
* 1164 527
s 8532
= 1450 8533
imp 8534 89
all 8535
imp 8536 89
* 1 8533
+ 8538 1448
= 534 8539
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
imp 8537 8544
imp 8545 89
imp 8546 89
imp 3172 8547
imp 8548 89
imp 8549 89
all 8550
imp 8551 89
imp 8531 8552
imp 8516 8553
* 1451 534
s 8555
= 1450 8556
imp 8557 89
all 8558
imp 8559 89
* 1 8556
+ 8561 1448
= 705 8562
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
imp 8560 8567
imp 8568 89
imp 8569 89
imp 1447 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 543 8575
imp 1281 8576
all 8577
spec 8578 17 2615
spec 8554 1 8579
mp 5625 8580 2615
mp 639 8581 2615
= 5361 127
imp 8583 89
all 8584
imp 8585 89
= 795 127
imp 8587 89
= 5361 17
imp 8589 89
all 8590
= 184 8518
imp 8592 89
all 8593
imp 8594 89
+ 8523 17
= 527 8596
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
imp 8595 8601
imp 8602 89
* 578 527
s 8604
= 7 8605
imp 8606 89
all 8607
imp 8608 89
* 1 8605
+ 8610 5
= 534 8611
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
imp 8609 8616
imp 8617 89
= 5416 5
imp 8619 89
all 8620
imp 8621 89
imp 8218 8622
imp 8618 8623
= 143 795
imp 8625 89
all 8626
imp 8627 89
= 143 576
imp 8629 89
all 8630
imp 8631 89
= 2933 578
imp 8633 89
all 8634
imp 8635 89
imp 7683 6575
imp 8636 8637
= 2938 17
imp 8639 89
all 8640
imp 8641 89
imp 123 2942
imp 8642 8643
all 8644
spec 140 127 2615
spec 8645 298 8646
spec 8638 705 8647
spec 117 127 2615
mp 8632 8648 8649
mp 8516 8650 2615
mp 8628 2615 8651
spec 8624 5 8652
mp 8603 8653 2615
+ 1277 1
= 8655 142
imp 8656 89
all 8657
imp 8658 89
+ 1477 1
= 8660 5
imp 8661 89
all 8662
imp 8663 89
= 1277 1
imp 8665 89
= 8214 5
imp 8667 89
all 8668
imp 8669 89
imp 8666 8670
imp 8664 8671
spec 225 795 2615
spec 8672 127 8673
= 3061 576
imp 8675 89
all 8676
imp 8677 89
= 8214 6
imp 8679 89
all 8680
imp 8681 89
imp 8682 8664
spec 267 795 2615
spec 8683 127 8684
mp 8678 8685 2615
mp 8659 8674 8686
mp 8588 8687 2615
mp 3065 8654 8688
= 5416 142
imp 8690 89
all 8691
imp 8692 89
* 534 59
= 8694 127
spec 8691 59 2615
* 705 69
= 8697 1
* 5 5361
* 17 5414
= 8700 1
= 577 8533
imp 8702 89
all 8703
imp 8704 89
+ 8538 142
= 534 8706
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
imp 8705 8711
imp 8712 89
* 17 127
s 8714
+ 8715 1
= 8716 8533
imp 8717 89
all 8718
imp 8719 89
+ 8538 8714
= 534 8721
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
imp 8720 8726
imp 8727 89
* 127 142
s 8729
+ 8730 1
s 861
* 8732 534
s 8733
= 8731 8734
imp 8735 89
all 8736
imp 8737 89
* 1 8734
+ 8739 8729
= 705 8740
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
imp 8738 8745
imp 8746 89
= 7 8734
imp 8748 89
all 8749
imp 8750 89
+ 8739 5
= 705 8752
imp 8753 89
all 8754
imp 8755 89
imp 8756 89
imp 8751 8757
imp 8758 89
= 8714 1
imp 8759 8760
imp 8747 8761
s 1156
* 8763 705
s 8764
= 184 8765
imp 8766 89
all 8767
imp 8768 89
* 1 8765
+ 8770 17
= 795 8771
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 8769 8776
imp 8777 89
= 7 8765
imp 8779 89
all 8780
imp 8781 89
+ 8770 5
= 795 8783
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
imp 8782 8788
imp 8789 89
imp 8790 119
imp 8778 8791
all 8792
* 298 795
s 8794
= 184 8795
imp 8796 89
all 8797
imp 8798 89
* 1 8795
+ 8800 17
= 1277 8801
imp 8802 89
all 8803
imp 8804 89
imp 8805 89
imp 8799 8806
imp 8807 89
= 7 8795
imp 8809 89
all 8810
imp 8811 89
+ 8800 5
= 1277 8813
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
imp 8812 8818
imp 8819 89
imp 8820 119
imp 8808 8821
all 8822
all 8823
= 1477 477
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
imp 475 8829
imp 8830 89
= 1477 632
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
imp 631 8836
imp 8837 89
imp 8838 119
imp 8831 8839
all 8840
all 8841
all 8842
spec 645 527 2615
spec 8843 379 8844
spec 8824 576 8845
spec 8793 1448 8846
spec 8762 127 8847
mp 8728 8848 2615
mp 8713 8849 2615
= 8700 70
refl 8699
law 8852
subst 8851 5361 17 2615 8853
subst 8701 1448 127 8850 8854
* 1 830
= 1 8700
* 1 534
* 5 8858
* 17 984
= 8860 1
* 64 534
* 1448 1
* 5 70
= 8863 8864
spec 86 1 2615
spec 85 5 8866
spec 8865 534 8867
* 59 534
* 69 705
* 1 705
= 8870 8871
= 70 1396
spec 66 5 2615
spec 8873 1 8874
refl 8869
law 8876
subst 8872 59 64 8875 8877
= 1 8870
* 163 1
* 127 59
= 8880 8881
all 8882
spec 86 5 2615
spec 8883 1 8884
spec 84 534 8885
subst 8879 8869 8859 8886 8877
subst 8861 8869 8862 8878 8887
subst 8861 8862 8856 8868 8888
= 5416 8871
spec 66 534 2615
spec 8890 1 8891
subst 8851 5361 8858 8892 8853
subst 8701 8859 8856 8889 8893
subst 8857 8699 8856 8894 8853
* 534 64
* 705 1448
= 8897 1
* 1 5359
* 705 17
* 5 8900
= 8901 59
spec 8890 5 8891
refl 8899
law 8904
subst 8902 5359 830 8903 8905
* 8858 5
* 984 1
* 5 5416
= 8908 8909
spec 85 534 8866
spec 8910 5 8911
* 5361 5
* 5414 17
= 8914 1396
refl 8913
law 8916
subst 8915 5361 8858 8892 8917
= 1 8914
* 5414 1
* 705 59
= 8920 8921
* 5916 1
* 795 59
= 8923 8924
all 8925
spec 86 534 2615
spec 8926 1 8927
spec 8922 5 8928
subst 8919 8913 8896 8929 8917
subst 8898 8913 8907 8918 8930
subst 8898 8907 8899 8912 8931
subst 8898 8899 8856 8906 8932
= 8697 5416
refl 8694
law 8935
subst 8934 59 64 8875 8936
subst 8698 8896 8856 8933 8937
subst 8698 8856 8699 8895 8938
subst 8698 8699 127 8855 8939
mp 8695 8696 8940
intro 8941
mp 8693 2615 8942
intro 8943
gen 8944
mp 8591 8689 8945
intro 8946
dne 8947
mp 8586 2615 8948
intro 8949
= 2308 17
spec 8584 5 2615
* 534 17
= 8953 1
= 680 8494
imp 8955 89
all 8956
imp 8957 89
+ 8499 127
= 527 8959
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
imp 8958 8964
imp 8965 89
= 7 8533
imp 8967 89
all 8968
imp 8969 89
+ 8538 5
= 534 8971
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
imp 8970 8976
imp 8977 89
= 1448 1
imp 8978 8979
imp 8728 8980
= 184 8734
imp 8982 89
all 8983
imp 8984 89
+ 8739 17
= 705 8986
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
imp 8985 8991
imp 8992 89
imp 8759 119
imp 8993 8994
all 8995
* 298 705
s 8997
= 184 8998
imp 8999 89
all 9000
imp 9001 89
* 1 8998
+ 9003 17
= 795 9004
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
imp 9002 9009
imp 9010 89
= 7 8998
imp 9012 89
all 9013
imp 9014 89
+ 9003 5
= 795 9016
imp 9017 89
all 9018
imp 9019 89
imp 9020 89
imp 9015 9021
imp 9022 89
imp 9023 119
imp 9011 9024
all 9025
all 9026
= 1277 477
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
imp 475 9032
imp 9033 89
= 1277 632
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
imp 631 9039
imp 9040 89
imp 9041 119
imp 9034 9042
all 9043
all 9044
all 9045
spec 645 379 2615
spec 9046 142 9047
spec 9027 298 9048
spec 8996 64 9049
spec 8981 17 9050
mp 8507 9051 2615
mp 8966 9052 2615
= 8953 1396
= 705 208
imp 9055 89
imp 1128 9056
imp 9057 89
imp 9058 89
imp 1312 9059
imp 9060 89
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
all 9065
imp 9066 89
imp 1512 1366
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
imp 3172 119
imp 9075 9076
imp 1962 1366
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
imp 3182 119
imp 9085 9086
all 9087
spec 1921 127 2615
spec 9088 1 9089
spec 9077 527 9090
mp 1997 9091 2615
imp 3404 1054
imp 9093 89
imp 9094 89
imp 748 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
= 795 208
imp 9104 89
imp 1128 9105
imp 9106 89
imp 9107 89
imp 9103 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
subst 9116 795 127 2615 2615
mp 9067 9092 9117
subst 2092 1 527 9118 3932
refl 2308
law 9120
subst 9054 527 1 9119 9121
subst 8954 64 17 9053 9122
mp 8951 8952 9123
intro 9124
mp 8586 2615 9125
intro 9126
mp 8588 8950 9127
intro 9128
dne 9129
intro 9130
mp 8507 2615 2615
intro 9132
intro 9133
mp 8509 2615 9134
intro 9135
dne 9136
mp 8507 9131 9137
intro 9138
mp 1997 2615 2615
intro 9140
intro 9141
mp 8509 2615 9142
intro 9143
dne 9144
mp 1997 9139 9145
intro 9146
mp 8510 9147 2615
mp 8586 2615 9148
intro 9149
gen 9150
mp 8512 8582 9151
intro 9152
dne 9153
mp 8492 2615 9154
intro 9155
gen 9156
mp 8458 8488 9157
intro 9158
dne 9159
intro 9160
intro 9161
gen 9162
intro 9163
intro 9164
gen 9165
mp 8389 8456 9166
mp 8343 8367 9167
intro 9168
intro 9169
intro 9170
intro 9171
intro 9172
gen 9173
gen 9174
gen 9175
gen 9176
gen 9177
gen 9178
mp 1985 8334 9179
intro 9180
= 142 127
= 527 1
subst 2967 142 208 2615 2969
= 1700 681
imp 9185 89
all 9186
imp 9187 89
+ 686 379
= 17 9189
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
imp 9188 9194
imp 9195 89
imp 9196 89
imp 1117 9197
imp 9198 89
imp 9199 89
imp 748 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
all 9206
imp 9207 89
= 1923 1004
imp 9209 89
all 9210
imp 9211 89
+ 1009 527
= 17 9213
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
imp 9212 9218
imp 9219 89
imp 9220 89
imp 3404 9221
imp 9222 89
imp 9223 89
imp 748 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 3415 6693
imp 9232 9233
imp 1669 2512
imp 9235 89
imp 9236 89
imp 748 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
imp 9245 119
imp 1680 9246
all 9247
imp 3415 119
imp 9103 9249
all 9250
all 9251
spec 1070 732 2615
spec 9252 5 9253
spec 9248 17 9254
spec 9234 1 9255
= 1923 3432
imp 9257 89
all 9258
imp 9259 89
+ 3437 527
= 17 9261
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
imp 9260 9266
imp 9267 89
imp 9268 89
imp 3430 9269
imp 9270 89
imp 9271 89
imp 748 9272
imp 9273 89
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
= 1923 1487
imp 9281 89
all 9282
imp 9283 89
+ 1492 527
= 17 9285
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
imp 9284 9290
imp 9291 89
imp 9292 89
imp 1484 9293
imp 9294 89
imp 9295 89
imp 748 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
= 2735 1937
imp 9305 89
all 9306
imp 9307 89
+ 1942 534
= 17 9309
imp 9310 89
all 9311
imp 9312 89
imp 9313 89
imp 9308 9314
imp 9315 89
imp 9316 89
imp 1935 9317
imp 9318 89
imp 9319 89
imp 748 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
all 9326
imp 9327 89
imp 1935 2799
imp 9329 89
imp 9330 89
imp 748 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 9339 5600
imp 9328 9340
imp 2655 2890
imp 9342 89
imp 9343 89
imp 748 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
imp 9352 119
imp 2683 9353
all 9354
spec 9252 527 9253
spec 9355 127 9356
spec 9341 5 9357
mp 9304 9358 2615
mp 1512 9359 2615
subst 9280 127 5 9360 2615
mp 9208 9256 9361
mp 1128 9362 2615
subst 3616 17 1 9363 3618
subst 3465 208 142 9184 9364
subst 9183 183 142 9365 2615
intro 9366
mp 1313 2615 2615
intro 9368
intro 9369
mp 1315 2615 9370
intro 9371
dne 9372
mp 1313 9367 9373
intro 9374
mp 1315 2615 3635
intro 9376
dne 9377
mp 1128 9375 9378
intro 9379
mp 1316 2615 2615
intro 9381
intro 9382
mp 1513 2615 9383
intro 9384
dne 9385
mp 1316 9380 9386
intro 9387
mp 1512 2615 2615
intro 9389
intro 9390
mp 1513 2615 9391
intro 9392
dne 9393
mp 1512 9388 9394
intro 9395
mp 1514 9396 2615
mp 2537 2615 9397
intro 9398
gen 9399
mp 1516 2615 9400
intro 9401
dne 9402
mp 9182 2615 9403
intro 9404
gen 9405
mp 1519 2615 9406
intro 9407
dne 9408
intro 9409
mp 1362 2615 2615
intro 9411
intro 9412
mp 1364 2615 9413
intro 9414
dne 9415
mp 1362 9410 9416
intro 9417
mp 1364 2615 3635
intro 9419
dne 9420
mp 1128 9418 9421
intro 9422
mp 1365 2615 2615
intro 9424
intro 9425
mp 1910 2615 9426
intro 9427
dne 9428
mp 1365 9423 9429
intro 9430
mp 1439 2615 2615
intro 9432
intro 9433
mp 1910 2615 9434
intro 9435
dne 9436
mp 1439 9431 9437
intro 9438
mp 1911 9439 2615
mp 5575 2615 9440
intro 9441
gen 9442
mp 1913 2615 9443
intro 9444
dne 9445
mp 37 2615 9446
intro 9447
gen 9448
mp 1916 2615 9449
intro 9450
dne 9451
intro 9452
intro 9453
gen 9454
gen 9455
gen 9456
mp 1922 9181 9457
intro 9458
= 59 6787
imp 9460 89
all 9461
imp 9462 89
imp 9463 952
imp 383 9464
all 9465
imp 383 1758
all 9467
imp 9466 9468
imp 9468 9466
imp 9470 89
imp 9469 9471
imp 9472 89
= 6788 1803
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
+ 379 142
+ 9481 2308
= 9482 4992
imp 9483 89
all 9484
imp 9485 89
imp 9486 89
all 9487
imp 9488 89
= 59 9481
imp 9490 89
all 9491
imp 9492 89
imp 9493 952
imp 2727 9494
all 9495
imp 9496 3227
imp 3227 9496
imp 9498 89
imp 9497 9499
imp 9500 89
imp 9489 9501
imp 3043 1755
all 9503
imp 3045 9504
imp 9504 3045
imp 9506 89
imp 9505 9507
imp 9508 89
imp 6031 9509
all 9510
spec 1891 127 2615
spec 9511 18 9512
spec 9502 5 9513
= 6753 2311
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
+ 1833 17
* 142 0
+ 9522 9523
= 9524 1836
imp 9525 89
all 9526
imp 9527 89
+ 5589 127
+ 9529 1800
= 9530 1803
imp 9531 89
all 9532
imp 9533 89
imp 9534 89
spec 9535 0 2615
+ 2055 7137
+ 5 253
= 9537 9538
spec 9526 1 2615
= 9524 1
+ 1030 5
= 1 1844
= 1844 1
+ 5 1030
spec 4388 1030 4389
= 1844 25
* 1 142
= 1835 9548
spec 66 127 2615
spec 9549 1 9550
refl 9538
law 9552
subst 9547 253 1030 9551 9553
subst 9544 9545 9542 9546 9554
subst 9543 9538 9542 9555 9553
+ 9542 0
add0 9542
law 9558
+ 9542 7137
* 5 142
+ 9561 17
+ 9562 9523
+ 9562 1
= 9563 9564
mul0 127
law 9566
refl 9560
law 9568
subst 9565 7137 0 9567 9569
+ 1 9523
= 9524 9571
= 9522 42
refl 2055
law 9574
subst 9573 253 1030 9551 9575
refl 9537
law 9577
subst 9572 2055 9542 9576 9578
subst 9541 9560 9557 9570 9579
subst 9541 9557 9542 9559 9580
subst 9541 9542 9538 9556 9581
mp 9539 9540 9582
intro 9583
mp 9528 9536 9584
intro 9585
subst 9521 253 17 2615 9586
mp 9480 9514 9587
mp 9473 2615 9588
intro 9589
gen 9590
mp 256 2615 9591
intro 9592
dne 9593
intro 9594
gen 9595
gen 9596
gen 9597
mp 1909 9459 9598
intro 9599
spec 1761 17 3709
imp 2632 2636
imp 1826 9602
imp 431 2728
all 9604
imp 283 2728
all 9606
imp 9605 9607
imp 4999 9608
all 9609
spec 1878 17 2615
spec 9610 5 9611
spec 9603 1 9612
mp 1843 9613 2615
spec 2637 5 2638
mp 1881 9615 2615
mp 1872 9614 9616
mp 1874 9601 9617
intro 9618
mp 1884 2615 9619
imp 1883 1874
spec 1762 5 2615
spec 9621 17 9622
imp 431 2630
all 9624
imp 9625 2636
imp 1819 9626
spec 9610 1 9611
spec 9627 5 9628
mp 1852 9629 6408
spec 2637 1 2638
mp 1883 9631 2615
mp 1874 9630 9632
mp 1872 9623 9633
intro 9634
mp 1885 9620 9635
intro 9636
intro 9637
gen 9638
gen 9639
gen 9640
mp 1892 9600 9641
intro 9642
spec 2631 1 2615
= 2377 4827
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
spec 1798 1 2615
spec 1797 17 9652
= 5119 2253
imp 9654 89
all 9655
imp 9656 89
imp 9657 89
all 9658
imp 9659 89
= 4956 2253
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
imp 9660 9667
imp 4963 9668
= 4972 1845
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
all 9674
imp 9675 89
imp 1843 4979
imp 9676 9677
all 9678
spec 1831 1 2615
spec 1830 17 9680
spec 9679 5 9681
spec 9669 0 9682
+ 142 70
= 4826 9684
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
imp 9660 2185
spec 1855 1 2615
spec 1854 5 9693
spec 9692 17 9694
= 1811 6387
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
= 70 379
imp 9703 89
all 9704
imp 9705 89
imp 5006 9660
imp 9706 9707
= 253 527
imp 9709 89
all 9710
imp 9711 89
imp 6031 1843
imp 9712 9713
all 9714
spec 1865 1 2615
spec 1864 127 9716
spec 9715 5 9717
spec 9708 17 9718
mp 512 9719 2615
= 6016 5872
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 5871 9727
all 6040
spec 1855 127 2615
spec 9729 17 9730
spec 9728 5 9731
mp 1810 9732 2615
mp 9702 9720 9733
mp 9691 9695 9734
mp 2385 9683 9735
spec 1868 1 2615
spec 1867 5 9737
mp 283 9738 2615
mp 4834 9736 9739
mp 9651 9653 9740
mp 431 9644 9741
mp 512 9742 2615
intro 9743
intro 9744
gen 9745
intro 9746
intro 9747
gen 9748
gen 9749
gen 9750
mp 1879 9643 9751
intro 9752
= 1834 5127
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
+ 17 7137
= 9761 1789
imp 9762 89
all 9763
imp 9764 89
spec 9758 0 2615
= 6309 4827
spec 9763 1 2615
= 9761 1
= 163 1
+ 0 163
= 1 9771
= 9771 1
+ 0 1396
spec 3 1396 2615
= 9771 2
refl 4827
law 9777
subst 9776 70 1396 7241 9778
subst 9773 9774 1396 9775 9779
subst 9772 4827 1396 9780 9778
subst 9770 1396 4827 9781 7241
= 1 163
refl 70
law 9784
subst 9783 70 5 2615 9785
subst 1747 70 4827 9782 9786
= 9761 25
refl 6309
law 9789
subst 9788 5539 0 7143 9790
subst 9769 4394 5 4400 9791
subst 9769 5 4827 9787 9792
mp 9767 9768 9793
intro 9794
mp 9765 9766 9795
intro 9796
mp 9760 2615 9797
intro 9798
gen 9799
mp 1552 2615 9800
intro 9801
dne 9802
intro 9803
gen 9804
gen 9805
mp 1869 9753 9806
intro 9807
= 5984 5362
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
+ 527 5414
+ 379 5416
= 9816 9817
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
* 534 363
+ 379 9825
= 9826 5362
imp 9827 89
all 9828
imp 9829 89
spec 9822 69 2615
* 527 69
+ 142 9832
* 527 70
+ 127 9834
= 9833 9835
spec 9828 70 2615
= 9826 1
* 6881 5
+ 142 9839
* 7052 17
+ 379 9841
= 9842 1
* 6881 1
+ 127 9844
* 7052 5
+ 142 9846
= 9847 1
* 1 6971
+ 9849 127
* 534 163
+ 142 9851
= 1 9852
= 9852 1
+ 127 9849
spec 6924 9849 6925
= 9852 143
= 9851 1
* 527 1396
* 534 1192
= 9860 1
* 1 6881
* 5 7052
= 9863 59
= 5361 8858
spec 66 527 2615
spec 9865 17 9866
refl 9862
law 9868
subst 9864 6881 6971 9867 9869
* 6941 17
* 830 1
= 9872 8699
spec 85 527 8866
spec 9873 17 9874
* 2310 17
* 5359 127
= 9877 1030
spec 9865 1 9866
refl 9876
law 9880
subst 9878 2310 6941 9879 9881
= 1 9877
* 5359 1
= 9884 8694
all 8922
spec 86 527 2615
spec 9886 1 9887
spec 9885 17 9888
subst 9883 9876 9859 9889 9881
subst 9861 9876 9871 9882 9890
subst 9861 9871 9862 9875 9891
subst 9861 9862 9849 9870 9892
= 9851 5361
refl 9834
law 9895
subst 9894 70 1396 7241 9896
subst 9858 9859 9849 9893 9897
refl 9835
law 9899
subst 9857 9834 9849 9898 9900
subst 9854 9855 9850 9856 9901
subst 9853 9835 9850 9902 9900
= 9847 143
= 9846 1
* 6971 1
* 127 534
* 9907 5
= 9908 1
* 17 6941
* 127 830
= 9911 1
* 1396 527
* 1192 1
* 5 253
= 9914 9915
spec 85 17 8866
spec 9916 527 9917
* 70 527
* 163 534
= 9920 8858
refl 9919
law 9922
subst 9921 70 1396 7241 9923
= 1 9920
* 1833 1
* 142 59
= 9926 9927
all 9928
spec 86 17 2615
spec 9929 1 9930
spec 8882 527 9931
subst 9925 9919 9910 9932 9923
subst 9912 9919 9913 9924 9933
subst 9912 9913 9849 9918 9934
* 17 2310
* 127 5359
= 9937 253
refl 9936
law 9939
subst 9938 2310 6941 9879 9940
* 9907 1
* 127 5361
= 9942 9943
spec 9929 527 9930
spec 9944 1 9945
subst 9909 9936 9910 9941 9946
subst 9909 9910 9849 9935 9947
= 9846 64
refl 9844
law 9950
subst 9949 6881 6971 9867 9951
subst 9905 9906 9849 9948 9952
refl 9845
law 9954
subst 9904 9844 9849 9953 9955
subst 9848 9855 9850 9856 9956
subst 9848 9850 9835 9903 9957
+ 142 64
= 4982 9959
= 1 7052
refl 6881
law 9962
subst 9961 6881 379 2615 9963
subst 9960 379 6881 9964 6954
subst 6951 9845 9835 9958 9965
subst 6978 1803 9835 9966 2615
+ 379 1396
= 9842 9968
refl 9840
law 9970
subst 9969 6881 379 2615 9971
subst 9843 1801 9835 9967 9972
* 5 6971
+ 9974 142
= 1 9842
+ 142 9974
spec 6981 9974 6982
= 9842 2933
= 9841 1
* 6971 5
* 9907 17
= 9982 1
* 17 909
* 17 534
* 127 9985
= 9986 1
* 1448 527
* 8714 1
* 17 253
= 9989 9990
spec 8883 17 8884
spec 9991 527 9992
* 69 527
* 363 534
= 9995 8858
refl 9994
law 9997
subst 9996 69 1448 3868 9998
= 1 9995
* 363 1
* 127 70
= 10001 10002
spec 9929 5 9930
spec 10003 527 10004
subst 10000 9994 9984 10005 9998
subst 9987 9994 9988 9999 10006
subst 9987 9988 9974 9993 10007
* 17 2308
* 127 8953
= 10010 253
spec 9865 5 9866
refl 10009
law 10013
subst 10011 2308 909 10012 10014
spec 9944 5 9945
subst 9983 10009 9984 10015 10016
subst 9983 9984 9974 10008 10017
= 9841 1396
refl 9839
law 10020
subst 10019 6881 6971 9867 10021
subst 9980 9981 9974 10018 10022
subst 9979 9839 9974 10023 9971
subst 9843 9977 9975 9978 10024
subst 9976 9840 9975 10025 9971
= 9826 2933
= 9825 1
* 527 1448
* 534 8714
= 10030 1
* 5 6881
* 17 7052
= 10033 70
refl 10032
law 10035
subst 10034 6881 6971 9867 10036
* 909 17
* 9985 1
* 17 5361
= 10039 10040
spec 8883 527 8884
spec 10041 17 10042
* 2308 17
* 8953 127
= 10045 1030
refl 10044
law 10047
subst 10046 2308 909 10012 10048
= 1 10045
* 8953 1
* 534 70
= 10051 10052
spec 9886 5 9887
spec 10053 17 10054
subst 10050 10044 10029 10055 10048
subst 10031 10044 10038 10049 10056
subst 10031 10038 10032 10043 10057
subst 10031 10032 9974 10037 10058
= 9825 5361
refl 9832
law 10061
subst 10060 69 1448 3868 10062
subst 10028 10029 9974 10059 10063
refl 9833
law 10065
subst 10027 9832 9974 10064 10066
subst 9838 9977 9975 9978 10067
subst 9838 9975 9840 10026 10068
subst 9838 9840 9835 9973 10069
mp 9836 9837 10070
intro 10071
mp 9830 9831 10072
intro 10073
mp 9824 2615 10074
intro 10075
gen 10076
mp 1806 2615 10077
intro 10078
dne 10079
mp 9815 2615 10080
intro 10081
gen 10082
mp 1809 2615 10083
intro 10084
dne 10085
mp 4990 2615 10086
intro 10087
gen 10088
mp 1859 2615 10089
intro 10090
dne 10091
intro 10092
intro 10093
gen 10094
gen 10095
gen 10096
gen 10097
mp 1866 9808 10098
intro 10099
= 4982 5872
imp 10101 89
all 10102
imp 10103 89
imp 10104 89
all 10105
imp 10106 89
spec 10105 1 2615
= 1836 1834
spec 9697 5 2615
+ 142 5589
= 1 10111
refl 1834
law 10113
subst 10112 1834 1836 2615 10114
mp 10109 10110 10115
intro 10116
mp 9699 10108 10117
intro 10118
mp 10107 2615 10119
intro 10120
gen 10121
mp 1839 2615 10122
intro 10123
dne 10124
mp 9702 2615 10125
intro 10126
gen 10127
mp 1842 2615 10128
intro 10129
dne 10130
intro 10131
gen 10132
gen 10133
gen 10134
mp 1856 10100 10135
intro 10136
= 5994 9817
imp 10138 89
all 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
+ 705 5916
+ 527 5918
= 10145 10146
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
all 10151
imp 10152 89
* 705 148
+ 534 10154
= 10155 9817
imp 10156 89
all 10157
imp 10158 89
spec 10151 150 2615
* 534 150
+ 527 10161
* 534 25
+ 142 10163
= 10162 10164
spec 10157 25 2615
= 10155 1
+ 7053 5359
* 705 142
+ 534 10169
+ 10170 8900
= 10171 1
+ 379 8953
+ 10173 5359
+ 527 5652
+ 10175 8900
= 10176 1
+ 5984 8953
+ 527 8900
+ 10179 5652
= 10180 1
+ 5362 8953
+ 5415 5652
= 10183 1
+ 9985 142
+ 8858 10185
* 705 150
+ 379 10187
= 1 10188
= 10188 1
+ 8858 9985
+ 142 10191
* 127 705
+ 984 10193
+ 379 10194
= 10195 1
+ 142 9985
+ 8858 10197
+ 379 10193
+ 984 10199
+ 984 1
= 10200 10201
spec 6981 9985 6982
refl 10198
law 10204
subst 10202 10197 10185 10203 10205
+ 379 10201
+ 984 2933
= 10207 10208
+ 527 8
+ 5 2938
= 10210 10211
all 10212
spec 34 142 2615
spec 10213 8858 10214
spec 10209 9985 10215
subst 10196 10198 10186 10206 10216
= 10188 2933
= 10187 1
* 534 42
* 705 2237
= 10221 1
+ 5361 8953
+ 5414 5652
= 10224 1
+ 8858 8953
+ 984 5652
= 10227 10201
spec 8890 17 8891
refl 10226
law 10230
subst 10228 8953 9985 10229 10231
+ 1 5652
= 10224 10233
refl 10223
law 10235
subst 10234 5361 8858 8892 10236
subst 10225 10226 10191 10232 10237
* 705 8
+ 5414 5416
= 10239 10240
* 795 8
+ 5916 5918
= 10242 10243
all 10244
spec 74 534 2615
spec 10245 1 10246
spec 10241 17 10247
subst 10222 10223 10191 10238 10248
= 10187 5416
refl 10163
law 10251
subst 10250 25 42 6369 10252
subst 10219 10220 10191 10249 10253
refl 10164
law 10255
subst 10218 10163 10191 10254 10256
subst 10190 10192 10186 10217 10257
subst 10189 10164 10186 10258 10256
+ 8858 142
+ 10260 9985
+ 984 379
+ 10262 10193
= 10263 1
+ 10262 1
= 10265 10208
* 17 795
+ 10267 5
+ 10268 1
+ 10267 8
= 10269 10270
all 10271
spec 23 8858 2615
spec 10272 142 10273
spec 10266 9985 10274
subst 10264 10198 10186 10206 10275
+ 10260 8953
+ 10262 5652
= 10278 10265
refl 10277
law 10280
subst 10279 8953 9985 10229 10281
= 10183 10233
= 5415 1
+ 142 8858
spec 6981 8858 6982
= 5415 2933
refl 5362
law 10288
subst 10287 5361 8858 8892 10289
subst 10284 10285 10260 10286 10290
refl 10182
law 10292
subst 10283 5362 10260 10291 10293
subst 10184 10277 10261 10282 10294
subst 10184 10261 10186 10276 10295
subst 10184 10186 10164 10259 10296
= 10180 10233
refl 10178
law 10299
subst 10298 5984 5362 2615 10300
subst 10181 10182 10164 10297 10301
+ 9985 379
+ 830 10303
= 1 10180
+ 830 379
+ 10306 9985
* 17 705
+ 10308 527
+ 10309 10193
= 10310 1
+ 379 9985
+ 830 10312
+ 527 10193
+ 10308 10314
+ 10308 1
= 10315 10316
+ 1 527
= 2938 10318
spec 15 379 2615
spec 10319 9985 10320
refl 10313
law 10322
subst 10317 10312 10303 10321 10323
+ 10309 1
+ 10308 2938
= 10325 10326
* 127 795
+ 10328 5
+ 10329 1
+ 10328 8
= 10330 10331
all 10332
spec 23 830 2615
spec 10333 379 10334
spec 10327 9985 10335
subst 10311 10313 10304 10324 10336
+ 10306 8953
+ 10309 5652
= 10339 10325
refl 10338
law 10341
subst 10340 8953 9985 10229 10342
= 10179 1
+ 379 830
spec 10319 830 10320
= 10179 2938
refl 5984
law 10348
subst 10347 5359 830 8903 10349
subst 10344 10345 10306 10346 10350
subst 10298 5984 10306 10351 10300
subst 10181 10338 10307 10343 10352
subst 10181 10307 10304 10337 10353
subst 10305 10178 10304 10354 10300
+ 10303 830
+ 10193 527
+ 10357 10308
= 10358 1
+ 9985 10306
+ 10193 10316
+ 10193 1
+ 10308 10362
= 10361 10363
* 142 795
+ 10365 8
+ 10365 1
+ 5 10367
= 10366 10368
all 10369
spec 34 9985 2615
spec 10370 830 10371
spec 10364 379 10372
+ 9985 10345
+ 527 10308
+ 10193 10375
= 10376 10362
refl 10374
law 10378
subst 10377 10345 10306 10346 10379
+ 10357 1
+ 10193 2938
= 10381 10382
+ 10365 5
+ 10384 1
= 10385 10366
all 10386
spec 23 9985 2615
spec 10387 379 10388
spec 10383 830 10389
subst 10359 10374 10360 10380 10390
subst 10359 10360 10304 10373 10391
+ 10303 5359
+ 10357 8900
= 10394 10381
refl 10393
law 10396
subst 10395 5359 830 8903 10397
+ 1 8900
= 10176 10399
= 10175 1
= 10175 2938
refl 10173
law 10403
subst 10402 8953 9985 10229 10404
subst 10401 10312 10303 10321 10405
refl 10174
law 10407
subst 10400 10173 10303 10406 10408
subst 10177 10393 10356 10398 10409
subst 10177 10356 10304 10392 10410
subst 10177 10304 10178 10355 10411
subst 10177 10178 10164 10302 10412
= 10171 10399
refl 10168
law 10415
subst 10414 7053 10173 2615 10416
subst 10172 10174 10164 10413 10417
+ 9907 527
+ 830 10419
= 1 10171
+ 10419 830
* 142 705
+ 10423 534
+ 10424 10308
= 10425 1
+ 830 527
+ 9907 10427
+ 10423 10316
+ 10423 1
+ 10308 10430
= 10429 10431
* 379 795
+ 10433 8
+ 10433 1
+ 5 10435
= 10434 10436
all 10437
spec 34 9907 2615
spec 10438 830 10439
spec 10432 527 10440
+ 527 830
+ 9907 10442
+ 534 10308
+ 10423 10444
= 10445 10430
+ 534 1
+ 1 534
= 10447 10448
spec 15 527 2615
spec 10449 830 10450
refl 10443
law 10452
subst 10446 10442 10427 10451 10453
+ 10424 1
+ 10423 10447
= 10455 10456
+ 10433 5
+ 10458 1
= 10459 10434
all 10460
spec 23 9907 2615
spec 10461 527 10462
spec 10457 830 10463
subst 10426 10443 10428 10454 10464
subst 10426 10428 10420 10441 10465
+ 10419 5359
+ 10424 8900
= 10468 10455
refl 10467
law 10470
subst 10469 5359 830 8903 10471
= 10170 1
+ 527 9907
spec 10449 9907 10450
= 10170 10447
spec 8890 127 8891
refl 7053
law 10478
subst 10476 7052 9907 10477 10479
subst 10473 10474 10419 10475 10480
subst 10414 7053 10419 10481 10416
subst 10172 10467 10422 10472 10482
subst 10172 10422 10420 10466 10483
subst 10421 10168 10420 10484 10416
+ 830 9907
+ 527 10486
+ 10308 10423
+ 534 10488
= 10489 1
+ 830 10474
+ 534 10423
+ 10308 10492
= 10493 10316
refl 10491
law 10495
subst 10494 10474 10419 10475 10496
+ 534 10316
+ 10308 10447
= 10498 10499
+ 705 8
+ 705 1
+ 5 10502
= 10501 10503
all 10504
spec 34 527 2615
spec 10505 830 10506
spec 10500 9907 10507
subst 10490 10491 10420 10497 10508
= 10155 10447
= 10154 1
* 534 2237
* 705 2190
= 10513 1
+ 5359 7052
+ 8900 10169
= 10516 1
+ 830 7052
+ 10308 10169
= 10519 10316
refl 10518
law 10521
subst 10520 7052 9907 10477 10522
+ 1 10169
= 10516 10524
refl 10515
law 10526
subst 10525 5359 830 8903 10527
subst 10517 10518 10486 10523 10528
* 705 25
+ 8900 5416
= 10530 10531
spec 10245 5 10246
spec 10532 127 10533
subst 10514 10515 10486 10529 10534
= 10154 5416
spec 6924 5 6925
refl 10161
law 10538
subst 10536 150 2237 10537 10539
subst 10511 10512 10486 10535 10540
refl 10162
law 10542
subst 10510 10161 10486 10541 10543
subst 10167 10487 10420 10509 10544
subst 10167 10420 10168 10485 10545
subst 10167 10168 10164 10418 10546
mp 10165 10166 10547
intro 10548
mp 10159 10160 10549
intro 10550
mp 10153 2615 10551
intro 10552
gen 10553
mp 9811 2615 10554
intro 10555
dne 10556
mp 10144 2615 10557
intro 10558
gen 10559
mp 9814 2615 10560
intro 10561
dne 10562
mp 6213 2615 10563
intro 10564
gen 10565
mp 1806 2615 10566
intro 10567
dne 10568
mp 6206 2615 10569
intro 10570
gen 10571
mp 1809 2615 10572
intro 10573
dne 10574
intro 10575
intro 10576
gen 10577
gen 10578
gen 10579
gen 10580
mp 1832 10137 10581
intro 10582
+ 127 161
= 1835 10584
imp 10585 89
all 10586
imp 10587 89
= 1835 161
imp 10589 89
all 10590
imp 10591 89
= 1802 6576
imp 10593 89
all 10594
imp 10595 89
= 1802 142
imp 10597 89
all 10598
imp 10599 89
imp 10596 10600
imp 6619 10601
= 2310 18
imp 10603 89
all 10604
imp 10605 89
imp 10606 8492
imp 6660 10607
all 10608
spec 1786 127 2615
spec 10609 17 10610
spec 10602 163 10611
= 163 163
spec 10590 5 2615
refl 163
law 10615
mp 10613 10614 10616
intro 10617
mp 10592 10612 10618
= 253 1788
spec 10586 1 2615
= 1833 1
= 1 10584
refl 1788
law 10624
subst 10623 1788 1789 2615 10625
+ 0 1833
= 1 10627
= 10627 1
+ 0 1030
spec 3 1030 2615
= 10627 2
refl 1789
law 10633
subst 10632 253 1030 9551 10634
subst 10629 10630 1030 10631 10635
subst 10628 1789 1030 10636 10634
subst 10622 1030 1789 10637 9551
subst 10622 1789 1788 10626 10638
mp 10620 10621 10639
intro 10640
mp 10588 10619 10641
mp 1860 2615 10642
intro 10643
gen 10644
mp 1792 2615 10645
intro 10646
dne 10647
mp 257 2615 10648
intro 10649
gen 10650
mp 1795 2615 10651
intro 10652
dne 10653
intro 10654
gen 10655
gen 10656
mp 1799 10583 10657
intro 10658
= 253 6416
imp 10660 89
all 10661
imp 10662 89
= 1835 18
imp 10664 89
all 10665
imp 10666 89
imp 10667 5451
imp 3211 10668
= 1802 18
imp 10670 89
all 10671
imp 10672 89
imp 10673 6619
imp 3223 10674
all 10675
spec 1781 17 2615
spec 10676 1 10677
spec 10669 5 10678
mp 1777 10679 2615
spec 4388 1 4389
subst 5451 8 13 10681 2615
mp 10663 10680 10682
intro 10683
intro 10684
gen 10685
gen 10686
gen 10687
mp 1787 10659 10688
intro 10689
= 1835 1893
imp 10691 89
all 10692
= 1802 127
imp 10694 89
all 10695
imp 10696 89
+ 6787 1
= 10698 142
imp 10699 89
all 10700
imp 10701 89
spec 102 142 2615
subst 6660 0 17 7880 10703
intro 10704
= 128 0
imp 10706 89
all 10707
imp 10708 89
spec 1768 17 2615
+ 0 142
= 6519 10711
imp 10712 89
all 10713
imp 10714 89
+ 0 5
= 6932 10716
imp 10717 89
all 10718
imp 10719 89
= 143 0
imp 10721 89
all 10722
imp 10723 89
imp 10720 10724
+ 490 1
= 10726 18
imp 10727 89
all 10728
imp 10729 89
= 2933 17
imp 10731 89
all 10732
imp 10733 89
imp 10730 10734
all 10735
spec 181 17 2615
spec 10736 0 10737
spec 10725 127 10738
= 10698 10711
imp 10740 89
all 10741
imp 10742 89
= 6519 6787
imp 10744 89
all 10745
imp 10746 89
= 6533 9481
imp 10748 89
all 10749
imp 10750 89
+ 9481 1
= 10752 5
imp 10753 89
all 10754
imp 10755 89
imp 10756 6545
imp 10751 10757
+ 0 127
spec 6560 1893 6561
spec 10758 10759 10760
= 2192 1893
= 6518 1
imp 10763 6545
spec 125 2192 2615
spec 10764 1893 10765
= 1 6787
spec 6924 17 6925
refl 1893
law 10769
subst 10767 1893 2192 10768 10770
mp 10762 10766 10771
mp 10747 10761 10772
= 143 10711
imp 10774 89
all 10775
imp 10776 89
= 10752 379
imp 10778 89
all 10779
imp 10780 89
imp 6575 10756
imp 10781 10782
+ 527 379
+ 10784 1
= 10785 17
imp 10786 89
all 10787
imp 10788 89
= 10785 5
imp 10790 89
all 10791
imp 10792 89
imp 123 10793
imp 10789 10794
all 10795
spec 140 1893 2615
spec 10796 127 10797
spec 10783 10759 10798
mp 10702 10799 2615
= 127 10759
imp 5600 6575
spec 125 127 2615
spec 10802 10759 10803
= 1 10711
spec 3 127 2615
refl 10759
law 10807
subst 10805 10759 127 10806 10808
mp 10801 10804 10809
mp 10777 10800 10810
mp 10743 10773 10811
mp 10715 10739 10812
mp 10709 10710 10813
mp 2019 10705 10814
intro 10815
= 5595 142
imp 10817 89
all 10818
imp 10819 89
= 10698 1800
imp 10821 89
all 10822
imp 10823 89
= 10752 6881
imp 10825 89
all 10826
imp 10827 89
+ 6881 1
= 10829 5
imp 10830 89
all 10831
imp 10832 89
imp 10833 10756
imp 10828 10834
spec 10796 1835 10797
spec 10835 127 10836
= 1893 1835
= 6787 1
imp 10839 10756
spec 125 1893 2615
spec 10840 1835 10841
= 1 1800
refl 1835
law 10844
subst 10843 1835 1893 2615 10845
mp 10838 10842 10846
mp 10824 10837 10847
= 7175 142
imp 10849 89
all 10850
imp 10851 89
= 5595 5589
imp 10853 89
all 10854
imp 10855 89
= 10829 5606
imp 10857 89
all 10858
imp 10859 89
+ 5606 1
= 10861 5
imp 10862 89
all 10863
imp 10864 89
imp 10865 10833
imp 10860 10866
+ 7052 1
= 10868 17
imp 10869 89
all 10870
imp 10871 89
= 10868 5
imp 10873 89
all 10874
imp 10875 89
imp 123 10876
imp 10872 10877
all 10878
spec 140 1835 2615
spec 10879 1833 10880
spec 10867 127 10881
= 2938 527
imp 10883 89
all 10884
imp 10885 89
= 10829 2308
imp 10887 89
all 10888
imp 10889 89
imp 123 10890
imp 10886 10891
= 10447 534
imp 10893 89
all 10894
imp 10895 89
+ 8953 1
= 10897 5359
imp 10898 89
all 10899
imp 10900 89
imp 123 10901
imp 10896 10902
all 10903
= 10502 127
imp 10905 89
all 10906
imp 10907 89
+ 8900 1
= 10909 163
imp 10910 89
all 10911
imp 10912 89
imp 123 10913
imp 10908 10914
all 10915
all 10916
spec 172 142 2615
spec 10917 142 10918
spec 10904 1 10919
spec 10892 5 10920
mp 6586 10921 8362
imp 287 279
spec 221 5 2615
spec 10923 1 10924
mp 215 10925 2615
mp 219 10922 10926
mp 10856 10882 10927
= 1833 127
= 5589 1
imp 10930 10865
spec 125 1833 2615
spec 10931 127 10932
mp 10929 10933 2615
mp 10852 10928 10934
mp 10820 10848 10935
mp 10702 10816 10936
mp 10697 2615 10937
intro 10938
= 2310 142
imp 10940 89
all 10941
imp 10942 89
spec 10941 1 2615
= 6387 6787
+ 1 2308
= 10946 6923
= 2308 142
imp 10947 10948
+ 1 8953
= 10950 13
= 8953 5
imp 10951 10952
all 10953
spec 46 1802 2615
spec 10954 127 10955
spec 10949 142 10956
= 2309 1
+ 5589 1802
+ 5606 2308
= 10960 1
* 379 25
* 527 150
= 10963 1
= 10963 2310
refl 10962
law 10966
subst 10965 25 5 2615 10967
subst 10964 1800 6787 2615 10968
= 1 10963
* 527 128
+ 5606 2310
= 10971 10972
* 534 8
+ 5359 5361
= 10974 10975
all 10976
spec 74 379 2615
spec 10977 17 10978
spec 10973 1 10979
subst 10970 10962 10959 10980 10967
subst 10961 10962 6787 10969 10981
= 2309 10946
= 1 5606
refl 5589
law 10985
subst 10984 5589 142 2615 10986
refl 6387
law 10988
subst 10983 142 5589 10987 10989
subst 10958 10959 6787 10982 10990
mp 10945 10957 10991
mp 10694 10944 10992
intro 10993
mp 10943 2615 10994
intro 10995
gen 10996
mp 122 2615 10997
intro 10998
dne 10999
mp 10697 2615 11000
intro 11001
mp 215 10939 11002
intro 11003
dne 11004
mp 10697 2615 11005
intro 11006
gen 11007
mp 10693 2615 11008
intro 11009
dne 11010
mp 3211 2615 11011
intro 11012
gen 11013
mp 256 2615 11014
intro 11015
dne 11016
intro 11017
intro 11018
gen 11019
gen 11020
gen 11021
mp 1782 10690 11022
intro 11023
spec 228 0 7741
mp 1767 11025 2615
mp 112 11026 7761
intro 11027
gen 11028
mp 1769 11024 11029
intro 11030
spec 1880 1 2615
mp 431 11032 2615
mp 283 11033 2615
intro 11034
intro 11035
gen 11036
intro 11037
gen 11038
gen 11039
mp 1763 11031 11040
intro 11041
+ 732 17
= 11043 733
= 6366 13
imp 11045 2153
= 6923 13
imp 11047 5641
all 11048
spec 46 17 2615
spec 11049 1 11050
spec 11046 732 11051
+ 732 127
= 11053 1
= 1521 1
+ 732 5
= 1 11056
mp 1738 2615 2615
intro 11058
intro 11059
mp 1745 2615 11060
intro 11061
dne 11062
= 1689 17
imp 11064 89
all 11065
imp 11066 89
= 733 1142
imp 11068 89
all 11069
imp 11070 89
imp 1693 3746
imp 11071 11072
imp 123 3746
imp 1736 11074
all 11075
spec 140 732 2615
spec 11076 1142 11077
spec 11073 5 11078
spec 117 732 2615
mp 11071 11079 11080
imp 3172 1693
spec 1695 127 2615
spec 11082 5 11083
mp 1732 11084 2615
mp 11067 11081 11085
mp 1736 11063 11086
refl 733
law 11088
subst 11057 733 5 11087 11089
imp 8168 89
imp 2568 11091
imp 11092 89
imp 11093 89
imp 748 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
all 11100
imp 11101 89
= 1 1521
imp 3172 11103
imp 11102 11104
spec 3185 17 3186
spec 11105 5 11106
mp 1724 11107 2615
mp 1732 11108 2615
subst 2072 5 3196 11109 3192
subst 11055 5 733 11090 11110
+ 51 4300
+ 17 3502
+ 127 3502
= 11114 1
+ 51 4391
+ 127 51
+ 51 11117
= 11118 231
spec 6367 51 6368
refl 11116
law 11121
subst 11119 4391 4300 11120 11122
+ 127 231
+ 51 128
= 11124 11125
spec 6914 51 6915
spec 11126 51 11127
subst 11115 11116 11112 11123 11128
= 1521 128
refl 3196
law 11131
subst 11130 732 3502 3548 11132
subst 11055 11113 11112 11129 11133
subst 11103 3196 11112 11134 11132
+ 3502 17
+ 3502 1
+ 51 231
= 11137 11138
spec 4328 51 4329
spec 11139 17 11140
= 11053 6366
refl 11043
law 11143
subst 11142 732 3502 3548 11144
subst 11054 11136 11112 11141 11145
subst 11054 11112 3196 11135 11146
subst 11054 3196 733 11111 11147
mp 11044 11052 11148
intro 11149
intro 11150
intro 11151
gen 11152
gen 11153
gen 11154
gen 11155
mp 1754 11042 11156
intro 11157
= 1689 127
imp 11159 89
all 11160
imp 11161 89
subst 2053 17 208 2615 7879
= 1689 6
imp 11164 89
all 11165
imp 11166 89
imp 3746 11167
spec 190 732 2615
spec 11168 1 11169
imp 1635 1087
all 11171
all 11172
= 1689 1640
imp 11174 89
all 11175
imp 11176 89
+ 1645 732
= 17 11178
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
imp 11177 11183
imp 11184 89
imp 11185 89
imp 11173 11186
imp 11187 89
imp 11188 89
imp 748 11189
imp 11190 89
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
all 11195
imp 11196 89
imp 3415 3746
imp 11197 11198
imp 508 11199
imp 2097 11200
= 577 1640
imp 11202 89
all 11203
imp 11204 89
+ 1645 142
= 17 11206
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
imp 11205 11211
imp 11212 89
imp 11213 89
imp 11173 11214
imp 11215 89
imp 11216 89
imp 748 11217
imp 11218 89
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
imp 9245 123
imp 11225 11226
imp 374 11227
imp 2097 11228
all 11229
imp 3415 123
imp 11225 11231
imp 508 11232
imp 2097 11233
all 11234
all 11235
imp 1680 11231
imp 147 11237
imp 2097 11238
all 11239
all 11240
all 11241
spec 1630 732 2615
spec 11242 51 11243
spec 11236 5 11244
spec 11230 732 11245
spec 11201 1 11246
mp 2097 11247 3337
mp 240 11248 3341
spec 1665 732 2615
mp 11197 11249 11250
mp 1128 11251 2615
mp 3746 11170 11252
subst 1693 208 17 11163 11253
intro 11254
mp 1129 11255 3660
intro 11256
mp 1128 11257 3665
intro 11258
mp 1132 11259 3673
intro 11260
mp 1680 11261 3681
intro 11262
mp 1682 11263 2615
mp 11162 2615 11264
intro 11265
gen 11266
mp 1684 2615 11267
intro 11268
dne 11269
mp 11067 2615 11270
intro 11271
gen 11272
mp 1687 2615 11273
intro 11274
dne 11275
intro 11276
gen 11277
gen 11278
mp 1696 11158 11279
intro 11280
imp 1635 924
all 11282
all 11283
imp 11284 1654
imp 11285 89
imp 11286 89
imp 748 11287
imp 11288 89
imp 11289 89
all 11290
imp 11291 89
imp 11292 89
all 11293
imp 11294 89
= 8731 1640
imp 11296 89
all 11297
imp 11298 89
+ 1645 8729
= 17 11300
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
imp 11299 11305
imp 11306 89
imp 11307 89
imp 11284 11308
imp 11309 89
imp 11310 89
imp 748 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 951 11319
spec 902 1 2615
spec 901 0 11321
spec 11320 51 11322
spec 787 1 2615
mp 787 11323 11324
subst 11295 55 1 3512 11325
gen 11326
mp 1666 11281 11327
intro 11328
= 2933 142
imp 11330 89
all 11331
imp 11332 89
* 5 1277
s 11334
+ 11335 1
= 11336 758
imp 11337 89
all 11338
imp 11339 89
+ 763 11334
= 142 11341
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
imp 11340 11346
imp 11347 89
imp 340 11348
imp 1409 11349
all 11350
all 11351
= 1700 1414
imp 11353 89
all 11354
imp 11355 89
+ 1419 379
= 17 11357
imp 11358 89
all 11359
imp 11360 89
imp 11361 89
imp 11356 11362
imp 11363 89
imp 11364 89
imp 11352 11365
imp 11366 89
imp 11367 89
imp 748 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
imp 1561 11349
all 11377
all 11378
imp 11379 2512
imp 11380 89
imp 11381 89
imp 748 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
imp 11390 1777
imp 11376 11391
imp 11333 11392
= 2938 379
imp 11394 89
all 11395
imp 11396 89
* 5 1477
s 11398
+ 11399 1
= 11400 758
imp 11401 89
all 11402
imp 11403 89
+ 763 11398
= 142 11405
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
imp 11404 11410
imp 11411 89
imp 340 11412
imp 1281 11413
all 11414
all 11415
imp 11416 1301
imp 11417 89
imp 11418 89
imp 748 11419
imp 11420 89
imp 11421 89
all 11422
imp 11423 89
imp 11424 89
all 11425
imp 11426 89
imp 1409 11413
all 11428
all 11429
imp 11430 2581
imp 11431 89
imp 11432 89
imp 748 11433
imp 11434 89
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
all 11439
imp 11440 89
imp 11441 1553
imp 11427 11442
imp 11397 11443
all 11444
= 10447 127
imp 11446 89
all 11447
imp 11448 89
* 5 1928
s 11450
+ 11451 1
= 11452 758
imp 11453 89
all 11454
imp 11455 89
+ 763 11450
= 142 11457
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
imp 11456 11462
imp 11463 89
imp 340 11464
imp 1481 11465
all 11466
all 11467
imp 11468 1501
imp 11469 89
imp 11470 89
imp 748 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
imp 983 11465
all 11480
all 11481
imp 11482 1018
imp 11483 89
imp 11484 89
imp 748 11485
imp 11486 89
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
imp 11493 1553
imp 11479 11494
imp 11449 11495
all 11496
all 11497
* 5 2648
s 11499
+ 11500 1
= 11501 758
imp 11502 89
all 11503
imp 11504 89
+ 763 11499
= 142 11506
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
imp 11505 11511
imp 11512 89
imp 340 11513
imp 1561 11514
all 11515
all 11516
imp 11517 1580
imp 11518 89
imp 11519 89
imp 748 11520
imp 11521 89
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
imp 983 11514
all 11529
all 11530
imp 11531 1018
imp 11532 89
imp 11533 89
imp 748 11534
imp 11535 89
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
imp 11542 1553
imp 11528 11543
imp 147 11544
all 11545
all 11546
all 11547
spec 1612 142 2615
spec 11548 127 11549
spec 11498 17 11550
spec 11445 5 11551
spec 11393 1 11552
mp 147 11553 2615
mp 1591 11554 2615
mp 1605 11555 2615
mp 1553 3909 11556
imp 11390 244
imp 698 11413
all 11559
all 11560
imp 11561 849
imp 11562 89
imp 11563 89
imp 748 11564
imp 11565 89
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
all 11570
imp 11571 89
imp 11572 244
all 11573
spec 1617 142 2615
mp 1622 11575 2615
spec 11574 17 11576
spec 11558 1 11577
mp 1605 11578 2615
mp 244 7839 11579
mp 4775 11580 3941
intro 11581
mp 207 11557 11582
intro 11583
intro 11584
intro 11585
intro 11586
gen 11587
gen 11588
gen 11589
gen 11590
gen 11591
mp 1631 11329 11592
intro 11593
imp 979 244
all 11595
imp 1615 11596
all 11597
imp 951 244
all 11599
ind 1615
imp 752 845
all 11602
all 11603
imp 11604 940
imp 11605 89
imp 11606 89
imp 748 11607
imp 11608 89
imp 11609 89
all 11610
imp 11611 89
imp 11612 89
all 11613
imp 11614 89
imp 11615 952
spec 954 5 2615
spec 11616 1 11617
mp 951 11618 2615
subst 2092 1 51 11619 3932
spec 107 51 2615
subst 244 51 1 11620 11621
intro 11622
gen 11623
mp 11600 11601 11624
imp 1564 2512
imp 11626 89
imp 11627 89
imp 748 11628
imp 11629 89
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
all 11634
imp 11635 89
= 5 9548
imp 11637 89
imp 11636 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 1191 11643
imp 865 1215
all 11645
all 11646
imp 11647 968
imp 11648 89
imp 11649 89
imp 748 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 983 11349
all 11659
all 11660
imp 11661 1018
imp 11662 89
imp 11663 89
imp 748 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
= 5 6897
imp 11673 89
imp 11672 11674
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
imp 11658 11679
all 11680
spec 1040 17 2615
spec 11681 5 11682
spec 11644 1 11683
mp 979 11684 2615
mp 1031 2615 2615
intro 11686
intro 11687
mp 1033 2615 11688
intro 11689
dne 11690
subst 2072 5 1030 11691 3192
spec 251 1 2615
spec 250 127 11693
imp 11636 244
spec 11695 1 2615
mp 1029 2615 2615
intro 11697
intro 11698
mp 1033 2615 11699
intro 11700
dne 11701
mp 1029 11696 11702
mp 244 11694 11703
mp 374 11704 2615
subst 244 1030 5 11692 11705
mp 240 2615 11706
intro 11707
gen 11708
mp 1036 11685 11709
intro 11710
dne 11711
intro 11712
gen 11713
intro 11714
gen 11715
mp 11598 11625 11716
intro 11717
gen 11718
mp 1618 11594 11719
intro 11720
imp 11572 89
all 11722
imp 698 11465
all 11724
all 11725
imp 11726 849
imp 11727 89
imp 11728 89
imp 748 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
spec 907 379 2615
spec 11740 1 11741
imp 11430 11365
imp 11743 89
imp 11744 89
imp 748 11745
imp 11746 89
imp 11747 89
all 11748
imp 11749 89
imp 11750 89
all 11751
imp 11752 89
s 5606
+ 11754 1
= 11755 1414
imp 11756 89
all 11757
imp 11758 89
+ 1419 5606
= 17 11760
imp 11761 89
all 11762
imp 11763 89
imp 11764 89
imp 11759 11765
imp 11766 89
imp 11767 89
imp 11430 11768
imp 11769 89
imp 11770 89
imp 748 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
imp 11776 89
all 11777
imp 11778 89
imp 1281 11465
all 11780
all 11781
s 5626
+ 11783 1
= 11784 1287
imp 11785 89
all 11786
imp 11787 89
+ 1292 5626
= 17 11789
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
imp 11788 11794
imp 11795 89
imp 11796 89
imp 11782 11797
imp 11798 89
imp 11799 89
imp 748 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
all 11806
imp 11807 89
imp 11782 2997
imp 11809 89
imp 11810 89
imp 748 11811
imp 11812 89
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
all 11817
imp 11818 89
imp 11819 10622
imp 11808 11820
imp 1481 11514
all 11822
all 11823
imp 11824 1501
imp 11825 89
imp 11826 89
imp 748 11827
imp 11828 89
imp 11829 89
all 11830
imp 11831 89
imp 11832 89
all 11833
imp 11834 89
imp 11824 2712
imp 11836 89
imp 11837 89
imp 748 11838
imp 11839 89
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
all 11844
imp 11845 89
imp 11846 119
imp 11835 11847
all 11848
* 5 2740
s 11850
+ 11851 1
= 11852 758
imp 11853 89
all 11854
imp 11855 89
+ 763 11850
= 142 11857
imp 11858 89
all 11859
imp 11860 89
imp 11861 89
imp 11856 11862
imp 11863 89
imp 340 11864
imp 983 11865
all 11866
all 11867
imp 11868 1054
imp 11869 89
imp 11870 89
imp 748 11871
imp 11872 89
imp 11873 89
all 11874
imp 11875 89
imp 11876 89
all 11877
imp 11878 89
imp 11868 1018
imp 11880 89
imp 11881 89
imp 748 11882
imp 11883 89
imp 11884 89
all 11885
imp 11886 89
imp 11887 89
all 11888
imp 11889 89
imp 11890 119
imp 11879 11891
all 11892
all 11893
spec 1070 527 2615
spec 11894 142 11895
spec 11849 253 11896
spec 11821 17 11897
imp 526 11465
all 11899
all 11900
= 11784 3432
imp 11902 89
all 11903
imp 11904 89
+ 3437 5626
= 17 11906
imp 11907 89
all 11908
imp 11909 89
imp 11910 89
imp 11905 11911
imp 11912 89
imp 11913 89
imp 11901 11914
imp 11915 89
imp 11916 89
imp 748 11917
imp 11918 89
imp 11919 89
all 11920
imp 11921 89
imp 11922 89
all 11923
imp 11924 89
+ 1477 534
= 184 11926
imp 11927 89
all 11928
imp 11929 89
imp 11930 11465
all 11931
all 11932
s 7052
+ 11934 1
+ 795 379
s 11936
* 11937 5
s 11938
= 11935 11939
imp 11940 89
all 11941
imp 11942 89
* 1 11939
+ 11944 7052
= 17 11945
imp 11946 89
all 11947
imp 11948 89
imp 11949 89
imp 11943 11950
imp 11951 89
imp 11952 89
imp 11933 11953
imp 11954 89
imp 11955 89
imp 748 11956
imp 11957 89
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
all 11962
imp 11963 89
imp 11493 11964
imp 698 11514
all 11966
all 11967
imp 11968 849
imp 11969 89
imp 11970 89
imp 748 11971
imp 11972 89
imp 11973 89
all 11974
imp 11975 89
imp 11976 89
all 11977
imp 11978 89
+ 1928 527
= 184 11980
imp 11981 89
all 11982
imp 11983 89
imp 11984 11514
all 11985
all 11986
s 5652
+ 11988 1
+ 1277 142
s 11990
* 11991 5
s 11992
= 11989 11993
imp 11994 89
all 11995
imp 11996 89
* 1 11993
+ 11998 5652
= 17 11999
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
imp 11997 12004
imp 12005 89
imp 12006 89
imp 11987 12007
imp 12008 89
imp 12009 89
imp 748 12010
imp 12011 89
imp 12012 89
all 12013
imp 12014 89
imp 12015 89
all 12016
imp 12017 89
imp 11979 12018
all 12019
= 1923 1287
imp 12021 89
all 12022
imp 12023 89
+ 1292 527
= 17 12025
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
imp 12024 12030
imp 12031 89
imp 12032 89
imp 11416 12033
imp 12034 89
imp 12035 89
imp 748 12036
imp 12037 89
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
imp 11468 2712
imp 12045 89
imp 12046 89
imp 748 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
imp 12052 89
all 12053
imp 12054 89
imp 698 11865
all 12056
all 12057
imp 12058 849
imp 12059 89
imp 12060 89
imp 748 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
+ 2648 527
= 184 12070
imp 12071 89
all 12072
imp 12073 89
imp 12074 11865
all 12075
all 12076
+ 1477 142
s 12078
* 12079 5
s 12080
= 1240 12081
imp 12082 89
all 12083
imp 12084 89
* 1 12081
+ 12086 1238
= 17 12087
imp 12088 89
all 12089
imp 12090 89
imp 12091 89
imp 12085 12092
imp 12093 89
imp 12094 89
imp 12077 12095
imp 12096 89
imp 12097 89
imp 748 12098
imp 12099 89
imp 12100 89
all 12101
imp 12102 89
imp 12103 89
all 12104
imp 12105 89
imp 12069 12106
all 12107
all 12108
imp 12055 12109
* 5 2831
s 12111
+ 12112 1
= 12113 758
imp 12114 89
all 12115
imp 12116 89
+ 763 12111
= 142 12118
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
imp 12117 12123
imp 12124 89
imp 340 12125
imp 698 12126
all 12127
all 12128
imp 12129 849
imp 12130 89
imp 12131 89
imp 748 12132
imp 12133 89
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 1234 12126
all 12141
all 12142
imp 12143 1258
imp 12144 89
imp 12145 89
imp 748 12146
imp 12147 89
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
all 12152
imp 12153 89
imp 12140 12154
all 12155
all 12156
imp 11979 12157
all 12158
spec 1275 527 2615
spec 12159 379 12160
spec 12110 127 12161
mp 12044 12162 2615
spec 12020 5 12163
spec 11965 1 12164
mp 11572 12165 2615
subst 11925 490 142 2615 12166
mp 11779 11898 12167
mp 11753 12168 2615
= 253 253
= 1835 1833
imp 12171 89
spec 12172 1 2615
refl 253
law 12174
mp 12170 12173 12175
intro 12176
subst 6619 253 17 12169 12177
mp 1860 2615 12178
intro 12179
gen 12180
mp 11723 11742 12181
intro 12182
dne 12183
mp 257 2615 12184
intro 12185
gen 12186
mp 146 2615 12187
intro 12188
dne 12189
intro 12190
intro 12191
intro 12192
gen 12193
gen 12194
gen 12195
gen 12196
gen 12197
mp 1613 11721 12198
intro 12199
= 7094 17
imp 12201 89
all 12202
imp 12203 89
= 128 163
imp 12205 89
all 12206
imp 12207 89
= 143 161
imp 12209 89
all 12210
imp 12211 89
= 162 5
imp 12213 89
all 12214
imp 12215 89
imp 12216 650
imp 12212 12217
imp 123 6575
imp 10734 12219
all 12220
spec 140 17 2615
spec 12221 70 12222
spec 12218 5 12223
= 143 1833
imp 12225 89
all 12226
imp 12227 89
imp 244 12228
spec 274 17 2615
spec 12229 1 12230
mp 244 12231 7766
mp 12208 12224 12232
imp 9770 12216
spec 125 70 2615
spec 12234 5 12235
mp 1550 12236 2615
mp 12204 12233 12237
intro 12238
= 163 253
subst 12240 1 0 2615 9785
subst 9770 5539 0 7143 12241
subst 1747 70 0 12242 9786
mp 2020 2615 12243
intro 12244
mp 207 12239 12245
mp 132 2615 12246
intro 12247
gen 12248
mp 1552 2615 12249
intro 12250
dne 12251
intro 12252
intro 12253
gen 12254
gen 12255
mp 1557 12200 12256
intro 12257
= 5 3196
+ 142 732
= 127 12260
imp 2551 12261
imp 8139 12262
imp 8132 12263
imp 8108 12264
+ 379 732
= 142 12266
imp 2696 12267
imp 8168 12268
imp 2568 12269
imp 748 12270
all 12271
+ 527 732
= 17 12273
imp 2830 12274
imp 8190 12275
imp 2554 12276
imp 748 12277
all 12278
all 12279
imp 2920 1522
imp 1500 12281
imp 2699 12282
imp 748 12283
all 12284
all 12285
all 12286
spec 1530 142 2615
spec 12287 127 12288
spec 12280 17 12289
spec 12272 5 12290
spec 12265 1 12291
mp 748 12292 2615
mp 1476 12293 2615
mp 1053 12294 2615
mp 1520 12295 2615
intro 12296
mp 1053 12297 8286
intro 12298
mp 1476 12299 8294
intro 12300
mp 1533 12301 8302
intro 12302
mp 748 12303 8310
intro 12304
mp 1536 12305 2615
mp 1522 2615 12306
intro 12307
gen 12308
mp 1538 2615 12309
intro 12310
dne 12311
mp 12259 2615 12312
intro 12313
gen 12314
mp 1541 2615 12315
intro 12316
dne 12317
intro 12318
intro 12319
gen 12320
gen 12321
gen 12322
mp 1549 12258 12323
intro 12324
imp 484 1545
all 12326
all 12327
imp 7502 12328
all 12329
= 1700 8345
imp 12331 89
all 12332
imp 12333 89
+ 8350 379
= 127 12335
imp 12336 89
all 12337
imp 12338 89
imp 12339 89
imp 12334 12340
imp 12341 89
= 1 12260
imp 3182 12343
imp 12342 12344
* 1156 127
s 12346
= 184 12347
imp 12348 89
all 12349
imp 12350 89
* 1 12347
+ 12352 17
= 142 12353
imp 12354 89
all 12355
imp 12356 89
imp 12357 89
imp 12351 12358
imp 12359 89
imp 3248 1544
imp 12360 12361
all 12362
spec 12329 142 2615
mp 6586 12364 8362
spec 12363 127 12365
spec 12345 17 12366
mp 1053 12367 2615
mp 1520 12368 2615
intro 12369
= 184 1453
imp 12371 89
all 12372
imp 12373 89
+ 1458 17
= 379 12375
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
imp 12374 12380
imp 12381 89
= 184 1485
imp 12383 89
all 12384
imp 12385 89
imp 12386 1087
all 12387
all 12388
* 8763 5
s 12390
= 577 12391
imp 12392 89
all 12393
imp 12394 89
* 1 12391
+ 12396 142
= 17 12397
imp 12398 89
all 12399
imp 12400 89
imp 12401 89
imp 12395 12402
imp 12403 89
imp 12404 89
imp 12389 12405
imp 12406 89
imp 12407 89
imp 748 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
imp 12413 89
all 12414
imp 12415 89
imp 12416 1133
imp 12417 89
imp 12418 89
all 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
imp 12424 1544
imp 12382 12425
all 12426
all 12427
imp 5346 12428
imp 12329 12429
all 12430
* 51 127
s 12432
= 184 12433
imp 12434 89
all 12435
imp 12436 89
* 1 12433
+ 12438 17
= 142 12439
imp 12440 89
all 12441
imp 12442 89
imp 12443 89
imp 12437 12444
imp 12445 89
imp 1141 1544
imp 12446 12447
all 12448
all 12449
imp 6092 12450
ind 12329
= 1142 1
+ 51 732
= 12454 1394
= 733 12433
imp 12456 89
all 12457
imp 12458 89
+ 12438 51
= 142 12460
imp 12461 89
all 12462
imp 12463 89
imp 12464 89
imp 12459 12465
imp 12466 89
* 51 142
s 12468
= 680 12469
imp 12470 89
all 12471
imp 12472 89
* 1 12469
+ 12474 127
= 379 12475
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
imp 12473 12480
imp 12481 89
= 7 12469
imp 12483 89
all 12484
imp 12485 89
+ 12474 5
= 379 12487
imp 12488 89
all 12489
imp 12490 89
imp 12491 89
imp 12486 12492
imp 12493 89
imp 12494 1747
imp 12482 12495
* 51 379
s 12497
= 184 12498
imp 12499 89
all 12500
imp 12501 89
* 1 12498
+ 12503 17
= 527 12504
imp 12505 89
all 12506
imp 12507 89
imp 12508 89
imp 12502 12509
imp 12510 89
= 7 12498
imp 12512 89
all 12513
imp 12514 89
+ 12503 5
= 527 12516
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
imp 12515 12521
imp 12522 89
imp 12523 119
imp 12511 12524
all 12525
* 298 527
s 12527
= 184 12528
imp 12529 89
all 12530
imp 12531 89
* 1 12528
+ 12533 17
= 534 12534
imp 12535 89
all 12536
imp 12537 89
imp 12538 89
imp 12532 12539
imp 12540 89
= 7 12528
imp 12542 89
all 12543
imp 12544 89
+ 12533 5
= 534 12546
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
imp 12545 12551
imp 12552 89
imp 12553 119
imp 12541 12554
all 12555
all 12556
= 705 477
imp 12558 89
all 12559
imp 12560 89
imp 12561 89
imp 475 12562
imp 12563 89
= 705 632
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
imp 631 12569
imp 12570 89
imp 12571 119
imp 12564 12572
all 12573
all 12574
all 12575
spec 645 127 2615
spec 12576 17 12577
spec 12557 0 12578
spec 12526 5 12579
spec 12496 51 12580
mp 12446 12581 2615
mp 12467 12582 2615
subst 2072 5 51 12583 3192
refl 12454
law 12585
subst 12455 51 5 12584 12586
+ 51 3502
= 1 12454
= 12454 231
subst 12590 732 3502 3548 12586
subst 12589 12454 12588 12591 12586
+ 3502 51
spec 11139 51 11140
s 3502
= 1 12593
= 12593 1
s 3760
= 12598 208
refl 12598
law 12600
subst 12599 3760 3502 3762 12601
addS 3502 0
law 12603
subst 12597 12598 12595 12602 12604
refl 12593
law 12606
subst 12596 12593 12595 12605 12607
= 1142 208
refl 1142
law 12610
subst 12609 732 3502 3548 12611
subst 12453 12595 12593 12608 12612
subst 12453 12593 12588 12594 12613
subst 12453 12588 12454 12592 12614
subst 12453 12454 1543 12587 12615
spec 1144 1 2615
mp 1141 12617 2615
subst 119 1142 1543 12616 12618
intro 12619
intro 12620
gen 12621
gen 12622
intro 12623
mp 12451 12452 12624
imp 8531 89
all 12626
imp 543 89
all 12628
imp 12629 89
= 705 333
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
imp 322 12635
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
all 12640
spec 350 142 2615
spec 12641 127 12642
spec 12630 17 12643
= 1700 1277
imp 12645 89
all 12646
imp 12647 89
= 1450 8734
imp 12649 89
all 12650
imp 12651 89
+ 8739 1448
= 705 12653
imp 12654 89
all 12655
imp 12656 89
imp 12657 89
imp 12652 12658
imp 12659 89
imp 12660 89
imp 3182 12661
imp 12662 89
imp 12663 89
all 12664
imp 12665 89
imp 8618 12666
imp 12648 12667
* 1451 705
s 12669
= 1450 12670
imp 12671 89
all 12672
imp 12673 89
* 1 12670
+ 12675 1448
= 795 12676
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
imp 12674 12681
imp 12682 89
imp 12683 89
imp 1447 12684
imp 12685 89
imp 12686 89
all 12687
imp 12688 89
imp 714 12689
imp 1481 12690
all 12691
spec 12692 127 2615
spec 12668 1 12693
mp 8516 12694 2615
mp 8531 12695 2615
+ 59 732
+ 69 732
= 12698 1
+ 64 732
+ 1448 732
= 12701 1394
= 8716 8734
imp 12703 89
all 12704
imp 12705 89
+ 8739 8714
= 705 12707
imp 12708 89
all 12709
imp 12710 89
imp 12711 89
imp 12706 12712
imp 12713 89
imp 8759 8979
imp 12714 12715
spec 8793 64 8846
spec 12716 127 12717
mp 8546 12718 2615
mp 8713 12719 2615
refl 12700
law 12721
subst 12702 64 127 12720 12722
+ 51 64
+ 51 12724
= 1 12701
= 12701 1
+ 64 3502
+ 1448 3502
= 12729 1
+ 64 51
+ 51 12731
+ 1448 51
+ 51 12733
= 12734 231
+ 1448 1
+ 1 1448
= 12736 12737
spec 15 64 2615
spec 12738 51 12739
refl 12732
law 12741
subst 12735 12731 12724 12740 12742
+ 1448 231
+ 51 12736
= 12744 12745
+ 8714 8
+ 8714 1
+ 5 12748
= 12747 12749
all 12750
spec 34 64 2615
spec 12751 51 12752
spec 12746 51 12753
subst 12730 12732 12725 12743 12754
= 12701 12736
subst 12756 732 3502 3548 12722
subst 12727 12728 12725 12755 12757
subst 12726 12700 12725 12758 12722
= 12698 1394
refl 12697
law 12761
subst 12760 59 64 8875 12762
subst 12699 12700 12728 12757 12763
subst 12699 12728 12725 12755 12764
subst 12699 12725 12700 12759 12765
subst 12699 12700 1521 12723 12766
= 184 2656
imp 12768 89
all 12769
imp 12770 89
imp 12771 1087
all 12772
all 12773
s 1485
* 12775 5
s 12776
= 577 12777
imp 12778 89
all 12779
imp 12780 89
* 1 12777
+ 12782 142
= 17 12783
imp 12784 89
all 12785
imp 12786 89
imp 12787 89
imp 12781 12788
imp 12789 89
imp 12790 89
imp 12774 12791
imp 12792 89
imp 12793 89
imp 748 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
all 12800
imp 12801 89
imp 12802 1317
imp 12803 89
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
all 12808
imp 12809 89
= 184 2748
imp 12811 89
all 12812
imp 12813 89
imp 12814 1087
all 12815
all 12816
s 1326
* 12818 5
s 12819
= 577 12820
imp 12821 89
all 12822
imp 12823 89
* 1 12820
+ 12825 142
= 17 12826
imp 12827 89
all 12828
imp 12829 89
imp 12830 89
imp 12824 12831
imp 12832 89
imp 12833 89
imp 12817 12834
imp 12835 89
imp 12836 89
imp 748 12837
imp 12838 89
imp 12839 89
all 12840
imp 12841 89
imp 12842 89
all 12843
imp 12844 89
imp 12845 2543
imp 12846 89
imp 12847 89
all 12848
imp 12849 89
imp 12850 89
all 12851
imp 12852 89
= 5 1394
= 127 12700
imp 12854 12855
imp 12853 12856
imp 9085 12857
imp 2683 1317
imp 12859 89
imp 12860 89
all 12861
imp 12862 89
imp 12863 89
all 12864
imp 12865 89
= 184 2839
imp 12867 89
all 12868
imp 12869 89
imp 12870 1087
all 12871
all 12872
s 2656
* 12874 5
s 12875
= 577 12876
imp 12877 89
all 12878
imp 12879 89
* 1 12876
+ 12881 142
= 17 12882
imp 12883 89
all 12884
imp 12885 89
imp 12886 89
imp 12880 12887
imp 12888 89
imp 12889 89
imp 12873 12890
imp 12891 89
imp 12892 89
imp 748 12893
imp 12894 89
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
imp 12901 1366
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 12909 1399
imp 12866 12910
all 12911
= 184 3074
imp 12913 89
all 12914
imp 12915 89
imp 12916 1087
all 12917
all 12918
s 2748
* 12920 5
s 12921
= 577 12922
imp 12923 89
all 12924
imp 12925 89
* 1 12922
+ 12927 142
= 17 12928
imp 12929 89
all 12930
imp 12931 89
imp 12932 89
imp 12926 12933
imp 12934 89
imp 12935 89
imp 12919 12936
imp 12937 89
imp 12938 89
imp 748 12939
imp 12940 89
imp 12941 89
all 12942
imp 12943 89
imp 12944 89
all 12945
imp 12946 89
imp 12947 1366
imp 12948 89
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
all 12953
imp 12954 89
imp 12955 1399
imp 2830 12956
all 12957
all 12958
spec 1404 142 2615
spec 12959 1 12960
spec 12912 17 12961
spec 12858 5 12962
mp 3172 12963 2615
mp 12810 12964 2615
= 184 8605
imp 12966 89
all 12967
imp 12968 89
+ 8610 17
= 534 12970
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
imp 12969 12975
imp 12976 89
* 861 534
s 12978
= 680 12979
imp 12980 89
all 12981
imp 12982 89
* 1 12979
+ 12984 127
= 705 12985
imp 12986 89
all 12987
imp 12988 89
imp 12989 89
imp 12983 12990
imp 12991 89
= 1 3196
imp 3182 12993
imp 12992 12994
* 1156 705
s 12996
= 184 12997
imp 12998 89
all 12999
imp 13000 89
* 1 12997
+ 13002 17
= 795 13003
imp 13004 89
all 13005
imp 13006 89
imp 13007 89
imp 13001 13008
imp 13009 89
imp 13010 12361
all 13011
= 2933 1277
imp 13013 89
all 13014
imp 13015 89
= 2938 861
imp 13017 89
all 13018
imp 13019 89
imp 2948 2942
imp 13020 13021
= 10447 17
imp 13023 89
all 13024
imp 13025 89
= 10447 5
imp 13027 89
all 13028
imp 13029 89
imp 123 13030
imp 13026 13031
all 13032
spec 140 142 2615
spec 13033 576 13034
spec 13022 795 13035
spec 117 142 2615
mp 8636 13036 13037
mp 12648 13038 2615
mp 13016 2615 13039
spec 13012 5 13040
spec 12995 1 13041
mp 12977 13042 2615
mp 3172 13043 2615
mp 1544 12965 13044
subst 6693 12697 1521 12767 13045
intro 13046
mp 8546 2615 2615
intro 13048
intro 13049
mp 8548 2615 13050
intro 13051
dne 13052
mp 8546 13047 13053
intro 13054
mp 3172 2615 2615
intro 13056
intro 13057
mp 8548 2615 13058
intro 13059
dne 13060
mp 3172 13055 13061
intro 13062
mp 8549 13063 2615
mp 1522 2615 13064
intro 13065
gen 13066
mp 8551 12696 13067
intro 13068
dne 13069
mp 12259 2615 13070
intro 13071
gen 13072
mp 12627 12644 13073
intro 13074
dne 13075
intro 13076
intro 13077
gen 13078
gen 13079
intro 13080
intro 13081
gen 13082
mp 12431 12625 13083
mp 12330 12370 13084
intro 13085
intro 13086
intro 13087
intro 13088
gen 13089
gen 13090
gen 13091
gen 13092
gen 13093
mp 1531 12325 13094
intro 13095
imp 374 505
= 143 51
imp 13098 89
all 13099
imp 13100 89
imp 13101 206
imp 13102 89
imp 13097 13103
imp 13104 89
imp 13105 89
all 13106
= 25 379
imp 13108 89
all 13109
imp 13110 89
imp 13111 375
imp 10734 206
imp 13113 89
imp 13112 13114
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
spec 1154 17 2615
spec 13119 51 13120
+ 1192 732
= 17 13122
s 354
= 13124 1
* 6 6
s 13126
* 183 183
s 13128
= 13129 1
* 5 1543
+ 13131 732
* 17 3196
+ 13133 732
+ 70 732
= 13134 13135
refl 127
law 13137
subst 4069 127 1543 2615 13138
refl 13132
law 13140
subst 13136 1543 127 13139 13141
+ 5 354
+ 5 13143
+ 51 13144
+ 51 13145
= 1 13134
= 13134 1
+ 13144 3502
* 17 17
+ 17 13150
+ 17 13151
+ 13152 3502
= 13153 1
+ 51 13143
+ 51 13155
+ 5 13156
+ 51 13151
+ 51 13158
+ 17 13159
= 13160 1
+ 5 13155
+ 51 13162
+ 17 13158
+ 51 13164
= 13165 231
spec 4313 13143 4319
refl 13163
law 13168
subst 13166 13162 13145 13167 13169
spec 4313 13155 4319
subst 13161 13163 13146 13170 13171
+ 13143 3502
+ 5 13173
+ 13151 3502
+ 17 13175
= 13176 25
= 13175 1
+ 51 354
+ 51 13179
+ 5 13180
+ 51 13150
+ 51 13182
+ 17 13183
= 13184 1
+ 5 13179
+ 51 13186
+ 17 13182
+ 51 13188
= 13189 231
spec 4313 354 4319
refl 13187
law 13192
subst 13190 13186 13155 13191 13193
spec 4313 13179 4319
subst 13185 13187 13156 13194 13195
+ 354 3502
+ 5 13197
+ 13150 3502
+ 17 13199
= 13200 25
= 13199 1
+ 354 51
+ 51 13203
+ 13150 51
+ 51 13205
= 13206 231
+ 13150 1
+ 1 13150
= 13208 13209
spec 15 354 2615
spec 13210 51 13211
refl 13204
law 13213
subst 13207 13203 13179 13212 13214
+ 13150 231
+ 51 13208
= 13216 13217
* 127 127
+ 13219 8
+ 13219 1
+ 5 13221
= 13220 13222
all 13223
spec 34 354 2615
spec 13224 51 13225
spec 13218 51 13226
subst 13202 13204 13180 13215 13227
refl 13198
law 13229
subst 13201 13197 13180 13228 13230
+ 13151 1
+ 17 13208
= 13232 13233
spec 4441 354 4442
spec 13234 3502 13235
subst 13178 13198 13181 13231 13236
subst 13178 13181 13156 13196 13237
refl 13174
law 13239
subst 13177 13173 13156 13238 13240
+ 13152 1
+ 17 13232
= 13242 13243
spec 4441 13143 4442
spec 13244 3502 13245
subst 13154 13174 13157 13241 13246
subst 13154 13157 13146 13172 13247
+ 13144 732
+ 13152 732
= 13250 13242
refl 13249
law 13252
subst 13251 732 3502 3548 13253
= 13134 1394
= 13133 1
+ 51 3523
* 5 13257
* 17 11112
= 13259 1
* 5 3523
+ 3582 13261
* 17 51
* 17 4300
+ 13263 13264
= 13265 1
+ 5 13261
+ 17 13264
= 13268 25
= 13264 1
+ 3582 354
+ 13263 13150
= 13272 13209
spec 53 5 2615
refl 13271
law 13275
subst 13273 3582 5 13274 13276
* 17 231
+ 13263 70
= 13278 13279
* 127 8
+ 163 253
= 13281 13282
all 13283
spec 74 5 2615
spec 13284 51 13285
spec 13280 5 13286
subst 13270 13271 13143 13277 13287
refl 13267
law 13289
subst 13269 13261 13143 13288 13290
+ 1 13264
= 13265 13292
refl 13262
law 13294
subst 13293 3582 5 13274 13295
subst 13266 13267 13144 13291 13296
spec 13280 3523 13286
subst 13260 13262 13144 13297 13298
= 13133 70
= 3196 1
+ 5 3502
= 11113 1
+ 51 3484
= 11116 231
refl 13304
law 13306
subst 13305 3484 3523 4390 13307
spec 4313 51 4319
subst 13303 13304 13257 13308 13309
= 3196 25
refl 1543
law 13312
subst 13311 732 3502 3548 13313
subst 13301 13302 13257 13310 13314
refl 13131
law 13316
subst 13300 1543 13257 13315 13317
subst 13256 13258 13144 13299 13318
subst 13255 13131 13144 13319 13141
subst 13148 13249 13149 13254 13320
subst 13148 13149 13146 13248 13321
subst 13147 13132 13146 13322 13141
+ 13145 51
+ 51 13152
+ 13325 51
= 13326 1
+ 13144 51
+ 51 13328
+ 13152 51
+ 51 13330
= 13331 231
= 13330 1
+ 13143 51
+ 5 13334
+ 13151 51
+ 17 13336
= 13337 25
= 13336 1
+ 5 13203
+ 17 13205
= 13341 25
refl 13340
law 13343
subst 13342 13203 13179 13212 13344
spec 13234 51 13235
subst 13339 13340 13186 13345 13346
subst 13339 13186 13155 13191 13347
refl 13335
law 13349
subst 13338 13334 13155 13348 13350
spec 13244 51 13245
subst 13333 13335 13162 13351 13352
subst 13333 13162 13145 13167 13353
refl 13329
law 13355
subst 13332 13328 13145 13354 13356
+ 13325 1
+ 51 13242
= 13358 13359
spec 4328 13144 4329
spec 13360 51 13361
subst 13327 13329 13146 13357 13362
s 13145
= 1 13326
+ 13145 0
s 13366
+ 13325 0
s 13368
= 13369 208
add0 13145
law 13371
refl 13367
law 13373
subst 13370 13366 13145 13372 13374
addS 13145 0
law 13376
subst 13327 13367 13364 13375 13377
refl 13324
law 13379
subst 13365 13324 13364 13378 13380
= 13129 208
= 13128 1
* 3523 3523
* 4300 4300
= 13385 1
+ 3523 13143
spec 4325 13143 4330
+ 4333 13261
+ 4335 13264
= 13390 1
+ 3523 13261
+ 4300 13264
= 13393 4324
refl 13392
law 13395
subst 13394 13261 13143 13288 13396
= 13390 13292
refl 13389
law 13399
subst 13398 4333 3523 4371 13400
subst 13391 13392 13387 13397 13401
* 4300 1
+ 55 70
= 13403 13404
spec 3527 5 3528
spec 13405 3523 13406
subst 13386 13389 13387 13402 13407
subst 13386 13387 13145 13388 13408
* 3523 6
* 4300 183
= 13411 13403
refl 13410
law 13413
subst 13412 6 3523 4410 13414
= 13128 4414
refl 13126
law 13417
subst 13416 6 3523 4410 13418
subst 13383 13410 13384 13415 13419
subst 13383 13384 13145 13409 13420
refl 13127
law 13422
subst 13382 13126 13145 13421 13423
subst 13130 13364 13324 13381 13424
subst 13130 13324 13146 13363 13425
subst 13130 13146 13132 13323 13426
subst 13130 13132 13122 13142 13427
= 13124 1385
+ 51 6
= 231 13430
+ 1 183
= 13 13432
= 5 183
imp 13433 13434
spec 46 1 2615
spec 45 6 13436
spec 13435 51 13437
= 3523 1
+ 51 183
= 1 13440
= 13440 231
refl 13430
law 13443
subst 13442 6 3523 4410 13444
subst 13441 13430 13257 13445 13444
subst 13301 13257 13430 13446 13315
subst 5600 1543 13430 13447 2615
mp 13097 2615 2615
intro 13449
intro 13450
mp 13104 2615 13451
intro 13452
dne 13453
= 13430 127
spec 372 6 2615
= 13440 1
subst 12993 1543 13257 13315 13313
subst 13457 13257 1543 13458 13445
subst 13457 1543 127 13139 13459
mp 13455 13456 13460
intro 13461
mp 374 13454 13462
subst 13439 127 13430 13448 13463
mp 13431 13438 13464
refl 1385
law 13466
subst 13429 1 6 13465 13467
subst 13125 13127 13122 13428 13468
imp 1512 2543
imp 13470 89
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
all 13475
imp 13476 89
imp 1962 2688
imp 13478 89
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
all 13483
imp 13484 89
imp 1622 371
= 2933 51
imp 13487 89
all 13488
imp 13489 89
imp 13490 206
imp 13491 89
imp 13486 13492
imp 13493 89
= 127 1385
imp 13494 13495
imp 12853 13496
imp 13485 13497
imp 2683 3023
imp 13499 89
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
all 13504
imp 13505 89
imp 5329 1619
= 2938 51
imp 13508 89
all 13509
imp 13510 89
imp 13511 206
imp 13512 89
imp 13507 13513
imp 13514 89
imp 13515 1386
imp 12909 13516
imp 13506 13517
all 13518
imp 12955 1387
imp 2830 13520
all 13521
all 13522
spec 1392 142 2615
spec 13523 127 13524
spec 13519 17 13525
spec 13498 1 13526
mp 13477 13527 2615
mp 12810 13528 2615
mp 13105 13529 2615
subst 6693 1385 13122 13469 13530
mp 13123 2615 13531
intro 13532
gen 13533
mp 13107 13121 13534
intro 13535
dne 13536
intro 13537
intro 13538
intro 13539
gen 13540
gen 13541
gen 13542
gen 13543
mp 1405 13096 13544
intro 13545
= 17 13124
s 13150
= 127 13548
s 13219
= 142 13550
* 142 142
s 13552
= 379 13553
= 6 1
= 13550 1385
+ 51 142
= 13557 4300
= 6980 6366
= 379 127
imp 13559 13560
= 10318 13
imp 13562 7392
all 13563
spec 46 142 2615
spec 13564 17 13565
spec 13561 51 13566
+ 51 379
= 13568 1
= 1 11117
= 11117 1
s 6258
= 13572 208
refl 4397
law 13574
subst 13573 4396 17 6250 13575
addS 17 0
law 13577
subst 13571 4397 183 13576 13578
refl 4391
law 13580
subst 13570 4391 183 13579 13581
subst 3465 4391 4300 11120 13582
subst 7626 183 4300 13583 2615
= 13557 527
imp 5384 13585
= 10447 51
imp 13587 89
all 13588
imp 13589 89
imp 13590 2280
imp 13591 89
imp 13586 13592
mp 13586 2615 2615
intro 13594
intro 13595
mp 13593 2615 13596
intro 13597
dne 13598
= 1 534
refl 527
law 13601
subst 13600 527 183 2615 13602
subst 244 183 527 13603 5098
mp 5384 13599 13604
subst 13569 527 4300 13584 13605
mp 13558 13567 13606
subst 2967 142 17 13607 2969
refl 13548
law 13609
subst 13556 17 142 13608 13610
= 6 208
* 379 379
s 13613
+ 13614 1
= 13615 681
imp 13616 89
all 13617
imp 13618 89
+ 686 13613
= 17 13620
imp 13621 89
all 13622
imp 13623 89
imp 13624 89
imp 13619 13625
imp 13626 89
imp 13627 89
imp 1117 13628
imp 13629 89
imp 13630 89
imp 748 13631
imp 13632 89
imp 13633 89
all 13634
imp 13635 89
imp 13636 89
all 13637
imp 13638 89
spec 9248 1 9254
spec 9250 13150 13640
mp 1128 13641 2615
* 527 527
s 13643
+ 13644 1
= 13645 3432
imp 13646 89
all 13647
imp 13648 89
+ 3437 13643
= 17 13650
imp 13651 89
all 13652
imp 13653 89
imp 13654 89
imp 13649 13655
imp 13656 89
imp 13657 89
imp 3430 13658
imp 13659 89
imp 13660 89
imp 748 13661
imp 13662 89
imp 13663 89
all 13664
imp 13665 89
imp 13666 89
all 13667
imp 13668 89
+ 127 127
+ 142 142
= 13671 1
= 1923 1937
imp 13673 89
all 13674
imp 13675 89
+ 1942 527
= 17 13677
imp 13678 89
all 13679
imp 13680 89
imp 13681 89
imp 13676 13682
imp 13683 89
imp 13684 89
imp 1935 13685
imp 13686 89
imp 13687 89
imp 748 13688
imp 13689 89
imp 13690 89
all 13691
imp 13692 89
imp 13693 89
all 13694
imp 13695 89
= 2735 2658
imp 13697 89
all 13698
imp 13699 89
+ 2663 534
= 17 13701
imp 13702 89
all 13703
imp 13704 89
imp 13705 89
imp 13700 13706
imp 13707 89
imp 13708 89
imp 2655 13709
imp 13710 89
imp 13711 89
imp 748 13712
imp 13713 89
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
all 13718
imp 13719 89
= 680 12876
imp 13721 89
all 13722
imp 13723 89
+ 12881 127
= 17 13725
imp 13726 89
all 13727
imp 13728 89
imp 13729 89
imp 13724 13730
imp 13731 89
imp 13732 89
imp 12873 13733
imp 13734 89
imp 13735 89
imp 748 13736
imp 13737 89
imp 13738 89
all 13739
imp 13740 89
imp 13741 89
all 13742
imp 13743 89
* 142 732
= 1 13745
imp 13744 13746
imp 13720 13747
= 680 12922
imp 13749 89
all 13750
imp 13751 89
+ 12927 127
= 17 13753
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
imp 13752 13758
imp 13759 89
imp 13760 89
imp 12919 13761
imp 13762 89
imp 13763 89
imp 748 13764
imp 13765 89
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
= 1 1072
imp 13772 13773
imp 2775 13774
all 13775
imp 1160 1087
all 13777
all 13778
imp 13779 1180
imp 13780 89
imp 13781 89
imp 748 13782
imp 13783 89
imp 13784 89
all 13785
imp 13786 89
imp 13787 89
all 13788
imp 13789 89
imp 13790 13773
imp 9103 13791
all 13792
all 13793
spec 1198 732 2615
spec 13794 534 13795
spec 13776 127 13796
spec 13748 5 13797
mp 13696 13798 2615
mp 12845 13799 2615
subst 2072 5 3816 13800 3192
= 13745 1
* 127 3502
* 142 3502
= 13804 1
* 127 51
+ 13806 13806
* 142 51
+ 13808 13808
= 13809 1
+ 127 13806
+ 142 13808
= 13812 143
spec 53 127 2615
refl 13811
law 13815
subst 13813 13806 127 13814 13816
+ 1 13808
= 13809 13818
refl 13807
law 13820
subst 13819 13806 127 13814 13821
subst 13810 13811 13670 13817 13822
* 142 231
+ 13808 1835
= 13824 13825
* 379 8
+ 1800 1802
= 13827 13828
all 13829
spec 74 127 2615
spec 13830 51 13831
spec 13826 51 13832
subst 13805 13807 13670 13823 13833
= 13745 1835
refl 3816
law 13836
subst 13835 732 3502 3548 13837
subst 13802 13803 13670 13834 13838
subst 13746 3816 13670 13839 13837
subst 13672 3816 5 13801 13840
imp 1669 1713
imp 13842 89
imp 13843 89
imp 748 13844
imp 13845 89
imp 13846 89
all 13847
imp 13848 89
imp 13849 89
all 13850
imp 13851 89
+ 795 795
= 184 13853
imp 13854 89
all 13855
imp 13856 89
imp 13857 1087
all 13858
all 13859
+ 534 534
s 13861
* 13862 5
s 13863
= 11755 13864
imp 13865 89
all 13866
imp 13867 89
* 1 13864
+ 13869 5606
= 17 13870
imp 13871 89
all 13872
imp 13873 89
imp 13874 89
imp 13868 13875
imp 13876 89
imp 13877 89
imp 13860 13878
imp 13879 89
imp 13880 89
imp 748 13881
imp 13882 89
imp 13883 89
all 13884
imp 13885 89
imp 13886 89
all 13887
imp 13888 89
imp 3332 13889
+ 1277 527
= 184 13891
imp 13892 89
all 13893
imp 13894 89
imp 13895 1087
all 13896
all 13897
+ 705 142
s 13899
* 13900 5
s 13901
= 11935 13902
imp 13903 89
all 13904
imp 13905 89
* 1 13902
+ 13907 7052
= 17 13908
imp 13909 89
all 13910
imp 13911 89
imp 13912 89
imp 13906 13913
imp 13914 89
imp 13915 89
imp 13898 13916
imp 13917 89
imp 13918 89
imp 748 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
imp 13924 89
all 13925
imp 13926 89
imp 1128 13927
all 13928
+ 1477 527
= 184 13930
imp 13931 89
all 13932
imp 13933 89
imp 13934 1087
all 13935
all 13936
+ 795 142
s 13938
* 13939 5
s 13940
= 1240 13941
imp 13942 89
all 13943
imp 13944 89
* 1 13941
+ 13946 1238
= 17 13947
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
imp 13945 13952
imp 13953 89
imp 13954 89
imp 13937 13955
imp 13956 89
imp 13957 89
imp 748 13958
imp 13959 89
imp 13960 89
all 13961
imp 13962 89
imp 13963 89
all 13964
imp 13965 89
imp 1128 13966
all 13967
all 13968
imp 3332 13969
imp 1234 1087
all 13971
all 13972
imp 13973 1258
imp 13974 89
imp 13975 89
imp 748 13976
imp 13977 89
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
all 13982
imp 13983 89
imp 1128 13984
all 13985
all 13986
imp 1128 13987
all 13988
spec 1275 732 2615
spec 13989 127 13990
spec 13970 17 13991
mp 13852 13992 2615
spec 13929 127 13993
spec 13890 17 13994
mp 13852 13995 2615
subst 13669 13670 5 13841 13996
mp 13639 13642 13997
refl 208
law 13999
subst 13612 1 13150 13998 14000
subst 13555 13548 13553 13611 14001
subst 9183 208 13553 14002 2615
intro 14003
mp 2539 2615 2615
intro 14005
intro 14006
mp 2541 2615 14007
intro 14008
dne 14009
mp 2539 14004 14010
intro 14011
mp 2541 2615 3635
intro 14013
dne 14014
mp 1128 14012 14015
intro 14016
mp 2542 2615 2615
intro 14018
intro 14019
mp 12846 2615 14020
intro 14021
dne 14022
mp 2542 14017 14023
intro 14024
mp 12845 2615 2615
intro 14026
intro 14027
mp 12846 2615 14028
intro 14029
dne 14030
mp 12845 14025 14031
intro 14032
mp 12847 14033 2615
mp 13554 2615 14034
intro 14035
gen 14036
mp 12849 2615 14037
intro 14038
dne 14039
mp 13551 2615 14040
intro 14041
gen 14042
mp 12852 2615 14043
intro 14044
dne 14045
intro 14046
mp 1313 14047 9373
intro 14048
mp 1128 14049 9378
intro 14050
mp 1318 2615 9383
intro 14052
dne 14053
mp 1316 14051 14054
intro 14055
mp 1312 2615 2615
intro 14057
intro 14058
mp 1318 2615 14059
intro 14060
dne 14061
mp 1312 14056 14062
intro 14063
mp 1319 14064 2615
mp 13549 2615 14065
intro 14066
gen 14067
mp 1321 2615 14068
intro 14069
dne 14070
mp 13547 2615 14071
intro 14072
gen 14073
mp 1324 2615 14074
intro 14075
dne 14076
intro 14077
intro 14078
intro 14079
gen 14080
gen 14081
gen 14082
gen 14083
mp 1393 13546 14084
intro 14085
+ 705 861
= 184 14087
imp 14088 89
all 14089
imp 14090 89
imp 14091 1215
all 14092
all 14093
+ 527 576
s 14095
* 14096 5
s 14097
= 1240 14098
imp 14099 89
all 14100
imp 14101 89
* 1 14098
+ 14103 1238
= 17 14104
imp 14105 89
all 14106
imp 14107 89
imp 14108 89
imp 14102 14109
imp 14110 89
imp 14111 89
imp 14094 14112
imp 14113 89
imp 14114 89
imp 748 14115
imp 14116 89
imp 14117 89
all 14118
imp 14119 89
imp 14120 89
all 14121
imp 14122 89
imp 11658 14123
all 14124
imp 1271 14125
all 14126
imp 752 999
all 14128
all 14129
imp 14130 940
imp 14131 89
imp 14132 89
imp 748 14133
imp 14134 89
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
all 14139
imp 14140 89
+ 534 0
= 184 14142
imp 14143 89
all 14144
imp 14145 89
imp 14146 999
all 14147
all 14148
s 2138
+ 14150 1
+ 379 0
s 14152
* 14153 5
s 14154
= 14151 14155
imp 14156 89
all 14157
imp 14158 89
* 1 14155
+ 14160 2138
= 17 14161
imp 14162 89
all 14163
imp 14164 89
imp 14165 89
imp 14159 14166
imp 14167 89
imp 14168 89
imp 14149 14169
imp 14170 89
imp 14171 89
imp 748 14172
imp 14173 89
imp 14174 89
all 14175
imp 14176 89
imp 14177 89
all 14178
imp 14179 89
imp 14141 14180
all 14181
ind 1271
+ 705 0
= 184 14184
imp 14185 89
all 14186
imp 14187 89
imp 14188 1215
all 14189
all 14190
+ 527 0
s 14192
* 14193 5
s 14194
= 680 14195
imp 14196 89
all 14197
imp 14198 89
* 1 14195
+ 14200 127
= 17 14201
imp 14202 89
all 14203
imp 14204 89
imp 14205 89
imp 14199 14206
imp 14207 89
imp 14208 89
imp 14191 14209
imp 14210 89
imp 14211 89
imp 748 14212
imp 14213 89
imp 14214 89
all 14215
imp 14216 89
imp 14217 89
all 14218
imp 14219 89
= 1 69
= 70 17
imp 752 1215
all 14223
all 14224
imp 14225 940
imp 14226 89
imp 14227 89
imp 748 14228
imp 14229 89
imp 14230 89
all 14231
imp 14232 89
imp 14233 89
all 14234
imp 14235 89
imp 14236 952
spec 954 127 2615
spec 14237 1 14238
mp 14141 14239 2615
subst 2092 1 51 14240 3932
subst 14222 51 1 14241 13274
refl 59
law 14243
subst 14221 59 5 14242 14244
imp 526 1215
all 14246
all 14247
imp 14248 3446
imp 14249 89
imp 14250 89
imp 748 14251
imp 14252 89
imp 14253 89
all 14254
imp 14255 89
imp 14256 89
all 14257
imp 14258 89
subst 14259 17 4396 6706 2615
subst 14220 5 59 14245 14260
intro 14261
gen 14262
mp 14182 14183 14263
imp 1160 11349
all 14265
all 14266
imp 14267 1180
imp 14268 89
imp 14269 89
imp 748 14270
imp 14271 89
imp 14272 89
all 14273
imp 14274 89
imp 14275 89
all 14276
imp 14277 89
imp 1561 11413
all 14279
all 14280
imp 14281 2512
imp 14282 89
imp 14283 89
imp 748 14284
imp 14285 89
imp 14286 89
all 14287
imp 14288 89
imp 14289 89
all 14290
imp 14291 89
= 5 6941
imp 14293 89
imp 14292 14294
imp 14295 89
imp 14296 89
all 14297
imp 14298 89
imp 14278 14299
imp 865 11413
all 14301
all 14302
imp 14303 968
imp 14304 89
imp 14305 89
imp 748 14306
imp 14307 89
imp 14308 89
all 14309
imp 14310 89
imp 14311 89
all 14312
imp 14313 89
= 5 8858
imp 14315 89
imp 11493 14316
imp 14317 89
imp 14318 89
all 14319
imp 14320 89
imp 14314 14321
all 14322
spec 1040 142 2615
spec 14323 5 14324
spec 14300 1 14325
mp 11658 14326 2615
+ 795 1156
= 184 14328
imp 14329 89
all 14330
imp 14331 89
imp 14332 11349
all 14333
all 14334
* 527 142
s 14336
+ 14337 1
+ 534 578
s 14339
* 14340 5
s 14341
= 14338 14342
imp 14343 89
all 14344
imp 14345 89
* 1 14342
+ 14347 14336
= 17 14348
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
imp 14346 14353
imp 14354 89
imp 14355 89
imp 14335 14356
imp 14357 89
imp 14358 89
imp 748 14359
imp 14360 89
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
all 14365
imp 14366 89
+ 1277 1285
= 184 14368
imp 14369 89
all 14370
imp 14371 89
imp 14372 11413
all 14373
all 14374
s 14087
* 14376 5
s 14377
= 680 14378
imp 14379 89
all 14380
imp 14381 89
* 1 14378
+ 14383 127
= 17 14384
imp 14385 89
all 14386
imp 14387 89
imp 14388 89
imp 14382 14389
imp 14390 89
imp 14391 89
imp 14375 14392
imp 14393 89
imp 14394 89
imp 748 14395
imp 14396 89
imp 14397 89
all 14398
imp 14399 89
imp 14400 89
all 14401
imp 14402 89
* 253 379
* 1833 527
= 14405 1
* 127 6897
* 142 909
= 14408 1835
subst 2072 5 6897 2615 3192
refl 14407
law 14411
subst 14409 6897 5 14410 14412
* 1 869
= 1 14408
= 14408 1
* 1030 379
* 9561 1
* 5 1835
= 14418 14419
spec 85 127 8866
spec 14420 379 14421
= 14405 6941
refl 14404
law 14424
subst 14423 253 1030 9551 14425
= 1 14405
* 1800 1
* 379 59
= 14428 14429
all 14430
spec 86 127 2615
spec 14431 1 14432
spec 9928 379 14433
subst 14427 14404 14407 14434 14425
subst 14416 14404 14417 14426 14435
subst 14416 14417 14414 14422 14436
subst 14415 14407 14414 14437 14412
subst 14406 14417 14414 14422 14426
subst 14406 14414 14407 14438 14439
subst 14406 14407 163 14413 14440
imp 526 11413
all 14442
all 14443
* 5626 795
s 14445
+ 14446 1
= 14447 3432
imp 14448 89
all 14449
imp 14450 89
+ 3437 14445
= 17 14452
imp 14453 89
all 14454
imp 14455 89
imp 14456 89
imp 14451 14457
imp 14458 89
imp 14459 89
imp 14444 14460
imp 14461 89
imp 14462 89
imp 748 14463
imp 14464 89
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
all 14469
imp 14470 89
s 148
+ 142 183
+ 379 127
s 14474
= 14475 1
+ 51 2190
+ 379 298
= 1 14478
= 14478 1
+ 142 4300
+ 51 127
+ 379 14482
= 14483 1
+ 51 148
+ 51 14474
= 14486 231
spec 6981 17 6982
refl 14485
law 14489
subst 14487 148 2190 14488 14490
+ 379 231
+ 51 2933
= 14492 14493
spec 10213 51 10214
spec 14494 17 14495
subst 14484 14485 14477 14491 14496
= 14478 2933
refl 14473
law 14499
subst 14498 183 4300 13583 14500
subst 14480 14481 14477 14497 14501
subst 14479 14473 14477 14502 14500
+ 2190 51
+ 6861 51
= 14505 1
+ 17 13557
spec 11126 142 11127
+ 142 51
+ 17 14509
+ 379 51
+ 127 14511
= 14512 128
spec 6981 51 6982
refl 14510
law 14515
subst 14513 14509 13557 14514 14516
spec 7005 51 7006
subst 14506 14510 14507 14517 14518
subst 14506 14507 14477 14508 14519
s 2190
= 1 14505
+ 2190 0
s 14523
+ 6861 0
s 14525
= 14526 208
add0 2190
law 14528
refl 14524
law 14530
subst 14527 14523 2190 14529 14531
addS 2190 0
law 14533
subst 14506 14524 14521 14532 14534
refl 14504
law 14536
subst 14522 14504 14521 14535 14537
= 14475 208
refl 14472
law 14540
subst 14539 148 2190 14488 14541
subst 14476 14521 14504 14538 14542
subst 14476 14504 14477 14520 14543
subst 14476 14477 14473 14503 14544
+ 795 534
= 184 14546
imp 14547 89
all 14548
imp 14549 89
imp 14550 11349
all 14551
all 14552
+ 534 379
s 14554
* 14555 5
s 14556
= 11755 14557
imp 14558 89
all 14559
imp 14560 89
* 1 14557
+ 14562 5606
= 17 14563
imp 14564 89
all 14565
imp 14566 89
imp 14567 89
imp 14561 14568
imp 14569 89
imp 14570 89
imp 14553 14571
imp 14572 89
imp 14573 89
imp 748 14574
imp 14575 89
imp 14576 89
all 14577
imp 14578 89
imp 14579 89
all 14580
imp 14581 89
+ 1277 705
= 184 14583
imp 14584 89
all 14585
imp 14586 89
imp 14587 11413
all 14588
all 14589
s 1230
* 14591 5
s 14592
= 680 14593
imp 14594 89
all 14595
imp 14596 89
* 1 14593
+ 14598 127
= 17 14599
imp 14600 89
all 14601
imp 14602 89
imp 14603 89
imp 14597 14604
imp 14605 89
imp 14606 89
imp 14590 14607
imp 14608 89
imp 14609 89
imp 748 14610
imp 14611 89
imp 14612 89
all 14613
imp 14614 89
imp 14615 89
all 14616
imp 14617 89
s 14583
= 184 14619
imp 14620 89
all 14621
imp 14622 89
imp 14623 11413
all 14624
all 14625
s 10328
+ 14627 1
s 14591
* 14629 5
s 14630
= 14628 14631
imp 14632 89
all 14633
imp 14634 89
* 1 14631
+ 14636 10328
= 17 14637
imp 14638 89
all 14639
imp 14640 89
imp 14641 89
imp 14635 14642
imp 14643 89
imp 14644 89
imp 14626 14645
imp 14646 89
imp 14647 89
imp 748 14648
imp 14649 89
imp 14650 89
all 14651
imp 14652 89
imp 14653 89
all 14654
imp 14655 89
imp 14618 14656
imp 865 11465
all 14658
all 14659
* 127 1277
s 14661
+ 14662 1
= 14663 874
imp 14664 89
all 14665
imp 14666 89
+ 879 14661
= 17 14668
imp 14669 89
all 14670
imp 14671 89
imp 14672 89
imp 14667 14673
imp 14674 89
imp 14675 89
imp 14660 14676
imp 14677 89
imp 14678 89
imp 748 14679
imp 14680 89
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
all 14685
imp 14686 89
imp 11737 14687
all 14688
spec 902 379 2615
spec 14689 148 14690
spec 14657 253 14691
= 11935 14593
imp 14693 89
all 14694
imp 14695 89
+ 14598 7052
= 17 14697
imp 14698 89
all 14699
imp 14700 89
imp 14701 89
imp 14696 14702
imp 14703 89
imp 14704 89
imp 14590 14705
imp 14706 89
imp 14707 89
imp 748 14708
imp 14709 89
imp 14710 89
all 14711
imp 14712 89
imp 14713 89
all 14714
imp 14715 89
imp 14292 14716
spec 14717 1 2615
mp 11672 14718 2615
mp 14582 14692 14719
subst 14471 14472 14473 14545 14720
subst 14403 14404 163 14441 14721
intro 14722
mp 11673 2615 2615
intro 14724
intro 14725
mp 11675 2615 14726
intro 14727
dne 14728
mp 11673 14723 14729
intro 14730
mp 11672 2615 2615
intro 14732
intro 14733
mp 11675 2615 14734
intro 14735
dne 14736
mp 11672 14731 14737
intro 14738
mp 11676 14739 2615
mp 14367 2615 14740
intro 14741
gen 14742
mp 11678 14327 14743
intro 14744
dne 14745
intro 14746
gen 14747
intro 14748
gen 14749
mp 14127 14264 14750
intro 14751
gen 14752
gen 14753
gen 14754
mp 1276 14086 14755
intro 14756
* 142 527
s 14758
+ 14759 1
= 14760 1166
imp 14761 89
all 14762
imp 14763 89
+ 1171 14758
= 17 14765
imp 14766 89
all 14767
imp 14768 89
imp 14769 89
imp 14764 14770
imp 14771 89
imp 14772 89
imp 1163 14773
imp 14774 89
imp 14775 89
imp 748 14776
imp 14777 89
imp 14778 89
all 14779
imp 14780 89
imp 14781 89
all 14782
imp 14783 89
= 184 1285
imp 14785 89
all 14786
imp 14787 89
imp 14788 1215
all 14789
all 14790
* 8732 5
s 14792
= 577 14793
imp 14794 89
all 14795
imp 14796 89
* 1 14793
+ 14798 142
= 17 14799
imp 14800 89
all 14801
imp 14802 89
imp 14803 89
imp 14797 14804
imp 14805 89
imp 14806 89
imp 14791 14807
imp 14808 89
imp 14809 89
imp 748 14810
imp 14811 89
imp 14812 89
all 14813
imp 14814 89
imp 14815 89
all 14816
imp 14817 89
= 680 14793
imp 14819 89
all 14820
imp 14821 89
+ 14798 127
= 17 14823
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
imp 14822 14828
imp 14829 89
imp 14830 89
imp 14791 14831
imp 14832 89
imp 14833 89
imp 748 14834
imp 14835 89
imp 14836 89
all 14837
imp 14838 89
imp 14839 89
all 14840
imp 14841 89
imp 14842 119
imp 14818 14843
imp 12386 11349
all 14845
all 14846
imp 14847 12405
imp 14848 89
imp 14849 89
imp 748 14850
imp 14851 89
imp 14852 89
all 14853
imp 14854 89
imp 14855 89
all 14856
imp 14857 89
= 680 12391
imp 14859 89
all 14860
imp 14861 89
+ 12396 127
= 17 14863
imp 14864 89
all 14865
imp 14866 89
imp 14867 89
imp 14862 14868
imp 14869 89
imp 14870 89
imp 14847 14871
imp 14872 89
imp 14873 89
imp 748 14874
imp 14875 89
imp 14876 89
all 14877
imp 14878 89
imp 14879 89
all 14880
imp 14881 89
imp 14882 119
imp 14858 14883
all 14884
imp 983 11413
all 14886
all 14887
imp 14888 1054
imp 14889 89
imp 14890 89
imp 748 14891
imp 14892 89
imp 14893 89
all 14894
imp 14895 89
imp 14896 89
all 14897
imp 14898 89
imp 14888 1018
imp 14900 89
imp 14901 89
imp 748 14902
imp 14903 89
imp 14904 89
all 14905
imp 14906 89
imp 14907 89
all 14908
imp 14909 89
imp 14910 119
imp 14899 14911
all 14912
all 14913
spec 1070 127 2615
spec 14914 183 14915
spec 14885 1 14916
spec 14844 1192 14917
mp 1191 14918 2615
s 9907
+ 14920 1
= 14921 14793
imp 14922 89
all 14923
imp 14924 89
+ 14798 9907
= 17 14926
imp 14927 89
all 14928
imp 14929 89
imp 14930 89
imp 14925 14931
imp 14932 89
imp 14933 89
imp 14791 14934
imp 14935 89
imp 14936 89
imp 748 14937
imp 14938 89
imp 14939 89
all 14940
imp 14941 89
imp 14942 89
all 14943
imp 14944 89
imp 11636 14945
imp 698 11349
all 14947
all 14948
imp 14949 849
imp 14950 89
imp 14951 89
imp 748 14952
imp 14953 89
imp 14954 89
all 14955
imp 14956 89
imp 14957 89
all 14958
imp 14959 89
imp 865 11349
all 14961
all 14962
s 10193
+ 14964 1
= 14965 874
imp 14966 89
all 14967
imp 14968 89
+ 879 10193
= 17 14970
imp 14971 89
all 14972
imp 14973 89
imp 14974 89
imp 14969 14975
imp 14976 89
imp 14977 89
imp 14963 14978
imp 14979 89
imp 14980 89
imp 748 14981
imp 14982 89
imp 14983 89
all 14984
imp 14985 89
imp 14986 89
all 14987
imp 14988 89
imp 14960 14989
all 14990
spec 902 127 2615
spec 14991 17 14992
spec 14946 5 14993
mp 1065 14994 2615
mp 14784 14919 14995
intro 14996
intro 14997
gen 14998
gen 14999
gen 15000
gen 15001
mp 1199 14757 15002
intro 15003
= 128 142
imp 15005 89
all 15006
imp 15007 89
imp 15008 387
imp 147 206
imp 15010 89
imp 15009 15011
imp 15012 89
imp 15013 89
all 15014
imp 15015 89
spec 15014 1 2615
intro 2615
mp 1146 2615 15018
mp 132 2615 2615
intro 15020
dne 15021
intro 15022
mp 1147 15019 15023
intro 15024
mp 1150 15017 15025
intro 15026
mp 15016 2615 15027
intro 15028
gen 15029
mp 218 10926 15030
intro 15031
dne 15032
mp 1153 2615 15033
intro 15034
= 3763 5
imp 219 15036
imp 123 5480
imp 15038 89
imp 15037 15039
imp 15040 89
spec 1151 0 2615
= 4394 1
spec 228 5 7741
mp 219 15044 2615
mp 123 15045 2615
add0 1
law 15047
subst 15043 1 5 15046 15048
intro 15049
mp 15037 2615 15050
mp 15038 15051 5532
intro 15052
mp 15041 15042 15053
intro 15054
mp 1153 2615 15055
intro 15056
mp 215 15035 15057
intro 15058
dne 15059
gen 15060
gen 15061
mp 1155 15004 15062
intro 15063
= 5 1142
= 17 1142
imp 11173 1654
imp 15067 89
imp 15068 89
imp 748 15069
imp 15070 89
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
all 15075
imp 15076 89
imp 15077 119
imp 11225 15078
all 15079
spec 9252 51 9253
spec 15080 1 15081
spec 15079 732 15082
= 577 3432
imp 15084 89
all 15085
imp 15086 89
+ 3437 142
= 17 15088
imp 15089 89
all 15090
imp 15091 89
imp 15092 89
imp 15087 15093
imp 15094 89
imp 15095 89
imp 3430 15096
imp 15097 89
imp 15098 89
imp 748 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
imp 15104 89
all 15105
imp 15106 89
imp 1090 776
imp 15108 89
imp 15109 89
imp 748 15110
imp 15111 89
imp 15112 89
all 15113
imp 15114 89
imp 15115 89
all 15116
imp 15117 89
= 1700 735
imp 15119 89
all 15120
imp 15121 89
+ 740 379
= 17 15123
imp 15124 89
all 15125
imp 15126 89
imp 15127 89
imp 15122 15128
imp 15129 89
imp 15130 89
imp 1090 15131
imp 15132 89
imp 15133 89
imp 748 15134
imp 15135 89
imp 15136 89
all 15137
imp 15138 89
imp 15139 89
all 15140
imp 15141 89
imp 1090 940
imp 15143 89
imp 15144 89
imp 748 15145
imp 15146 89
imp 15147 89
all 15148
imp 15149 89
imp 15150 89
all 15151
imp 15152 89
imp 15153 1747
imp 15142 15154
imp 15153 119
imp 1114 15156
all 15157
spec 9252 0 9253
spec 15158 5 15159
spec 15155 51 15160
mp 1114 15161 2615
spec 787 732 2615
mp 15118 15162 15163
subst 15107 5 51 15164 2615
mp 15077 15083 15165
* 51 732
= 15167 1
* 51 3502
= 15169 1
+ 4342 4342
= 15171 1
+ 51 4342
= 15173 231
refl 15173
law 15175
subst 15174 4342 51 4356 15176
+ 1 4342
= 15171 15178
refl 15171
law 15180
subst 15179 4342 51 4356 15181
subst 15172 15173 3502 15177 15182
spec 4363 51 4369
subst 15170 15171 3502 15183 15184
= 15167 55
refl 15167
law 15187
subst 15186 732 3502 3548 15188
subst 15168 15169 3502 15185 15189
subst 15168 3502 732 3759 15190
s 3816
+ 15192 1
= 15193 1640
imp 15194 89
all 15195
imp 15196 89
+ 1645 3816
= 17 15198
imp 15199 89
all 15200
imp 15201 89
imp 15202 89
imp 15197 15203
imp 15204 89
imp 15205 89
imp 11173 15206
imp 15207 89
imp 15208 89
imp 748 15209
imp 15210 89
imp 15211 89
all 15212
imp 15213 89
imp 15214 89
all 15215
imp 15216 89
imp 15153 15217
= 15193 874
imp 15219 89
all 15220
imp 15221 89
+ 879 3816
= 17 15223
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
imp 15222 15228
imp 15229 89
imp 15230 89
imp 3390 15231
imp 15232 89
imp 15233 89
imp 748 15234
imp 15235 89
imp 15236 89
all 15237
imp 15238 89
imp 15239 89
all 15240
imp 15241 89
imp 1128 15242
all 15243
spec 902 732 2615
spec 15244 0 15245
spec 15218 51 15246
mp 15118 15247 15163
subst 15077 15167 732 15191 15248
mp 11197 15166 15249
subst 13612 1 732 15250 14000
subst 13555 1142 1142 12611 15251
subst 6693 208 1142 15252 2615
intro 15253
mp 1129 15254 3660
intro 15255
mp 1128 15256 3665
intro 15257
mp 1134 2615 3670
intro 15259
dne 15260
mp 1132 15258 15261
intro 15262
mp 1114 2615 2615
intro 15264
intro 15265
mp 1134 2615 15266
intro 15267
dne 15268
mp 1114 15263 15269
intro 15270
mp 1135 15271 2615
mp 15066 2615 15272
intro 15273
gen 15274
mp 1137 2615 15275
intro 15276
dne 15277
mp 15065 2615 15278
intro 15279
gen 15280
mp 1140 2615 15281
intro 15282
dne 15283
intro 15284
gen 15285
mp 1145 15064 15286
intro 15287
= 577 1166
imp 15289 89
all 15290
imp 15291 89
+ 1171 142
= 17 15293
imp 15294 89
all 15295
imp 15296 89
imp 15297 89
imp 15292 15298
imp 15299 89
imp 15300 89
imp 1163 15301
imp 15302 89
imp 15303 89
imp 748 15304
imp 15305 89
imp 15306 89
all 15307
imp 15308 89
imp 15309 89
all 15310
imp 15311 89
imp 1191 119
imp 15312 15313
all 15314
all 15315
imp 1069 15316
all 15317
imp 11604 1103
imp 15319 89
imp 15320 89
imp 748 15321
imp 15322 89
imp 15323 89
all 15324
imp 15325 89
imp 15326 89
all 15327
imp 15328 89
imp 11615 119
imp 15329 15330
all 15331
all 15332
ind 1069
imp 14141 952
spec 954 17 2615
spec 15335 1 15336
mp 11615 15337 2615
subst 2092 1 51 15338 3932
spec 15335 5 15336
mp 15329 15340 2615
subst 1747 51 1 15339 15341
intro 15342
intro 15343
gen 15344
gen 15345
mp 15333 15334 15346
= 17 9548
imp 15348 89
imp 11636 15349
imp 15350 89
imp 15351 89
all 15352
imp 11352 2581
imp 15354 89
imp 15355 89
imp 748 15356
imp 15357 89
imp 15358 89
all 15359
imp 15360 89
imp 15361 89
all 15362
imp 15363 89
imp 15364 11674
imp 15365 89
imp 15366 89
all 15367
imp 15368 89
imp 14842 15369
imp 14963 968
imp 15371 89
imp 15372 89
imp 748 15373
imp 15374 89
imp 15375 89
all 15376
imp 15377 89
imp 15378 89
all 15379
imp 15380 89
imp 14910 14294
imp 15382 89
imp 15383 89
all 15384
imp 15385 89
imp 15381 15386
all 15387
spec 1040 127 2615
spec 15388 17 15389
spec 15370 5 15390
mp 15312 15391 2615
= 17 6897
imp 15393 89
imp 15364 15394
imp 15395 89
imp 15396 89
all 15397
imp 11416 2997
imp 15399 89
imp 15400 89
imp 748 15401
imp 15402 89
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
all 15407
imp 15408 89
imp 15409 14294
imp 15410 89
imp 15411 89
all 15412
imp 15413 89
imp 14882 15414
spec 14323 127 14324
spec 15415 5 15416
mp 14818 15417 2615
= 6971 1
mp 15393 2615 2615
intro 15420
intro 15421
mp 15395 2615 15422
intro 15423
dne 15424
subst 2053 17 6897 15425 7879
= 6971 6941
imp 11352 1428
imp 15428 89
imp 15429 89
imp 748 15430
imp 15431 89
imp 15432 89
all 15433
imp 15434 89
imp 15435 89
all 15436
imp 15437 89
= 1700 1287
imp 15439 89
all 15440
imp 15441 89
+ 1292 379
= 17 15443
imp 15444 89
all 15445
imp 15446 89
imp 15447 89
imp 15442 15448
imp 15449 89
imp 15450 89
imp 11416 15451
imp 15452 89
imp 15453 89
imp 748 15454
imp 15455 89
imp 15456 89
all 15457
imp 15458 89
imp 15459 89
all 15460
imp 15461 89
imp 15409 1747
imp 15462 15463
imp 12055 119
imp 11479 15465
all 15466
spec 15467 5 2615
spec 15464 1 15468
= 127 753
imp 15470 89
imp 15438 15471
mp 15438 2615 2615
intro 15473
intro 15474
mp 15472 2615 15475
intro 15476
dne 15477
mp 15438 15469 15478
mp 15364 2615 2615
intro 15480
intro 15481
mp 15395 2615 15482
intro 15483
dne 15484
mp 15364 15479 15485
refl 753
law 15487
subst 15427 5 1 15486 15488
subst 15419 6897 17 15426 15489
mp 15470 2615 2615
intro 15491
intro 15492
mp 15472 2615 15493
intro 15494
dne 15495
subst 5600 753 17 15490 15496
mp 5575 2615 15497
intro 15498
gen 15499
mp 15398 15418 15500
intro 15501
dne 15502
mp 37 2615 15503
intro 15504
gen 15505
mp 15353 15392 15506
intro 15507
dne 15508
intro 15509
intro 15510
gen 15511
gen 15512
intro 15513
gen 15514
mp 15318 15347 15515
gen 15516
mp 1071 15288 15517
intro 15518
imp 15353 89
= 127 6897
imp 15521 89
imp 15364 15522
imp 15523 89
imp 15524 89
all 15525
imp 15526 89
* 578 17
s 15528
= 7 15529
imp 15530 89
all 15531
imp 15532 89
* 1 15529
+ 15534 5
= 127 15535
imp 15536 89
all 15537
imp 15538 89
imp 15539 89
imp 15533 15540
imp 15541 89
imp 15542 89
all 15543
imp 8115 89
all 15545
imp 15546 89
all 15547
spec 350 5 2615
spec 15548 1 15549
spec 348 127 15550
= 142 6941
imp 15552 89
imp 15409 15553
imp 15554 89
imp 15555 89
all 15556
imp 15557 89
spec 15556 1 2615
= 142 741
imp 15560 89
all 15561
imp 15562 89
imp 15563 89
imp 739 15564
imp 15565 89
= 527 333
imp 15567 89
all 15568
imp 15569 89
imp 15570 89
imp 322 15571
imp 15572 89
= 527 1207
imp 15574 89
all 15575
imp 15576 89
imp 15577 89
imp 1206 15578
imp 15579 89
imp 15573 15580
imp 1561 15581
all 15582
all 15583
= 184 1566
imp 15585 89
all 15586
imp 15587 89
+ 1571 17
= 142 15589
imp 15590 89
all 15591
imp 15592 89
imp 15593 89
imp 15588 15594
imp 15595 89
imp 15596 89
imp 15584 15597
imp 15598 89
imp 15599 89
imp 15566 15600
imp 15601 89
imp 15602 89
all 15603
imp 15604 89
spec 15362 17 2615
= 733 8390
imp 15607 89
all 15608
imp 15609 89
+ 8395 51
= 127 15611
imp 15612 89
all 15613
imp 15614 89
imp 15615 89
imp 15610 15616
imp 15617 89
* 756 142
s 15619
= 986 15620
imp 15621 89
all 15622
imp 15623 89
* 1 15620
+ 15625 984
= 379 15626
imp 15627 89
all 15628
imp 15629 89
imp 15630 89
imp 15624 15631
imp 15632 89
imp 819 15633
imp 983 15634
all 15635
all 15636
imp 15637 15543
imp 15638 89
imp 15639 89
imp 15618 15640
imp 15641 89
spec 15603 5 2615
mp 15618 2615 2615
= 680 1285
imp 15645 89
all 15646
imp 15647 89
= 7 399
imp 15649 89
all 15650
imp 15651 89
* 1 399
+ 15653 5
= 527 15654
imp 15655 89
all 15656
imp 15657 89
imp 15658 89
imp 15652 15659
imp 15660 89
* 1451 379
s 15662
= 1202 15663
imp 15664 89
all 15665
imp 15666 89
* 1 15663
+ 15668 1200
= 527 15669
imp 15670 89
all 15671
imp 15672 89
imp 15673 89
imp 15667 15674
imp 15675 89
imp 15661 15676
imp 15648 15677
* 756 527
s 15679
= 11336 15680
imp 15681 89
all 15682
imp 15683 89
* 1 15680
+ 15685 11334
= 534 15686
imp 15687 89
all 15688
imp 15689 89
imp 15690 89
imp 15684 15691
imp 15692 89
imp 543 15693
imp 12386 15694
all 15695
spec 15696 5 2615
spec 15678 1 15697
= 10447 1156
imp 15699 89
all 15700
imp 15701 89
= 10502 5
imp 15703 89
all 15704
imp 15705 89
imp 15706 4545
imp 5625 15707
spec 6360 527 6361
spec 15708 861 15709
mp 983 15710 2615
spec 117 527 2615
mp 15702 15711 15712
mp 1160 15698 15713
mp 819 15714 2615
intro 15715
intro 15716
gen 15717
gen 15718
mp 15637 2615 15719
mp 15542 15720 2615
intro 15721
mp 15639 15644 15722
intro 15723
mp 15642 15643 15724
intro 15725
mp 15605 15606 15726
intro 15727
mp 15364 2615 15728
* 1164 17
s 15730
= 911 15731
imp 15732 89
all 15733
imp 15734 89
* 1 15731
+ 15736 909
= 127 15737
imp 15738 89
all 15739
imp 15740 89
imp 15741 89
imp 15735 15742
imp 15743 89
= 577 15731
imp 15745 89
all 15746
imp 15747 89
+ 15736 142
= 127 15749
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
imp 15748 15754
imp 15755 89
* 8732 127
s 15757
= 1700 15758
imp 15759 89
all 15760
imp 15761 89
* 1 15758
+ 15763 379
= 142 15764
imp 15765 89
all 15766
imp 15767 89
imp 15768 89
imp 15762 15769
imp 15770 89
= 7 15758
imp 15772 89
all 15773
imp 15774 89
+ 15763 5
= 142 15776
imp 15777 89
all 15778
imp 15779 89
imp 15780 89
imp 15775 15781
imp 15782 89
imp 15783 5600
imp 15771 15784
* 8763 142
s 15786
= 184 15787
imp 15788 89
all 15789
imp 15790 89
* 1 15787
+ 15792 17
= 379 15793
imp 15794 89
all 15795
imp 15796 89
imp 15797 89
imp 15791 15798
imp 15799 89
= 7 15787
imp 15801 89
all 15802
imp 15803 89
+ 15792 5
= 379 15805
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
imp 15804 15810
imp 15811 89
imp 15812 119
imp 15800 15813
all 15814
= 184 399
imp 15816 89
all 15817
imp 15818 89
+ 15653 17
= 527 15820
imp 15821 89
all 15822
imp 15823 89
imp 15824 89
imp 15819 15825
imp 15826 89
imp 15661 119
imp 15827 15828
all 15829
all 15830
= 534 477
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
imp 475 15836
imp 15837 89
= 534 632
imp 15839 89
all 15840
imp 15841 89
imp 15842 89
imp 631 15843
imp 15844 89
imp 15845 119
imp 15838 15846
all 15847
all 15848
all 15849
spec 645 17 2615
spec 15850 5 15851
spec 15831 576 15852
spec 15815 127 15853
spec 15785 6897 15854
mp 15756 15855 2615
= 1700 578
imp 15857 89
all 15858
imp 15859 89
= 1923 861
imp 15861 89
all 15862
imp 15863 89
* 861 127
s 15865
= 7 15866
imp 15867 89
all 15868
imp 15869 89
* 1 15866
+ 15871 5
= 142 15872
imp 15873 89
all 15874
imp 15875 89
imp 15876 89
imp 15870 15877
imp 15878 89
= 832 15758
imp 15880 89
all 15881
imp 15882 89
+ 15763 830
= 142 15884
imp 15885 89
all 15886
imp 15887 89
imp 15888 89
imp 15883 15889
imp 15890 89
imp 15879 15891
imp 15864 15892
imp 1160 15634
all 15894
spec 15895 142 2615
spec 15893 1 15896
spec 107 576 2615
mp 15860 15897 15898
mp 15542 15899 2615
mp 15744 15856 15900
mp 15521 15729 15901
intro 15902
mp 15524 15559 15903
intro 15904
mp 15558 2615 15905
intro 15906
gen 15907
mp 15544 15551 15908
intro 15909
dne 15910
intro 15911
mp 967 2615 2615
intro 15913
intro 15914
mp 969 2615 15915
intro 15916
dne 15917
mp 967 15912 15918
intro 15919
mp 868 2615 2615
intro 15921
intro 15922
mp 969 2615 15923
intro 15924
dne 15925
mp 868 15920 15926
intro 15927
mp 970 2615 2615
intro 15929
intro 15930
mp 972 2615 15931
intro 15932
dne 15933
mp 970 15928 15934
intro 15935
mp 972 2615 8307
intro 15937
dne 15938
mp 748 15936 15939
intro 15940
mp 973 15941 2615
mp 15527 2615 15942
intro 15943
gen 15944
mp 975 2615 15945
intro 15946
dne 15947
mp 15520 2615 15948
intro 15949
gen 15950
mp 978 2615 15951
intro 15952
dne 15953
intro 15954
gen 15955
gen 15956
gen 15957
mp 1041 15519 15958
intro 15959
= 5 51
= 17 51
= 577 8390
imp 15963 89
all 15964
imp 15965 89
+ 8395 142
= 127 15967
imp 15968 89
all 15969
imp 15970 89
imp 15971 89
imp 15966 15972
imp 15973 89
imp 8403 6693
imp 15974 15975
= 7 12433
imp 15977 89
all 15978
imp 15979 89
+ 12438 5
= 142 15981
imp 15982 89
all 15983
imp 15984 89
imp 15985 89
imp 15980 15986
imp 15987 89
imp 15988 119
imp 12446 15989
all 15990
= 527 477
imp 15992 89
all 15993
imp 15994 89
imp 15995 89
imp 475 15996
imp 15997 89
= 527 632
imp 15999 89
all 16000
imp 16001 89
imp 16002 89
imp 631 16003
imp 16004 89
imp 16005 119
imp 15998 16006
all 16007
all 16008
all 16009
spec 645 5 2615
spec 16010 1 16011
spec 643 0 16012
spec 15991 17 16013
spec 15976 51 16014
mp 939 16015 2615
mp 748 16016 2615
intro 16017
mp 939 2615 2615
intro 16019
intro 16020
mp 941 2615 16021
intro 16022
dne 16023
mp 939 16018 16024
intro 16025
mp 927 2615 2615
intro 16027
intro 16028
mp 941 2615 16029
intro 16030
dne 16031
mp 927 16026 16032
intro 16033
mp 942 2615 2615
intro 16035
intro 16036
mp 944 2615 16037
intro 16038
dne 16039
mp 942 16034 16040
intro 16041
mp 944 2615 8307
intro 16043
dne 16044
mp 748 16042 16045
intro 16046
mp 945 16047 2615
mp 15962 2615 16048
intro 16049
gen 16050
mp 947 2615 16051
intro 16052
dne 16053
mp 15961 2615 16054
intro 16055
gen 16056
mp 950 2615 16057
intro 16058
dne 16059
intro 16060
gen 16061
gen 16062
mp 955 15960 16063
intro 16064
imp 979 89
all 16066
imp 16067 89
imp 906 16068
all 16069
imp 951 89
all 16071
imp 16072 89
ind 906
spec 16071 51 2615
mp 787 16075 11324
intro 16076
mp 16073 16074 16077
imp 1191 89
all 16079
imp 16080 89
spec 16079 1396 2615
* 127 527
s 16083
+ 16084 1
= 16085 1166
imp 16086 89
all 16087
imp 16088 89
+ 1171 16083
= 17 16090
imp 16091 89
all 16092
imp 16093 89
imp 16094 89
imp 16089 16095
imp 16096 89
imp 16097 89
imp 1163 16098
imp 16099 89
imp 16100 89
imp 748 16101
imp 16102 89
imp 16103 89
all 16104
imp 16105 89
imp 16106 89
all 16107
imp 16108 89
imp 1029 16109
= 14921 874
imp 16111 89
all 16112
imp 16113 89
+ 879 9907
= 17 16115
imp 16116 89
all 16117
imp 16118 89
imp 16119 89
imp 16114 16120
imp 16121 89
imp 16122 89
imp 11647 16123
imp 16124 89
imp 16125 89
imp 748 16126
imp 16127 89
imp 16128 89
all 16129
imp 16130 89
imp 16131 89
all 16132
imp 16133 89
imp 1229 16134
all 16135
spec 902 17 2615
spec 16136 5 16137
spec 16110 1 16138
mp 860 16139 2615
mp 899 16082 16140
intro 16141
mp 16081 2615 16142
intro 16143
gen 16144
mp 905 2615 16145
intro 16146
dne 16147
intro 16148
gen 16149
mp 16070 16078 16150
gen 16151
mp 908 16065 16152
intro 16153
* 379 534
s 16155
+ 16156 1
= 16157 14793
imp 16158 89
all 16159
imp 16160 89
+ 14798 16155
= 17 16162
imp 16163 89
all 16164
imp 16165 89
imp 16166 89
imp 16161 16167
imp 16168 89
imp 16169 89
imp 14791 16170
imp 16171 89
imp 16172 89
imp 748 16173
imp 16174 89
imp 16175 89
all 16176
imp 16177 89
imp 16178 89
all 16179
imp 16180 89
imp 8471 340
imp 14788 16182
all 16183
all 16184
imp 16185 89
imp 16169 16186
imp 16187 89
imp 16188 89
all 16189
imp 16190 89
imp 16191 89
all 16192
imp 543 340
imp 12386 16194
all 16195
all 16196
imp 16197 89
imp 14870 16198
imp 16199 89
imp 16200 89
all 16201
imp 16202 89
imp 16203 89
all 16204
imp 16205 89
* 17 142
= 795 707
imp 16208 89
all 16209
imp 16210 89
imp 16211 89
imp 704 16212
imp 16213 89
imp 16214 340
imp 698 16215
all 16216
all 16217
imp 16218 89
imp 694 16219
imp 16220 89
imp 16221 89
all 16222
imp 16223 89
imp 16224 89
all 16225
imp 16226 89
all 16227
all 16228
spec 730 5 2615
spec 16229 1 16230
spec 728 298 16231
spec 16206 16207 16232
* 527 705
s 16234
+ 16235 1
= 16236 12391
imp 16237 89
all 16238
imp 16239 89
+ 12396 16234
= 17 16241
imp 16242 89
all 16243
imp 16244 89
imp 16245 89
imp 16240 16246
imp 16247 89
imp 16248 89
imp 14847 16249
imp 16250 89
imp 16251 89
imp 748 16252
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
imp 16257 89
all 16258
imp 16259 89
imp 1330 11413
all 16261
all 16262
* 534 795
s 16264
+ 16265 1
= 16266 1336
imp 16267 89
all 16268
imp 16269 89
+ 1341 16264
= 17 16271
imp 16272 89
all 16273
imp 16274 89
imp 16275 89
imp 16270 16276
imp 16277 89
imp 16278 89
imp 16263 16279
imp 16280 89
imp 16281 89
imp 748 16282
imp 16283 89
imp 16284 89
all 16285
imp 16286 89
imp 16287 89
all 16288
imp 16289 89
= 379 11341
imp 16291 89
all 16292
imp 16293 89
imp 16294 89
imp 11340 16295
imp 16296 89
imp 8115 16297
imp 12386 16298
all 16299
all 16300
= 127 16241
imp 16302 89
all 16303
imp 16304 89
imp 16305 89
imp 16240 16306
imp 16307 89
imp 16308 89
imp 16301 16309
imp 16310 89
imp 16311 89
imp 8108 16312
imp 16313 89
imp 16314 89
all 16315
imp 16316 89
spec 16288 5 2615
spec 16315 1 2615
= 231 861
imp 16320 89
all 16321
imp 16322 89
= 231 1156
imp 16324 89
all 16325
imp 16326 89
imp 12494 8403
imp 16327 16328
spec 16184 0 2615
spec 16329 51 16330
spec 235 379 2615
mp 16323 16331 16332
mp 12467 16333 2615
mp 748 2615 16334
= 5 534
imp 16336 89
* 756 379
s 16338
= 1202 16339
imp 16340 89
all 16341
imp 16342 89
* 1 16339
+ 16344 1200
= 527 16345
imp 16346 89
all 16347
imp 16348 89
imp 16349 89
imp 16343 16350
imp 16351 89
+ 756 1
= 16353 1285
imp 16354 89
all 16355
imp 16356 89
+ 1451 1
= 16358 1485
imp 16359 89
all 16360
imp 16361 89
* 1451 527
s 16363
= 7 16364
imp 16365 89
all 16366
imp 16367 89
* 1 16364
+ 16369 5
= 534 16370
imp 16371 89
all 16372
imp 16373 89
imp 16374 89
imp 16368 16375
imp 16376 89
= 7 1453
imp 16378 89
all 16379
imp 16380 89
+ 1458 5
= 379 16382
imp 16383 89
all 16384
imp 16385 89
imp 16386 89
imp 16381 16387
imp 16388 89
imp 16377 16389
imp 16362 16390
imp 714 8471
imp 1330 16392
all 16393
spec 16394 6 2615
spec 16391 8871 16395
= 16358 6
imp 16397 89
all 16398
imp 16399 89
imp 4545 16400
spec 190 6 2615
spec 16401 534 16402
mp 1561 16403 2615
mp 16357 16396 16404
= 11336 16364
imp 16406 89
all 16407
imp 16408 89
+ 16369 11334
= 534 16410
imp 16411 89
all 16412
imp 16413 89
imp 16414 89
imp 16409 16415
imp 16416 89
imp 12553 16417
imp 5651 16418
* 756 534
s 16420
= 11400 16421
imp 16422 89
all 16423
imp 16424 89
* 1 16421
+ 16426 11398
= 705 16427
imp 16428 89
all 16429
imp 16430 89
imp 16431 89
imp 16425 16432
imp 16433 89
imp 714 16434
imp 1281 16435
all 16436
spec 16437 5 2615
spec 16419 1 16438
mp 1561 16439 2615
all 16394
imp 12771 805
all 16442
all 16443
= 680 1485
imp 16445 89
all 16446
imp 16447 89
imp 639 12553
imp 16448 16449
imp 16444 16450
* 183 795
s 16452
= 7 16453
imp 16454 89
all 16455
imp 16456 89
* 1 16453
+ 16458 5
= 1277 16459
imp 16460 89
all 16461
imp 16462 89
imp 16463 89
imp 16457 16464
imp 16465 89
imp 16466 714
imp 12814 16467
all 16468
all 16469
imp 8471 714
imp 1330 16471
imp 16470 16472
all 16473
* 183 1277
s 16475
= 7 16476
imp 16477 89
all 16478
imp 16479 89
* 1 16476
+ 16481 5
= 1477 16482
imp 16483 89
all 16484
imp 16485 89
imp 16486 89
imp 16480 16487
imp 16488 89
imp 16489 804
imp 526 16490
all 16491
all 16492
imp 543 804
imp 812 16494
imp 16493 16495
all 16496
all 16497
* 183 1477
s 16499
= 7 16500
imp 16501 89
all 16502
imp 16503 89
* 1 16500
+ 16505 5
= 1928 16506
imp 16507 89
all 16508
imp 16509 89
imp 16510 89
imp 16504 16511
imp 16512 89
= 1277 536
imp 16514 89
all 16515
imp 16516 89
imp 16517 89
imp 533 16518
imp 16519 89
imp 16513 16520
imp 526 16521
all 16522
all 16523
= 705 658
imp 16525 89
all 16526
imp 16527 89
imp 16528 89
imp 656 16529
imp 16530 89
imp 16531 16466
imp 812 16532
imp 16524 16533
all 16534
all 16535
all 16536
* 183 1928
s 16538
= 7 16539
imp 16540 89
all 16541
imp 16542 89
* 1 16539
+ 16544 5
= 2648 16545
imp 16546 89
all 16547
imp 16548 89
imp 16549 89
imp 16543 16550
imp 16551 89
imp 16552 543
imp 526 16553
all 16554
all 16555
imp 819 16489
imp 812 16557
imp 16556 16558
all 16559
all 16560
all 16561
all 16562
= 2740 797
imp 16564 89
all 16565
imp 16566 89
imp 16567 89
imp 794 16568
imp 16569 89
imp 16570 543
imp 526 16571
all 16572
all 16573
= 1928 536
imp 16575 89
all 16576
imp 16577 89
imp 16578 89
imp 533 16579
imp 16580 89
imp 819 16581
imp 812 16582
imp 16574 16583
all 16584
all 16585
all 16586
all 16587
all 16588
spec 828 379 2615
spec 16589 142 16590
spec 16563 127 16591
spec 16537 17 16592
spec 16498 1156 16593
spec 16474 5 16594
spec 16451 1 16595
mp 16441 16596 2615
mp 14788 16597 2615
mp 340 16598 2615
mp 8471 16440 16599
mp 16352 16405 16600
intro 16601
= 25 705
imp 16603 89
all 16604
imp 16605 89
imp 2154 4545
imp 136 16607
spec 225 5 2615
spec 16608 534 16609
= 680 6
imp 16611 89
all 16612
imp 16613 89
imp 16614 136
spec 267 5 2615
spec 16615 534 16616
mp 14788 16617 2615
mp 16606 16610 16618
mp 16337 16619 2615
mp 1561 16602 16620
mp 1214 2615 16621
intro 16622
* 17 1277
s 16624
+ 16625 1
s 6
* 16627 142
s 16628
= 16626 16629
imp 16630 89
all 16631
imp 16632 89
* 1 16629
+ 16634 16624
= 379 16635
imp 16636 89
all 16637
imp 16638 89
imp 16639 89
imp 16633 16640
imp 16641 89
subst 2072 5 534 2615 3192
* 12775 142
s 16644
= 11336 16645
imp 16646 89
all 16647
imp 16648 89
* 1 16645
+ 16650 11334
= 379 16651
imp 16652 89
all 16653
imp 16654 89
imp 16655 89
imp 16649 16656
imp 16657 89
* 1285 127
s 16659
= 7 16660
imp 16661 89
all 16662
imp 16663 89
* 1 16660
+ 16665 5
= 142 16666
imp 16667 89
all 16668
imp 16669 89
imp 16670 89
imp 16664 16671
imp 16672 89
= 2735 16660
imp 16674 89
all 16675
imp 16676 89
+ 16665 534
= 142 16678
imp 16679 89
all 16680
imp 16681 89
imp 16682 89
imp 16677 16683
imp 16684 89
* 1485 142
s 16686
= 2818 16687
imp 16688 89
all 16689
imp 16690 89
* 1 16687
+ 16692 705
= 379 16693
imp 16694 89
all 16695
imp 16696 89
imp 16697 89
imp 16691 16698
imp 16699 89
= 7 16687
imp 16701 89
all 16702
imp 16703 89
+ 16692 5
= 379 16705
imp 16706 89
all 16707
imp 16708 89
imp 16709 89
imp 16704 16710
imp 16711 89
imp 16712 7626
imp 16700 16713
* 1326 379
s 16715
= 184 16716
imp 16717 89
all 16718
imp 16719 89
* 1 16716
+ 16721 17
= 527 16722
imp 16723 89
all 16724
imp 16725 89
imp 16726 89
imp 16720 16727
imp 16728 89
= 7 16716
imp 16730 89
all 16731
imp 16732 89
+ 16721 5
= 527 16734
imp 16735 89
all 16736
imp 16737 89
imp 16738 89
imp 16733 16739
imp 16740 89
imp 16741 119
imp 16729 16742
all 16743
spec 12557 534 12578
spec 16744 527 16745
spec 16714 1 16746
* 1285 379
s 16748
= 2735 16749
imp 16750 89
all 16751
imp 16752 89
* 1 16749
+ 16754 534
= 527 16755
imp 16756 89
all 16757
imp 16758 89
imp 16759 89
imp 16753 16760
imp 16761 89
= 2818 1285
imp 16763 89
all 16764
imp 16765 89
= 2908 1485
imp 16767 89
all 16768
imp 16769 89
* 1485 527
s 16771
= 7 16772
imp 16773 89
all 16774
imp 16775 89
* 1 16772
+ 16777 5
= 534 16778
imp 16779 89
all 16780
imp 16781 89
imp 16782 89
imp 16776 16783
imp 16784 89
imp 16785 16712
imp 16770 16786
spec 16394 534 2615
spec 16787 527 16788
spec 107 1156 2615
mp 16766 16789 16790
mp 16762 16791 2615
mp 16685 16747 16792
= 184 440
imp 16794 89
all 16795
imp 16796 89
* 1 440
+ 16798 17
= 379 16799
imp 16800 89
all 16801
imp 16802 89
imp 16803 89
imp 16797 16804
imp 16805 89
subst 16806 5 534 2615 2615
mp 16673 16793 16807
subst 16658 527 1 16808 2615
subst 16642 534 5 16643 16809
mp 1214 2615 16810
intro 16811
mp 16337 16623 16812
intro 16813
dne 16814
intro 16815
intro 16816
gen 16817
gen 16818
mp 14791 2615 16819
mp 16169 16820 2615
intro 16821
mp 16172 16335 16822
intro 16823
mp 16175 16319 16824
intro 16825
mp 16317 16318 16826
intro 16827
intro 16828
mp 16185 2615 2615
intro 16830
intro 16831
mp 16187 2615 16832
intro 16833
dne 16834
mp 16185 16829 16835
intro 16836
mp 16169 2615 2615
intro 16838
intro 16839
mp 16187 2615 16840
intro 16841
dne 16842
mp 16169 16837 16843
intro 16844
mp 16188 16845 2615
mp 16290 2615 16846
intro 16847
gen 16848
mp 16190 2615 16849
intro 16850
dne 16851
mp 16260 2615 16852
intro 16853
gen 16854
mp 16193 16233 16855
intro 16856
dne 16857
intro 16858
mp 694 2615 2615
intro 16860
intro 16861
mp 850 2615 16862
intro 16863
dne 16864
mp 694 16859 16865
intro 16866
mp 848 2615 2615
intro 16868
intro 16869
mp 850 2615 16870
intro 16871
dne 16872
mp 848 16867 16873
intro 16874
mp 851 2615 2615
intro 16876
intro 16877
mp 853 2615 16878
intro 16879
dne 16880
mp 851 16875 16881
intro 16882
mp 853 2615 8307
intro 16884
dne 16885
mp 748 16883 16886
intro 16887
mp 854 16888 2615
mp 16181 2615 16889
intro 16890
gen 16891
mp 856 2615 16892
intro 16893
dne 16894
mp 14784 2615 16895
intro 16896
gen 16897
mp 859 2615 16898
intro 16899
dne 16900
intro 16901
gen 16902
gen 16903
gen 16904
mp 903 16154 16905
intro 16906
* 298 534
s 16908
= 7 16909
imp 16910 89
all 16911
imp 16912 89
* 1 16909
+ 16914 5
= 705 16915
imp 16916 89
all 16917
imp 16918 89
imp 16919 89
imp 16913 16920
imp 16921 89
imp 16922 89
all 16923
imp 804 89
all 16925
imp 16926 89
= 1277 333
imp 16928 89
all 16929
imp 16930 89
imp 16931 89
imp 322 16932
imp 16933 89
imp 16934 89
all 16935
imp 16936 89
all 16937
spec 350 527 2615
spec 16938 379 16939
spec 16927 5 16940
= 184 16909
imp 16942 89
all 16943
imp 16944 89
+ 16914 17
= 705 16946
imp 16947 89
all 16948
imp 16949 89
imp 16950 89
imp 16945 16951
imp 16952 89
* 576 705
s 16954
= 7 16955
imp 16956 89
all 16957
imp 16958 89
* 1 16955
+ 16960 5
= 795 16961
imp 16962 89
all 16963
imp 16964 89
imp 16965 89
imp 16959 16966
imp 16967 89
* 576 527
s 16969
= 184 16970
imp 16971 89
all 16972
imp 16973 89
* 1 16970
+ 16975 17
= 534 16976
imp 16977 89
all 16978
imp 16979 89
imp 16980 89
imp 16974 16981
imp 16982 89
= 7 16970
imp 16984 89
all 16985
imp 16986 89
+ 16975 5
= 534 16988
imp 16989 89
all 16990
imp 16991 89
imp 16992 89
imp 16987 16993
imp 16994 89
imp 16995 119
imp 16983 16996
* 578 534
s 16998
= 184 16999
imp 17000 89
all 17001
imp 17002 89
* 1 16999
+ 17004 17
= 705 17005
imp 17006 89
all 17007
imp 17008 89
imp 17009 89
imp 17003 17010
imp 17011 89
= 7 16999
imp 17013 89
all 17014
imp 17015 89
+ 17004 5
= 705 17017
imp 17018 89
all 17019
imp 17020 89
imp 17021 89
imp 17016 17022
imp 17023 89
imp 17024 119
imp 17012 17025
all 17026
spec 9027 17 9048
spec 17027 1 17028
spec 16997 5 17029
imp 16968 16995
imp 5583 17031
imp 698 16467
all 17033
spec 17034 17 2615
spec 17032 1 17035
mp 5252 17036 2615
mp 16922 17037 2615
mp 15661 17030 17038
mp 15827 17039 2615
subst 16968 1 5 17040 2615
mp 16953 2615 17041
intro 17042
gen 17043
mp 16924 16941 17044
intro 17045
dne 17046
intro 17047
intro 17048
intro 17049
gen 17050
gen 17051
gen 17052
gen 17053
gen 17054
gen 17055
gen 17056
mp 829 16907 17057
intro 17058
= 51 741
imp 17060 89
all 17061
imp 17062 89
imp 17063 89
imp 739 17064
imp 17065 89
= 51 333
imp 17067 89
all 17068
imp 17069 89
imp 17070 89
imp 322 17071
imp 17072 89
s 9561
+ 17074 1
= 17075 758
imp 17076 89
all 17077
imp 17078 89
+ 763 9561
= 51 17080
imp 17081 89
all 17082
imp 17083 89
imp 17084 89
imp 17079 17085
imp 17086 89
imp 17073 17087
imp 752 17088
all 17089
all 17090
imp 17066 89
imp 17091 17092
imp 17093 89
imp 17094 89
imp 17066 17095
imp 17096 89
imp 17097 89
all 17098
imp 17099 89
spec 785 51 2615
s 4342
= 733 17102
imp 17103 89
all 17104
imp 17105 89
* 1 17102
+ 17107 51
= 51 17108
imp 17109 89
all 17110
imp 17111 89
imp 17112 89
imp 17106 17113
imp 17114 89
* 183 51
s 17116
= 7 17117
imp 17118 89
all 17119
imp 17120 89
* 1 17117
+ 17122 5
= 51 17123
imp 17124 89
all 17125
imp 17126 89
imp 17127 89
imp 17121 17128
imp 17129 89
s 1192
+ 17131 1
* 756 51
s 17133
= 17132 17134
imp 17135 89
all 17136
imp 17137 89
* 1 17134
+ 17139 1192
= 51 17140
imp 17141 89
all 17142
imp 17143 89
imp 17144 89
imp 17138 17145
imp 17146 89
imp 17130 17147
imp 752 17148
all 17149
all 17150
imp 17115 89
imp 17151 17152
imp 17153 89
imp 17154 89
imp 17115 17155
imp 17156 89
spec 17098 51 2615
= 3752 17102
spec 17104 0 2615
= 1 17102
= 17102 1
= 17102 208
refl 17102
law 17164
subst 17163 4342 51 4356 17165
subst 17162 732 3502 3548 17166
subst 17161 17102 3502 17167 17165
subst 3755 3502 17102 17168 3768
mp 17159 17160 17169
intro 17170
mp 17106 2615 17171
* 0 17102
+ 17173 51
= 51 17174
spec 17110 0 2615
= 1 17174
= 17174 1
+ 0 51
spec 3 51 2615
= 17174 3482
= 17173 1
* 0 3502
spec 49 3502 2615
= 17173 48
refl 17173
law 17186
subst 17185 17102 3502 17167 17187
subst 17182 17183 0 17184 17188
refl 17174
law 17190
subst 17181 17173 0 17189 17191
subst 17178 17179 51 17180 17192
subst 17177 17174 51 17193 17191
mp 17175 17176 17194
intro 17195
mp 17112 17172 17196
intro 17197
mp 17115 2615 17198
= 2 17
imp 17200 89
all 17201
imp 17202 89
= 680 0
imp 17204 89
all 17205
imp 17206 89
imp 112 4545
imp 17207 17208
spec 6360 0 6361
spec 17209 5 17210
mp 752 17211 2615
spec 112 5 2615
mp 17203 17212 17213
mp 6443 6444 17214
intro 17215
dne 17216
intro 17217
intro 17218
gen 17219
gen 17220
mp 17151 2615 17221
mp 17115 17222 17198
intro 17223
mp 17154 17199 17224
intro 17225
mp 17157 17158 17226
intro 17227
mp 17100 17101 17228
intro 17229
gen 17230
mp 788 17059 17231
intro 17232
imp 378 283
imp 244 17234
all 17235
= 6588 5
imp 17237 89
all 17238
imp 17239 89
imp 17240 89
imp 17236 17241
imp 17242 89
imp 17243 89
imp 244 17244
imp 17245 89
imp 17246 89
all 17247
+ 527 127
+ 17249 1
= 17250 5
imp 17251 89
all 17252
imp 17253 89
imp 17254 89
imp 286 17255
imp 17256 89
imp 17257 89
imp 244 17258
imp 17259 89
imp 17260 89
all 17261
imp 17262 89
spec 296 128 2615
spec 17263 5 17264
imp 804 340
imp 983 17266
all 17267
all 17268
imp 17269 89
imp 1053 17270
imp 17271 89
imp 17272 89
all 17273
imp 17274 89
imp 17275 89
all 17276
imp 17277 89
imp 714 665
imp 698 17279
all 17280
all 17281
imp 17282 89
all 17283
= 8 379
imp 17285 89
all 17286
imp 17287 89
imp 17288 283
imp 244 17289
all 17290
imp 804 665
imp 983 17292
all 17293
all 17294
imp 17295 89
all 17296
imp 17297 89
imp 2942 17298
imp 17291 17299
imp 244 17300
imp 16466 665
imp 526 17302
all 17303
all 17304
imp 17305 89
all 17306
imp 17307 89
imp 13030 17308
imp 286 17309
imp 244 17310
all 17311
= 1477 536
imp 17313 89
all 17314
imp 17315 89
imp 17316 89
imp 533 17317
imp 17318 89
imp 17319 665
imp 526 17320
all 17321
all 17322
imp 17323 89
all 17324
imp 17325 89
imp 15706 17326
imp 286 17327
imp 244 17328
all 17329
all 17330
spec 678 142 2615
spec 17331 127 17332
spec 17312 17 17333
spec 17301 1 17334
mp 244 17335 2615
mp 17236 17336 2615
= 2933 6587
imp 17338 89
all 17339
imp 17340 89
= 2938 17249
imp 17342 89
all 17343
imp 17344 89
imp 17254 2942
imp 17345 17346
spec 13033 6576 13034
spec 17347 1 17348
= 6576 6576
spec 17339 5 2615
refl 6576
law 17352
mp 17350 17351 17353
intro 17354
mp 17341 17349 17355
mp 17240 17356 2615
mp 6575 17337 17357
imp 16466 340
imp 1561 17359
all 17360
all 17361
imp 17362 89
imp 1712 17363
imp 17364 89
imp 17365 89
all 17366
imp 17367 89
imp 17368 89
all 17369
imp 17370 89
* 578 127
s 17372
= 577 17373
imp 17374 89
all 17375
imp 17376 89
* 1 17373
+ 17378 142
= 5 17379
imp 17380 89
all 17381
imp 17382 89
imp 17383 89
imp 17377 17384
imp 17385 89
= 142 8464
imp 17387 89
all 17388
imp 17389 89
imp 17390 89
imp 8462 17391
imp 17392 89
= 127 8464
imp 17394 89
all 17395
imp 17396 89
imp 17397 89
imp 8462 17398
imp 17399 89
imp 17393 17400
imp 983 17401
all 17402
all 17403
imp 17404 89
imp 17386 17405
imp 17406 89
imp 17407 89
all 17408
imp 17288 431
imp 244 17410
all 17411
imp 7502 512
imp 244 17413
all 17414
* 861 142
s 17416
= 184 17417
imp 17418 89
all 17419
imp 17420 89
* 1 17417
+ 17422 17
= 5 17423
imp 17424 89
all 17425
imp 17426 89
imp 17427 89
imp 17421 17428
imp 17429 89
= 379 536
imp 17431 89
all 17432
imp 17433 89
imp 17434 89
imp 533 17435
imp 17436 89
imp 17437 550
imp 1561 17438
all 17439
all 17440
imp 17441 89
imp 17430 17442
imp 17443 89
imp 17444 89
all 17445
imp 17446 89
imp 279 17447
imp 17415 17448
imp 508 17449
imp 279 383
imp 244 17451
all 17452
= 5 15820
imp 17454 89
all 17455
imp 17456 89
imp 17457 89
imp 15819 17458
imp 17459 89
= 527 707
imp 17461 89
all 17462
imp 17463 89
imp 17464 89
imp 704 17465
imp 17466 89
= 127 707
imp 17468 89
all 17469
imp 17470 89
imp 17471 89
imp 704 17472
imp 17473 89
imp 17467 17474
imp 526 17475
all 17476
all 17477
imp 17478 89
imp 17460 17479
imp 17480 89
imp 17481 89
all 17482
imp 17483 89
imp 378 17484
imp 17453 17485
imp 374 17486
all 17487
spec 566 1 2615
spec 565 5 17489
spec 17488 127 17490
spec 17450 17 17491
mp 240 17492 2615
mp 17412 17493 2615
= 17250 17
imp 17495 89
all 17496
imp 17497 89
= 128 17249
imp 17499 89
all 17500
imp 17501 89
+ 534 142
= 143 17503
imp 17504 89
all 17505
imp 17506 89
+ 17503 1
= 17508 5
imp 17509 89
all 17510
imp 17511 89
imp 17512 650
imp 17507 17513
spec 12221 6587 12222
spec 17514 5 17515
= 6466 6587
spec 17500 379 2615
spec 6367 379 6368
mp 17517 17518 17519
intro 17520
mp 17502 17516 17521
mp 17498 17522 2615
mp 132 17494 17523
imp 16489 340
imp 1409 17525
all 17526
all 17527
imp 17528 89
imp 8168 17529
imp 17530 89
imp 17531 89
all 17532
imp 17533 89
imp 17534 89
all 17535
imp 17536 89
spec 17535 1 2615
imp 804 17400
imp 983 17539
all 17540
all 17541
imp 17542 89
imp 17386 17543
imp 17544 89
spec 17366 17 2615
mp 17386 2615 2615
= 379 12546
imp 17548 89
all 17549
imp 17550 89
imp 17551 89
imp 12545 17552
imp 17553 89
= 142 12546
imp 17555 89
all 17556
imp 17557 89
imp 17558 89
imp 12545 17559
imp 17560 89
imp 17554 17561
imp 5625 17562
= 379 707
imp 17564 89
all 17565
imp 17566 89
imp 17567 89
imp 704 17568
imp 17569 89
imp 17467 17570
imp 1409 17571
all 17572
spec 17573 5 2615
spec 17563 1 17574
mp 983 17575 2615
imp 8820 17554
imp 5625 17577
imp 16489 17467
imp 1409 17579
all 17580
spec 17581 5 2615
spec 17578 1 17582
mp 983 17583 2615
mp 804 17584 2615
mp 17393 17576 17585
intro 17586
intro 17587
gen 17588
gen 17589
mp 17542 17547 17590
intro 17591
mp 17545 17546 17592
intro 17593
mp 17368 17538 17594
intro 17595
intro 17596
mp 17404 2615 2615
intro 17598
intro 17599
mp 17406 2615 17600
intro 17601
dne 17602
mp 17404 17597 17603
intro 17604
intro 17547
intro 17606
mp 17406 2615 17607
intro 17608
dne 17609
mp 17386 17605 17610
intro 17611
mp 17407 17612 2615
mp 17537 2615 17613
intro 17614
gen 17615
mp 17409 17524 17616
intro 17617
dne 17618
mp 17371 2615 17619
intro 17620
gen 17621
mp 17284 17358 17622
intro 17623
dne 17624
intro 17625
mp 17240 2615 2615
intro 17627
intro 17628
mp 17242 2615 17629
intro 17630
dne 17631
mp 17240 17626 17632
intro 17633
mp 17236 2615 2615
intro 17635
intro 17636
mp 17242 2615 17637
intro 17638
dne 17639
mp 17236 17634 17640
intro 17641
mp 17243 2615 2615
intro 17643
intro 17644
mp 17245 2615 17645
intro 17646
dne 17647
mp 17243 17642 17648
intro 17649
mp 244 2615 2615
intro 17651
intro 17652
mp 17245 2615 17653
intro 17654
dne 17655
mp 244 17650 17656
intro 17657
mp 17246 17658 2615
mp 17278 2615 17659
intro 17660
gen 17661
mp 17248 17265 17662
intro 17663
dne 17664
gen 17665
gen 17666
gen 17667
gen 17668
mp 731 17233 17669
intro 17670
imp 714 17400
imp 4948 17672
all 17673
all 17674
imp 17675 89
all 17676
imp 17677 89
imp 279 17678
all 17679
= 25 17
imp 17681 89
all 17682
imp 17683 89
spec 17679 5 2615
spec 107 5 2615
mp 17684 17685 17686
intro 17687
= 184 576
imp 17689 89
all 17690
imp 17691 89
imp 17692 17672
all 17693
all 17694
imp 17695 89
all 17696
imp 17697 89
imp 438 17698
imp 17679 17699
all 17700
imp 752 666
all 17702
all 17703
imp 17704 89
all 17705
imp 17706 89
imp 17203 17707
ind 17679
= 0 333
imp 17710 89
all 17711
imp 17712 89
imp 17713 89
imp 322 17714
imp 17715 89
imp 8471 17716
imp 752 17717
all 17718
all 17719
spec 17705 0 2615
mp 17720 17721 17221
intro 17722
intro 17723
mp 17708 17709 17724
mp 279 2615 2615
imp 804 550
imp 3357 17727
all 17728
all 17729
imp 17730 89
all 17731
imp 17732 89
imp 12553 89
all 17734
imp 714 89
all 17736
imp 17737 89
= 795 333
imp 17739 89
all 17740
imp 17741 89
imp 17742 89
imp 322 17743
imp 17744 89
imp 17745 89
all 17746
imp 17747 89
all 17748
spec 350 379 2615
spec 17749 142 17750
spec 17738 5 17751
imp 16466 17474
imp 865 17753
all 17754
all 17755
imp 17756 89
all 17757
imp 17758 89
= 5 8596
imp 17760 89
all 17761
imp 17762 89
imp 17763 89
imp 8595 17764
imp 17765 89
imp 17570 17474
imp 698 17767
all 17768
all 17769
imp 17770 89
imp 17766 17771
imp 17772 89
imp 17773 89
all 17774
imp 17288 2727
imp 244 17776
all 17777
= 5 12970
imp 17779 89
all 17780
imp 17781 89
imp 17782 89
imp 12969 17783
imp 17784 89
= 527 797
imp 17786 89
all 17787
imp 17788 89
imp 17789 89
imp 794 17790
imp 17791 89
= 127 797
imp 17793 89
all 17794
imp 17795 89
imp 17796 89
imp 794 17797
imp 17798 89
imp 17792 17799
imp 983 17800
all 17801
all 17802
imp 17803 89
imp 17785 17804
imp 17805 89
imp 17806 89
all 17807
imp 17808 89
imp 17288 17809
imp 17778 17810
imp 1622 17811
imp 279 3043
imp 244 17813
all 17814
= 5 16946
imp 17816 89
all 17817
imp 17818 89
imp 17819 89
imp 16945 17820
imp 17821 89
= 534 16459
imp 17823 89
all 17824
imp 17825 89
imp 17826 89
imp 16457 17827
imp 17828 89
= 127 16459
imp 17830 89
all 17831
imp 17832 89
imp 17833 89
imp 16457 17834
imp 17835 89
imp 17829 17836
imp 526 17837
all 17838
all 17839
imp 17840 89
imp 17822 17841
imp 17842 89
imp 17843 89
all 17844
imp 17845 89
imp 7502 17846
imp 17815 17847
imp 5329 17848
all 17849
= 705 536
imp 17851 89
all 17852
imp 17853 89
imp 17854 89
imp 533 17855
imp 17856 89
imp 17857 550
imp 526 17858
all 17859
all 17860
imp 17861 89
imp 522 17862
imp 17863 89
imp 17864 89
all 17865
imp 17866 89
imp 279 17867
imp 515 17868
imp 508 17869
all 17870
all 17871
spec 566 5 2615
spec 17872 127 17873
spec 17850 17 17874
spec 17812 1 17875
mp 374 17876 2615
imp 2961 2727
imp 244 17878
spec 17879 1 2615
mp 244 17880 2615
= 143 527
imp 17882 89
all 17883
imp 17884 89
imp 6575 123
imp 13111 17886
spec 140 1 2615
spec 139 127 17888
spec 17887 379 17889
mp 378 17890 2615
mp 17885 17891 2615
mp 7502 17881 17892
intro 17893
intro 17894
gen 17895
mp 386 17877 17896
= 10447 142
imp 17898 89
all 17899
imp 17900 89
imp 15706 123
imp 16606 17902
spec 139 527 17888
spec 17903 127 17904
* 576 534
s 17906
= 7 17907
imp 17908 89
all 17909
imp 17910 89
* 1 17907
+ 17912 5
= 705 17913
imp 17914 89
all 17915
imp 17916 89
imp 17917 89
imp 17911 17918
imp 17919 89
= 8 705
imp 17921 89
all 17922
imp 17923 89
imp 17920 17924
= 8 795
imp 17926 89
all 17927
imp 17928 89
imp 804 17929
all 17930
= 8 1277
imp 17932 89
all 17933
imp 17934 89
imp 16934 17935
all 17936
all 17937
spec 571 527 2615
spec 17938 379 17939
spec 17931 17 17940
spec 17925 1 17941
mp 12553 17942 2615
mp 2961 17905 17943
mp 17901 17944 2615
mp 378 17897 17945
imp 16489 17799
imp 1160 17947
all 17948
all 17949
imp 17950 89
all 17951
imp 17952 89
spec 17951 1 2615
imp 5281 89
= 680 534
imp 17956 89
all 17957
imp 17958 89
= 527 9016
imp 17960 89
all 17961
imp 17962 89
imp 17963 89
imp 9015 17964
imp 17965 89
= 142 9016
imp 17967 89
all 17968
imp 17969 89
imp 17970 89
imp 9015 17971
imp 17972 89
imp 17966 17973
imp 17959 17974
= 379 16459
imp 17976 89
all 17977
imp 17978 89
imp 17979 89
imp 16457 17980
imp 17981 89
imp 17829 17982
imp 1561 17983
all 17984
spec 17985 5 2615
spec 17975 1 17986
mp 698 17987 2615
* 298 1277
s 17989
= 7 17990
imp 17991 89
all 17992
imp 17993 89
* 1 17990
+ 17995 5
= 1477 17996
imp 17997 89
all 17998
imp 17999 89
imp 18000 89
imp 17994 18001
imp 18002 89
imp 18003 17966
imp 17959 18004
imp 16513 17829
imp 1561 18006
all 18007
spec 18008 5 2615
spec 18005 1 18009
mp 698 18010 2615
mp 16466 18011 2615
mp 17570 17988 18012
intro 18013
= 25 527
imp 18015 89
all 18016
imp 18017 89
spec 16608 379 16609
spec 16615 379 16616
mp 865 18020 2615
mp 18018 18019 18021
mp 17955 18022 2615
mp 698 18014 18023
mp 17474 2615 18024
intro 18025
* 6 705
s 18027
= 184 18028
imp 18029 89
all 18030
imp 18031 89
* 1 18028
+ 18033 17
= 142 18034
imp 18035 89
all 18036
imp 18037 89
imp 18038 89
imp 18032 18039
imp 18040 89
subst 2072 5 379 2615 3192
* 861 795
s 18043
= 7 18044
imp 18045 89
all 18046
imp 18047 89
* 1 18044
+ 18049 5
= 1277 18050
imp 18051 89
all 18052
imp 18053 89
imp 18054 89
imp 18048 18055
imp 18056 89
= 7 12997
imp 18058 89
all 18059
imp 18060 89
+ 13002 5
= 142 18062
imp 18063 89
all 18064
imp 18065 89
imp 18066 89
imp 18061 18067
imp 18068 89
= 577 18044
imp 18070 89
all 18071
imp 18072 89
+ 18049 142
= 1277 18074
imp 18075 89
all 18076
imp 18077 89
imp 18078 89
imp 18073 18079
imp 18080 89
* 1156 1277
s 18082
= 1700 18083
imp 18084 89
all 18085
imp 18086 89
* 1 18083
+ 18088 379
= 1477 18089
imp 18090 89
all 18091
imp 18092 89
imp 18093 89
imp 18087 18094
imp 18095 89
= 7 18083
imp 18097 89
all 18098
imp 18099 89
+ 18088 5
= 1477 18101
imp 18102 89
all 18103
imp 18104 89
imp 18105 89
imp 18100 18106
imp 18107 89
imp 18108 5600
imp 18096 18109
* 1285 1477
s 18111
= 184 18112
imp 18113 89
all 18114
imp 18115 89
* 1 18112
+ 18117 17
= 1928 18118
imp 18119 89
all 18120
imp 18121 89
imp 18122 89
imp 18116 18123
imp 18124 89
= 7 18112
imp 18126 89
all 18127
imp 18128 89
+ 18117 5
= 1928 18130
imp 18131 89
all 18132
imp 18133 89
imp 18134 89
imp 18129 18135
imp 18136 89
imp 18137 119
imp 18125 18138
all 18139
* 298 1928
s 18141
= 184 18142
imp 18143 89
all 18144
imp 18145 89
* 1 18142
+ 18147 17
= 2648 18148
imp 18149 89
all 18150
imp 18151 89
imp 18152 89
imp 18146 18153
imp 18154 89
= 7 18142
imp 18156 89
all 18157
imp 18158 89
+ 18147 5
= 2648 18160
imp 18161 89
all 18162
imp 18163 89
imp 18164 89
imp 18159 18165
imp 18166 89
imp 18167 119
imp 18155 18168
all 18169
all 18170
= 2740 477
imp 18172 89
all 18173
imp 18174 89
imp 18175 89
imp 475 18176
imp 18177 89
= 2740 632
imp 18179 89
all 18180
imp 18181 89
imp 18182 89
imp 631 18183
imp 18184 89
imp 18185 119
imp 18178 18186
all 18187
all 18188
all 18189
spec 645 795 2615
spec 18190 705 18191
spec 18171 379 18192
spec 18140 127 18193
spec 18110 1 18194
mp 18081 18195 2615
mp 18057 18196 2615
subst 18069 127 1 18197 2615
intro 18198
* 6 1277
s 18200
= 184 18201
imp 18202 89
all 18203
imp 18204 89
* 1 18201
+ 18206 17
= 1477 18207
imp 18208 89
all 18209
imp 18210 89
imp 18211 89
imp 18205 18212
imp 18213 89
refl 379
law 18215
subst 7213 379 5 18042 18216
subst 18214 5 379 18217 2615
mp 18057 18199 18218
subst 18041 379 5 18042 18219
mp 17474 2615 18220
intro 18221
mp 17955 18026 18222
intro 18223
dne 18224
intro 18225
intro 18226
gen 18227
gen 18228
mp 17756 17954 18229
intro 18230
intro 18231
mp 17770 2615 2615
intro 18233
intro 18234
mp 17772 2615 18235
intro 18236
dne 18237
mp 17770 18232 18238
intro 18239
mp 17766 2615 2615
intro 18241
intro 18242
mp 17772 2615 18243
intro 18244
dne 18245
mp 17766 18240 18246
intro 18247
mp 17773 18248 2615
mp 17953 2615 18249
intro 18250
gen 18251
mp 17775 17946 18252
intro 18253
dne 18254
mp 17759 2615 18255
intro 18256
gen 18257
mp 17735 17752 18258
intro 18259
dne 18260
mp 17733 2615 18261
intro 18262
gen 18263
mp 17677 17726 18264
intro 18265
dne 18266
intro 18267
imp 201 123
imp 6498 18269
spec 139 208 17888
spec 18270 17 18271
spec 117 1 2615
mp 117 18272 18273
mp 438 18274 2615
mp 279 18268 18275
intro 18276
intro 18277
gen 18278
mp 17701 17725 18279
mp 17680 17688 18280
intro 18281
intro 18282
intro 18283
gen 18284
gen 18285
gen 18286
gen 18287
mp 679 17671 18288
intro 18289
+ 485 5
= 18291 379
imp 18292 89
all 18293
imp 18294 89
imp 18295 89
imp 631 18296
imp 18297 89
+ 485 17
= 18299 379
imp 18300 89
all 18301
imp 18302 89
imp 18303 89
imp 475 18304
imp 18305 89
= 680 8518
imp 18307 89
all 18308
imp 18309 89
* 8518 1
+ 18311 127
= 18312 527
imp 18313 89
all 18314
imp 18315 89
imp 18316 89
imp 18310 18317
imp 18318 89
+ 18311 5
= 18320 527
imp 18321 89
all 18322
imp 18323 89
imp 18324 89
imp 8522 18325
imp 18326 89
imp 18327 1747
imp 18319 18328
* 8605 1
+ 18330 17
= 18331 534
imp 18332 89
all 18333
imp 18334 89
imp 18335 89
imp 12969 18336
imp 18337 89
+ 18330 5
= 18339 534
imp 18340 89
all 18341
imp 18342 89
imp 18343 89
imp 8609 18344
imp 18345 89
imp 18346 119
imp 18338 18347
all 18348
= 602 705
imp 18350 89
all 18351
imp 18352 89
imp 18353 89
imp 601 18354
imp 18355 89
= 304 705
imp 18357 89
all 18358
imp 18359 89
imp 18360 89
imp 302 18361
imp 18362 89
imp 18363 119
imp 18356 18364
all 18365
all 18366
spec 621 142 2615
spec 18367 317 18368
spec 18349 5 18369
spec 18329 1 18370
imp 8531 18327
* 529 1
+ 18373 5
= 18374 534
imp 18375 89
all 18376
imp 18377 89
imp 18378 89
imp 533 18379
imp 18380 89
imp 543 18381
all 18382
= 324 705
imp 18384 89
all 18385
imp 18386 89
imp 18387 89
imp 322 18388
imp 18389 89
imp 12637 18390
all 18391
all 18392
spec 626 142 2615
spec 18393 127 18394
spec 18383 17 18395
spec 18372 5 18396
mp 484 18397 2615
mp 18306 18371 18398
spec 18372 1 18396
mp 639 18400 2615
mp 18298 18399 18401
intro 18402
intro 18403
gen 18404
gen 18405
gen 18406
gen 18407
gen 18408
mp 646 18290 18409
intro 18410
mp 322 2615 2615
intro 18412
intro 18413
mp 339 2615 18414
intro 18415
dne 18416
mp 322 2615 18417
mp 337 2615 2615
intro 18419
intro 18420
mp 339 2615 18421
intro 18422
dne 18423
spec 18301 1 2615
* 443 5
+ 18426 17
= 18427 1
subst 2967 142 333 2615 2969
= 18427 42
= 485 476
spec 66 318 2615
spec 18431 1 18432
refl 324
law 18434
subst 18430 323 332 18433 18435
subst 18428 333 142 18429 18436
mp 325 18425 18437
intro 18438
mp 18303 2615 18439
intro 18440
gen 18441
mp 336 18424 18442
intro 18443
dne 18444
mp 328 18418 18445
intro 18446
intro 18447
gen 18448
gen 18449
gen 18450
gen 18451
mp 627 18411 18452
intro 18453
imp 588 89
all 18455
+ 583 17
= 584 18457
= 6923 6366
imp 18459 9182
spec 7621 17 7622
spec 18460 583 18461
+ 15528 142
= 18463 1
* 578 1
+ 18465 127
+ 15528 127
= 18466 18467
= 680 578
imp 18469 89
all 18470
imp 18471 89
= 577 861
imp 18473 89
all 18474
imp 18475 89
+ 1003 127
= 18477 527
+ 18465 142
= 18479 527
imp 18480 219
imp 18478 18481
imp 18476 18482
= 1700 1156
imp 18484 89
all 18485
imp 18486 89
+ 1565 142
= 18488 534
* 861 1
+ 18490 379
= 18491 534
imp 18492 219
imp 18489 18493
imp 18487 18494
all 18495
= 1923 1285
imp 18497 89
all 18498
imp 18499 89
+ 1413 379
= 18501 705
* 1156 1
+ 18503 17
= 18504 705
imp 18505 219
imp 18502 18506
imp 18500 18507
all 18508
all 18509
= 577 1485
imp 18511 89
all 18512
imp 18513 89
+ 1286 127
= 18515 795
* 1285 1
+ 18517 17
= 18518 795
imp 18519 219
imp 18516 18520
imp 18514 18521
all 18522
all 18523
all 18524
all 7552
spec 596 379 2615
spec 18526 142 18527
spec 18525 17 18528
spec 18510 127 18529
spec 18496 1 18530
spec 18483 5 18531
mp 18472 18532 2615
mp 588 18533 2615
mp 585 18534 2615
mp 123 3905 18535
= 1700 861
imp 18537 89
all 18538
imp 18539 89
= 18463 527
= 18466 527
imp 18542 279
imp 18541 18543
imp 18540 18544
= 1923 1156
imp 18546 89
all 18547
imp 18548 89
+ 1565 379
= 18550 534
+ 18490 142
= 18552 534
imp 18553 219
imp 18551 18554
imp 18549 18555
all 18556
= 2735 1285
imp 18558 89
all 18559
imp 18560 89
+ 1413 527
= 18562 705
imp 18563 18506
imp 18561 18564
all 18565
all 18566
spec 18525 127 18528
spec 18567 17 18568
spec 18557 5 18569
spec 18545 1 18570
mp 582 18571 2615
mp 585 18572 2615
mp 588 18573 2615
mp 219 18536 18574
subst 2072 5 1 18575 3192
subst 2092 1 5 18576 3932
refl 18457
law 18578
subst 18468 5 1 18577 18579
= 1 18477
refl 587
law 18582
subst 18581 587 379 2615 18583
subst 9183 587 18457 18580 18584
subst 18464 379 18457 18585 2615
mp 18458 18462 18586
mp 5575 2615 18587
intro 18588
gen 18589
mp 18456 2615 18590
intro 18591
dne 18592
mp 37 2615 18593
intro 18594
gen 18595
mp 605 2615 18596
intro 18597
dne 18598
intro 18599
mp 613 2615 2615
intro 18601
intro 18602
mp 615 2615 18603
intro 18604
dne 18605
mp 613 18600 18606
intro 18607
mp 302 2615 2615
intro 18609
intro 18610
mp 615 2615 18611
intro 18612
dne 18613
mp 302 18608 18614
intro 18615
mp 616 18616 2615
intro 18617
mp 606 2615 2615
intro 18619
intro 18620
mp 608 2615 18621
intro 18622
dne 18623
mp 606 18618 18624
intro 18625
intro 8045
intro 18627
mp 608 2615 18628
intro 18629
dne 18630
mp 601 18626 18631
intro 18632
mp 609 18633 2615
intro 18634
intro 18635
gen 18636
gen 18637
gen 18638
gen 18639
mp 622 18454 18640
intro 18641
s 18463
+ 18643 1
= 18644 18463
imp 18645 89
all 18646
imp 18647 89
spec 196 584 2615
+ 18477 1
= 18650 18463
imp 18651 89
all 18652
imp 18653 89
= 18644 18477
imp 18655 89
all 18656
imp 18657 89
+ 15865 379
s 18659
+ 18660 1
+ 8344 142
= 18661 18662
imp 18663 89
all 18664
imp 18665 89
+ 18662 1
= 18667 5
imp 18668 89
all 18669
imp 18670 89
= 18661 5
imp 18672 89
all 18673
imp 18674 89
imp 18671 18675
imp 18666 18676
* 1156 142
+ 18678 527
s 18679
+ 18680 1
= 18681 17
imp 18682 89
all 18683
imp 18684 89
= 18681 5
imp 18686 89
all 18687
imp 18688 89
imp 123 18689
imp 18685 18690
all 18691
s 584
spec 140 18693 2615
spec 18692 587 18694
spec 18677 584 18695
+ 15528 578
+ 18697 1
= 18698 18477
imp 18699 89
all 18700
imp 18701 89
= 18644 18697
imp 18703 89
all 18704
imp 18705 89
+ 15865 861
= 18661 18707
imp 18708 89
all 18709
imp 18710 89
+ 18707 1
= 18712 5
imp 18713 89
all 18714
imp 18715 89
imp 18716 18675
imp 18711 18717
+ 583 576
spec 18692 18719 18694
spec 18718 587 18720
+ 15528 576
+ 18722 1
= 18723 18697
imp 18724 89
all 18725
imp 18726 89
= 18644 18722
imp 18728 89
all 18729
imp 18730 89
+ 15865 578
= 18661 18732
imp 18733 89
all 18734
imp 18735 89
+ 18732 1
= 18737 5
imp 18738 89
all 18739
imp 18740 89
imp 18741 18675
imp 18736 18742
+ 583 298
spec 18692 18744 18694
spec 18743 18719 18745
= 18693 18744
= 18643 1
imp 18748 18675
spec 125 18693 2615
spec 18749 18744 18750
= 1 18722
addS 583 127
law 18753
refl 18744
law 18755
subst 18752 18744 18693 18754 18756
mp 18747 18751 18757
mp 18731 18746 18758
+ 15528 1
= 18760 15528
imp 18761 89
all 18762
imp 18763 89
+ 15865 1
= 18765 15865
imp 18766 89
all 18767
imp 18768 89
+ 15865 5
= 18737 18770
imp 18771 89
all 18772
imp 18773 89
imp 7683 18774
imp 18769 18775
+ 18678 1
= 18777 18678
imp 18778 89
all 18779
imp 18780 89
+ 18678 17
+ 18782 1
+ 18678 5
= 18783 18784
imp 18785 89
all 18786
imp 18787 89
imp 123 18788
imp 18781 18789
all 18790
+ 16748 1
= 18792 127
imp 18793 89
all 18794
imp 18795 89
+ 16748 17
+ 18797 1
= 18798 150
imp 18799 89
all 18800
imp 18801 89
imp 123 18802
imp 18796 18803
all 18804
all 18805
spec 159 583 2615
spec 18806 583 18807
spec 18791 298 18808
spec 18776 576 18809
spec 107 583 2615
mp 18764 18810 18811
mp 582 18812 2615
mp 18727 18759 18813
mp 18706 18721 18814
+ 1003 1
= 18816 18477
imp 18817 89
all 18818
imp 18819 89
= 18698 1003
imp 18821 89
all 18822
imp 18823 89
= 18712 8344
imp 18825 89
all 18826
imp 18827 89
+ 8344 1
= 18829 5
imp 18830 89
all 18831
imp 18832 89
imp 18833 18716
imp 18828 18834
+ 18678 1156
+ 18836 1
= 18837 17
imp 18838 89
all 18839
imp 18840 89
= 18837 5
imp 18842 89
all 18843
imp 18844 89
imp 123 18845
imp 18841 18846
all 18847
spec 140 18719 2615
spec 18848 586 18849
spec 18835 587 18850
* 578 183
+ 18852 1
= 18853 1003
imp 18854 89
all 18855
imp 18856 89
= 18698 18852
imp 18858 89
all 18859
imp 18860 89
* 861 298
= 18712 18862
imp 18863 89
all 18864
imp 18865 89
+ 18862 1
= 18867 5
imp 18868 89
all 18869
imp 18870 89
imp 18871 18716
imp 18866 18872
* 576 6
spec 18848 18874 18849
spec 18873 586 18875
= 18719 18874
= 18697 1
imp 18878 18716
spec 125 18719 2615
spec 18879 18874 18880
= 1 18852
mulS 576 5
law 18883
refl 18874
law 18885
subst 18882 18874 18719 18884 18886
mp 18877 18881 18887
mp 18861 18876 18888
= 18867 1565
imp 18890 89
all 18891
imp 18892 89
imp 4545 18893
imp 15864 18894
= 2735 1156
imp 18896 89
all 18897
imp 18898 89
* 1156 17
+ 18900 1
= 18901 1413
imp 18902 89
all 18903
imp 18904 89
imp 123 18905
imp 18899 18906
all 18907
* 1285 17
+ 18909 1
= 18910 163
imp 18911 89
all 18912
imp 18913 89
imp 123 18914
imp 3256 18915
all 18916
all 18917
spec 172 576 2615
spec 18918 576 18919
spec 18908 6 18920
spec 18895 1 18921
mp 15860 18922 15898
mp 201 18923 2615
mp 18857 18889 18924
mp 18824 18851 18925
= 587 587
spec 18818 17 2615
mp 18927 18928 18583
intro 18929
mp 18820 18926 18930
mp 18702 18815 18931
mp 18658 18696 18932
= 587 584
= 18477 1
imp 18935 18671
spec 125 587 2615
spec 18936 584 18937
= 1 18463
refl 584
law 18940
subst 18939 584 379 2615 18941
subst 18935 379 584 18942 2615
mp 18934 18938 18943
mp 18654 18933 18944
mp 18648 18649 18945
intro 18946
mp 201 18947 3145
intro 18948
dne 18949
intro 18950
intro 18951
intro 18952
gen 18953
gen 18954
gen 18955
gen 18956
gen 18957
gen 18958
mp 597 18642 18959
intro 18960
imp 2092 89
spec 225 1 2615
spec 224 5 18963
mp 219 18964 10926
imp 1747 136
spec 125 5 2615
spec 18966 1 18967
subst 2092 1 5 2615 3932
mp 119 18968 18969
mp 123 2615 18970
intro 18971
mp 18962 18965 18972
intro 18973
gen 18974
gen 18975
mp 575 18961 18976
intro 18977
+ 5 332
= 18979 142
spec 13109 332 2615
* 5 443
+ 17 18982
= 18983 1
spec 4388 332 4389
subst 18984 333 142 18429 18985
mp 18980 18981 18986
intro 18987
mp 13111 2615 18988
intro 18989
gen 18990
mp 336 18424 18991
intro 18992
dne 18993
intro 18994
gen 18995
gen 18996
gen 18997
gen 18998
mp 572 18978 18999
intro 19000
s 7576
* 19002 1
* 8518 17
s 19004
= 19003 19005
imp 19006 89
all 19007
imp 19008 89
imp 2025 19009
all 19010
imp 19011 89
all 19012
imp 219 383
imp 244 19014
all 19015
* 6 527
s 19017
* 19018 1
* 12528 17
s 19020
= 19019 19021
imp 19022 89
all 19023
imp 19024 89
imp 438 19025
all 19026
imp 19027 89
all 19028
imp 19029 89
imp 19016 19030
imp 374 19031
spec 457 17 2615
spec 19032 5 19033
mp 508 19034 2615
mp 515 19035 2615
+ 8523 127
= 5 19037
imp 19038 89
all 19039
imp 19040 89
imp 19041 89
imp 18310 19042
imp 19043 89
imp 714 17474
imp 698 19045
all 19046
all 19047
imp 19048 89
imp 19044 19049
imp 19050 89
imp 19051 89
all 19052
imp 19053 89
s 18426
* 442 379
+ 19056 17
* 19055 19057
+ 379 19058
= 19059 477
imp 19060 89
all 19061
imp 19062 89
imp 19063 89
imp 475 19064
imp 19065 89
* 8605 127
s 19067
* 8604 534
+ 19069 142
* 19068 19070
+ 534 19071
= 19072 536
imp 19073 89
all 19074
imp 19075 89
imp 19076 89
imp 533 19077
imp 19078 89
imp 543 19079
imp 526 19080
all 19081
all 19082
imp 19083 89
imp 19066 19084
imp 19085 89
s 323
* 317 142
+ 19088 5
* 19087 19089
+ 142 19090
spec 19052 19091 2615
= 25 442
imp 19093 89
all 19094
imp 19095 89
imp 136 16614
spec 190 5 2615
spec 19097 317 19098
= 143 442
imp 19100 89
all 19101
imp 19102 89
= 25 142
imp 19104 89
all 19105
imp 19106 89
imp 6575 136
imp 7494 19108
spec 6511 127 6512
spec 19109 317 19110
mp 19107 19111 2615
+ 12468 1
= 19113 442
imp 19114 89
all 19115
imp 19116 89
= 143 12468
imp 19118 89
all 19119
imp 19120 89
= 2933 12497
imp 19122 89
all 19123
imp 19124 89
+ 12497 1
= 19126 5
imp 19127 89
all 19128
imp 19129 89
imp 19130 6575
imp 19125 19131
spec 8645 12432 8646
spec 19132 317 19133
= 127 12432
spec 10802 12432 10803
= 1 12468
spec 56 127 2615
refl 12432
law 19139
subst 19137 12432 127 19138 19140
mp 19135 19136 19141
mp 19121 19134 19142
= 19126 583
imp 19144 89
all 19145
imp 19146 89
imp 6575 19147
imp 5077 19148
= 231 578
imp 19150 89
all 19151
imp 19152 89
+ 4344 1
= 19154 1003
imp 19155 89
all 19156
imp 19157 89
imp 123 19158
imp 19153 19159
all 19160
= 19154 163
imp 19162 89
all 19163
imp 19164 89
imp 123 19165
imp 508 19166
all 19167
all 19168
spec 172 51 2615
spec 19169 183 19170
spec 19161 127 19171
spec 19149 127 19172
spec 235 17 2615
mp 5073 19173 19174
spec 107 127 2615
mp 6571 19175 19176
mp 19117 19143 19177
mp 19103 19112 19178
mp 19096 19099 19179
mp 475 2615 19180
* 1 19089
+ 19182 142
* 19183 318
+ 19184 5
= 19091 19185
spec 19061 19183 2615
s 485
* 19188 19057
+ 379 19189
* 1 19057
+ 19191 379
* 19192 443
+ 19193 17
= 19190 19194
s 18311
* 8517 527
+ 19197 5
* 19196 19198
+ 527 19199
* 1 19198
+ 19201 527
* 19202 8518
+ 19203 5
= 19200 19204
all 19205
s 18330
* 8604 17
+ 19208 5
* 19207 19209
+ 17 19210
* 1 19209
+ 19212 17
* 19213 8605
+ 19214 5
= 19211 19215
all 19216
all 19217
spec 470 317 2615
spec 19218 142 19219
spec 19206 5 19220
spec 19195 1 19221
mp 19186 19187 19222
intro 19223
mp 19063 19181 19224
intro 19225
mp 19066 2615 19226
= 18373 19071
imp 19228 89
all 19229
imp 19230 89
* 16909 1
= 19232 5
imp 19233 89
all 19234
imp 19235 89
+ 705 5
= 19237 16946
imp 19238 89
all 19239
imp 19240 89
imp 19241 89
imp 16945 19242
imp 19243 89
imp 19236 19244
imp 16953 19245
+ 19197 127
* 19005 19247
= 184 16955
imp 19249 89
all 19250
imp 19251 89
+ 16960 17
= 795 19253
imp 19254 89
all 19255
imp 19256 89
imp 19257 89
imp 19252 19258
imp 19259 89
* 16955 1
= 19261 5
imp 19262 89
all 19263
imp 19264 89
+ 795 5
= 19266 19253
imp 19267 89
all 19268
imp 19269 89
imp 19270 89
imp 19252 19271
imp 19272 89
imp 19265 19273
imp 19260 19274
all 19275
* 8795 1
= 19277 5
imp 19278 89
all 19279
imp 19280 89
+ 1277 5
= 19282 8801
imp 19283 89
all 19284
imp 19285 89
imp 19286 89
imp 8799 19287
imp 19288 89
imp 19281 19289
imp 8808 19290
all 19291
all 19292
+ 1477 5
= 19294 477
imp 19295 89
all 19296
imp 19297 89
imp 19298 89
imp 475 19299
imp 19300 89
imp 489 19301
imp 8831 19302
all 19303
all 19304
all 19305
spec 503 527 2615
spec 19306 379 19307
spec 19293 5 19308
spec 19276 1 19309
spec 19246 19248 19310
mp 543 19311 2615
= 18373 19068
imp 19313 89
all 19314
imp 19315 89
* 12979 142
s 19317
= 19232 19318
imp 19319 89
all 19320
imp 19321 89
* 19318 5
= 19232 19323
imp 19324 89
all 19325
imp 19326 89
imp 19322 19327
= 19261 17
imp 19329 89
all 19330
imp 19331 89
= 19261 69
imp 19333 89
all 19334
imp 19335 89
imp 19332 19336
all 19337
spec 264 19002 2615
spec 19338 19005 19339
spec 19328 19247 19340
* 6 534
s 19342
* 19343 1
= 19344 19318
imp 19345 89
all 19346
imp 19347 89
imp 5346 19348
spec 19349 5 2615
mp 526 19350 2615
mp 19316 19341 19351
mp 19231 19312 19352
intro 19353
intro 19354
gen 19355
gen 19356
mp 19083 19227 19357
intro 19358
mp 19086 19092 19359
intro 19360
mp 19054 2615 19361
intro 19362
gen 19363
mp 19013 19036 19364
intro 19365
dne 19366
intro 19367
intro 19368
intro 19369
gen 19370
gen 19371
gen 19372
gen 19373
mp 567 19001 19374
intro 19375
mp 475 2615 2615
intro 19377
intro 19378
mp 483 2615 19379
intro 19380
dne 19381
mp 475 2615 19382
mp 481 2615 2615
intro 19384
intro 19385
mp 483 2615 19386
intro 19387
dne 19388
= 6600 19037
imp 19390 89
all 19391
imp 19392 89
= 18311 17
imp 19394 89
all 19395
+ 534 127
+ 8610 142
= 19397 19398
imp 19399 89
all 19400
imp 19401 89
* 8 8518
+ 19403 127
= 6600 19404
spec 19400 8 2615
* 18 8605
+ 19407 142
= 6366 19408
* 5 8518
+ 19410 127
subst 13600 527 19411 2615 13602
* 17 8605
+ 19413 142
+ 19414 1
= 19415 19408
* 8605 5
= 1 19417
refl 18311
law 19419
subst 19418 18311 17 2615 19420
subst 2053 17 18311 19421 7879
+ 19414 19417
= 19423 1
* 142 379
* 1 19425
* 5 19425
+ 753 127
+ 19427 19428
+ 5 19429
+ 6897 19430
+ 19426 19431
+ 1 19432
= 1 19408
= 19408 1
+ 19427 753
+ 5 19436
+ 6897 19437
+ 19426 19438
+ 1 19439
+ 19440 127
* 379 527
* 5 19442
* 17 19442
+ 19444 6971
+ 17 19445
+ 909 19446
+ 19443 19447
+ 5 19448
+ 19449 142
= 19450 1
+ 19439 127
+ 1 19452
+ 19448 142
+ 5 19454
= 19455 8
= 19454 1
+ 19438 127
+ 19426 19458
+ 19447 142
+ 19443 19460
+ 19443 1
= 19461 19462
= 19460 1
+ 19437 127
+ 6897 19465
+ 19446 142
+ 909 19467
= 19468 6907
= 19467 1
+ 19436 127
+ 5 19471
+ 19445 142
+ 17 19473
= 19474 25
+ 19445 1
+ 19444 6972
= 19476 19477
* 527 534
* 127 19479
+ 19480 5
+ 19481 1
+ 19480 8
= 19482 19483
all 19484
spec 23 19427 2615
spec 19485 753 19486
spec 19478 127 19487
refl 19472
law 19489
subst 19475 19471 19429 19488 19490
+ 19446 1
+ 17 19476
= 19492 19493
spec 4441 19436 4442
spec 19494 127 19495
subst 19470 19472 19430 19491 19496
refl 19466
law 19498
subst 19469 19465 19430 19497 19499
+ 19447 1
+ 909 19492
= 19501 19502
+ 9985 5
+ 19504 1
+ 9985 8
= 19505 19506
all 19507
spec 23 6897 2615
spec 19508 19437 19509
spec 19503 127 19510
subst 19464 19466 19431 19500 19511
refl 19459
law 19513
subst 19463 19458 19431 19512 19514
+ 19448 1
+ 19443 19501
= 19516 19517
* 17 19479
+ 19519 5
+ 19520 1
+ 19519 8
= 19521 19522
all 19523
spec 23 19426 2615
spec 19524 19438 19525
spec 19518 127 19526
subst 19457 19459 19432 19515 19527
refl 19453
law 19529
subst 19456 19452 19432 19528 19530
+ 19449 1
+ 5 19516
= 19532 19533
spec 22 19439 3495
spec 19534 127 19535
subst 19451 19453 19433 19531 19536
= 19408 6923
= 19407 1
+ 19425 379
+ 51 19540
* 13 19541
+ 19442 527
+ 51 19543
* 6416 19544
= 19545 1
+ 19426 6897
+ 1 19547
+ 19548 19437
+ 19443 909
+ 5 19550
+ 19551 19446
= 19552 1
+ 19547 19437
+ 1 19554
+ 19550 19446
+ 5 19556
= 19557 8
+ 19550 1
+ 19443 6907
= 19559 19560
spec 19524 6897 19525
spec 19561 19437 19562
refl 19555
law 19564
subst 19558 19554 19439 19563 19565
+ 19551 1
+ 5 19559
= 19567 19568
spec 22 19547 3495
spec 19569 19437 19570
subst 19553 19555 19440 19566 19571
* 1 19541
* 5 19541
+ 19573 19574
* 5 19544
* 17 19544
+ 19576 19577
= 19578 1
+ 19548 19574
+ 19551 19577
= 19581 19567
= 19577 1
* 5 19540
+ 3582 19584
* 17 19543
+ 13263 19586
= 19587 1
+ 5 19584
+ 17 19586
= 19590 25
+ 19442 1
* 17 19592
+ 19444 70
= 19593 19594
spec 13284 19425 13285
spec 19595 379 19596
refl 19589
law 19598
subst 19591 19584 19436 19597 19599
+ 1 19586
= 19587 19601
refl 19585
law 19603
subst 19602 3582 5 13274 19604
subst 19588 19589 19437 19600 19605
spec 13280 19540 13286
subst 19583 19585 19437 19606 19607
refl 19580
law 19609
subst 19582 19574 19437 19608 19610
+ 1 19577
= 19578 19612
= 19576 1
* 1 19540
+ 52 19615
* 5 19543
+ 3582 19617
= 19618 1
+ 1 19615
+ 5 19617
= 19621 8
* 5 19592
+ 19443 59
= 19623 19624
spec 73 19425 3601
spec 19625 379 19626
refl 19620
law 19628
subst 19622 19615 19547 19627 19629
+ 1 19617
= 19618 19631
refl 19616
law 19633
subst 19632 52 1 3588 19634
subst 19619 19620 19548 19630 19635
spec 3600 19540 3602
subst 19614 19616 19548 19636 19637
refl 19575
law 19639
subst 19613 19573 19548 19638 19640
subst 19579 19580 19549 19611 19641
* 6416 1
+ 59 70
= 19643 19644
spec 80 1 2615
spec 79 5 19646
spec 19645 19541 19647
subst 19546 19575 19549 19642 19648
subst 19546 19549 19440 19572 19649
* 13 8518
* 6416 8605
= 19652 19643
= 8605 1
+ 19540 51
+ 19543 51
= 19656 1
+ 19425 13568
+ 19442 231
+ 51 19592
= 19659 19660
+ 19479 8
+ 19479 1
+ 5 19663
= 19662 19664
all 19665
spec 34 19425 2615
spec 19666 51 19667
spec 19661 379 19668
+ 19425 14511
+ 527 51
+ 19442 19671
= 19672 19592
spec 10319 51 10320
refl 19670
law 19675
subst 19673 14511 13568 19674 19676
+ 19543 1
+ 19442 2938
= 19678 19679
+ 19479 5
+ 19681 1
= 19682 19662
all 19683
spec 23 19425 2615
spec 19684 379 19685
spec 19680 51 19686
subst 19657 19670 19658 19677 19687
subst 19657 19658 19541 19669 19688
s 19540
= 1 19656
+ 19540 0
s 19692
+ 19543 0
s 19694
= 19695 208
add0 19540
law 19697
refl 19693
law 19699
subst 19696 19692 19540 19698 19700
addS 19540 0
law 19702
subst 19657 19693 19690 19701 19703
refl 19655
law 19705
subst 19691 19655 19690 19704 19706
= 8605 208
= 8604 1
* 13557 379
* 13568 527
= 19711 1
+ 379 19425
spec 10319 19425 10320
+ 12497 19425
* 51 527
+ 19716 19442
+ 1 19442
= 19717 19718
spec 56 379 2615
refl 19715
law 19721
subst 19719 12497 379 19720 19722
* 13568 1
+ 55 1802
= 19724 19725
spec 3527 142 3528
spec 19726 379 19727
subst 19712 19715 19713 19723 19728
subst 19712 19713 19540 19714 19729
= 8604 6941
= 578 1
= 1 14511
= 14511 1
s 6828
= 14153 208
add0 142
law 19737
refl 19735
law 19739
subst 19736 6828 142 19738 19740
addS 142 0
law 19742
subst 19734 19735 576 19741 19743
refl 14509
law 19745
subst 19733 14509 576 19744 19746
subst 19732 14509 13557 14514 19747
refl 8517
law 19749
subst 19731 576 13557 19748 19750
subst 19709 19710 19540 19730 19751
refl 8518
law 19753
subst 19708 8517 19540 19752 19754
subst 19654 19690 19655 19707 19755
subst 19654 19655 19541 19689 19756
refl 19651
law 19758
subst 19653 8518 19541 19757 19759
= 19407 8610
refl 19403
law 19762
subst 19761 8 13 10681 19763
subst 19539 19651 19542 19760 19764
subst 19539 19542 19440 19650 19765
refl 19404
law 19767
subst 19538 19403 19440 19766 19768
subst 19435 19441 19433 19537 19769
subst 19434 19404 19433 19770 19768
+ 19430 19548
+ 6971 142
+ 19444 19773
+ 17 19774
+ 19775 19551
= 19776 1
+ 6897 19429
+ 19426 19778
+ 1 19779
+ 5 19780
+ 909 19774
+ 19443 19782
+ 5 19783
+ 17 19784
= 19785 1
+ 5 19779
+ 1 19787
+ 17 19783
+ 5 19789
= 19790 8
= 19789 1
+ 5 19778
+ 19426 19793
+ 17 19782
+ 19443 19795
= 19796 19462
+ 17 6907
+ 909 25
= 19798 19799
spec 4317 6897 4318
spec 19800 19429 19801
refl 19794
law 19803
subst 19797 19793 19431 19802 19804
+ 17 19462
+ 19443 25
= 19806 19807
spec 4317 19426 4318
spec 19808 19778 19809
subst 19792 19794 19432 19805 19810
refl 19788
law 19812
subst 19791 19787 19432 19811 19813
spec 4317 1 4318
spec 32 19779 19815
subst 19786 19788 19433 19814 19816
+ 19429 19548
+ 5 19818
+ 19774 19551
+ 17 19820
= 19821 25
= 19820 1
+ 6897 19428
+ 19426 19824
+ 1 19825
+ 19427 19826
+ 909 19773
+ 19443 19828
+ 5 19829
+ 19444 19830
= 19831 1
+ 19427 19825
+ 1 19833
+ 19444 19829
+ 5 19835
= 19836 8
= 19835 1
+ 19427 19824
+ 19426 19839
+ 19444 19828
+ 19443 19841
= 19842 19462
+ 19444 6907
+ 19444 1
+ 909 19845
= 19844 19846
+ 19480 1
+ 5 19848
= 19483 19849
all 19850
spec 34 19427 2615
spec 19851 6897 19852
spec 19847 19428 19853
refl 19840
law 19855
subst 19843 19839 19778 19854 19856
+ 19444 19462
+ 19443 19845
= 19858 19859
spec 19851 19426 19852
spec 19860 19824 19861
subst 19838 19840 19779 19857 19862
refl 19834
law 19864
subst 19837 19833 19779 19863 19865
+ 19444 8
+ 5 19845
= 19867 19868
spec 19851 1 19852
spec 19869 19825 19870
subst 19832 19834 19780 19866 19871
+ 19428 19548
+ 19427 19873
+ 19773 19551
+ 19444 19875
= 19876 19845
= 19875 1
+ 19426 6905
+ 1 19879
+ 753 19880
+ 909 142
+ 19443 19882
+ 5 19883
+ 6971 19884
= 19885 1
+ 753 19879
+ 1 19887
+ 6971 19883
+ 5 19889
= 19890 8
= 19889 1
+ 753 6905
+ 19426 19893
+ 6971 19882
+ 19443 19895
= 19896 19462
+ 6971 6907
+ 909 6972
= 19898 19899
+ 9907 8
+ 9907 1
+ 5 19902
= 19901 19903
all 19904
spec 34 753 2615
spec 19905 6897 19906
spec 19900 127 19907
refl 19894
law 19909
subst 19897 19893 19824 19908 19910
+ 6971 19462
+ 19443 6972
= 19912 19913
spec 19905 19426 19906
spec 19914 6905 19915
subst 19892 19894 19825 19911 19916
refl 19888
law 19918
subst 19891 19887 19825 19917 19919
+ 6971 8
+ 5 6972
= 19921 19922
spec 19905 1 19906
spec 19923 19879 19924
subst 19886 19888 19826 19920 19925
+ 127 19548
+ 753 19927
+ 142 19551
+ 6971 19929
= 19930 6972
= 19929 1
+ 127 19547
+ 1 19933
+ 142 19550
+ 5 19935
= 19936 8
= 19935 1
+ 19426 6918
+ 19443 6920
= 19940 19462
refl 19939
law 19942
subst 19941 6918 6905 6926 19943
+ 142 19462
+ 19443 143
= 19945 19946
+ 379 8
+ 5 2933
= 19948 19949
all 19950
spec 34 127 2615
spec 19951 19426 19952
spec 19947 6897 19953
subst 19938 19939 19879 19944 19954
refl 19934
law 19956
subst 19937 19933 19879 19955 19957
spec 19951 1 19952
spec 6913 19547 19959
subst 19932 19934 19880 19958 19960
refl 19928
law 19962
subst 19931 19927 19880 19961 19963
+ 19773 1
+ 6971 143
= 19965 19966
+ 9907 5
+ 19968 1
= 19969 19901
all 19970
spec 23 753 2615
spec 19971 127 19972
spec 19967 19548 19973
subst 19878 19928 19881 19964 19974
subst 19878 19881 19826 19926 19975
refl 19874
law 19977
subst 19877 19873 19826 19976 19978
+ 19774 1
+ 19444 19965
= 19980 19981
spec 19485 19428 19486
spec 19982 19548 19983
subst 19823 19874 19827 19979 19984
subst 19823 19827 19780 19872 19985
refl 19819
law 19987
subst 19822 19818 19780 19986 19988
+ 19775 1
+ 17 19980
= 19990 19991
spec 4441 19429 4442
spec 19992 19548 19993
subst 19777 19819 19781 19989 19994
subst 19777 19781 19433 19817 19995
+ 19430 18311
+ 19775 19417
= 19998 19990
= 19417 1
* 19541 1
* 19544 5
= 20002 1
* 19540 1
+ 55 20004
* 19543 5
+ 734 20006
= 20007 1
+ 1 20004
+ 5 20006
= 20010 8
= 20006 1
* 19425 1
+ 20013 1802
* 19442 5
+ 20015 2308
= 20016 1
+ 19426 1802
+ 19443 2308
= 20019 19462
refl 20018
law 20021
subst 20020 1802 6897 6944 20022
= 20016 10946
= 20015 1
* 142 6897
* 379 909
= 20027 1
* 9548 379
* 753 1
* 5 1802
= 20030 20031
spec 85 142 8866
spec 20032 379 20033
* 1835 379
* 1800 527
= 20036 6941
= 1802 6897
spec 66 142 2615
spec 20038 1 20039
refl 20035
law 20041
subst 20037 1835 9548 20040 20042
= 1 20036
* 2308 1
* 527 59
= 20045 20046
all 20047
spec 86 142 2615
spec 20048 1 20049
spec 14430 379 20050
subst 20044 20035 20026 20051 20042
subst 20028 20035 20029 20043 20052
subst 20028 20029 19426 20034 20053
* 142 1802
* 379 2308
= 20056 1802
refl 20055
law 20058
subst 20057 1802 6897 6944 20059
* 19442 1
* 379 2310
= 20061 20062
spec 20048 379 20049
spec 20063 1 20064
subst 20025 20055 20026 20060 20065
subst 20025 20026 19426 20054 20066
refl 20014
law 20068
subst 20024 20013 19426 20067 20069
subst 20017 20018 19547 20023 20070
* 19543 1
+ 20061 2310
= 20072 20073
* 19681 1
* 19479 1
+ 20076 59
= 20075 20077
all 20078
spec 80 19425 2615
spec 20079 379 20080
spec 20074 1 20081
subst 20012 20014 19547 20071 20082
refl 20009
law 20084
subst 20011 20004 19547 20083 20085
+ 1 20006
= 20007 20087
refl 20005
law 20089
subst 20088 55 1 3512 20090
subst 20008 20009 19548 20086 20091
* 19544 1
+ 55 20072
= 20093 20094
spec 3527 19540 3528
spec 20095 1 20096
subst 20003 20005 19548 20092 20097
= 19417 64
subst 20099 8518 19541 19757 19420
subst 20000 20001 19548 20098 20100
refl 19997
law 20102
subst 19999 18311 19548 20101 20103
+ 1 19417
= 19423 20105
= 19414 1
= 19414 6923
= 19413 1
= 19413 70
refl 19410
law 20111
subst 20110 8518 19541 19757 20112
subst 20109 19574 19437 19608 20113
refl 19411
law 20115
subst 20108 19410 19437 20114 20116
subst 20107 19465 19430 19497 20117
+ 19411 18311
refl 20119
law 20120
subst 20106 19411 19430 20118 20121
subst 19424 19997 19772 20104 20122
subst 19424 19772 19433 19996 20123
subst 19424 19433 19404 19771 20124
subst 19416 18311 17 19422 20125
subst 19409 19411 527 19412 20126
mp 19405 19406 20127
intro 20128
mp 19402 2615 20129
intro 20130
gen 20131
mp 19396 2615 20132
intro 20133
dne 20134
mp 19393 2615 20135
intro 20136
gen 20137
mp 480 19389 20138
intro 20139
dne 20140
mp 494 19383 20141
intro 20142
intro 20143
intro 20144
gen 20145
gen 20146
gen 20147
gen 20148
gen 20149
mp 504 19376 20150
intro 20151
* 681 2139
+ 127 20153
= 20154 1
* 1 1192
* 1 8714
* 17 13219
* 1 20158
+ 17 8714
+ 5 20160
+ 20159 20161
+ 20157 20162
+ 20156 20163
+ 64 20164
* 5 2139
+ 20166 127
* 20167 576
+ 20168 17
= 1 20169
= 20169 1
+ 20159 20160
+ 20157 20172
+ 20156 20173
+ 64 20174
+ 20175 5
* 5 16207
* 5 8729
* 127 13552
* 5 20179
+ 127 8729
+ 20180 20181
+ 20178 20182
+ 20177 20183
+ 1448 20184
+ 20185 17
= 20186 1
+ 20174 5
+ 64 20188
+ 20184 17
+ 1448 20190
= 20191 12736
= 20190 1
+ 20173 5
+ 20156 20194
+ 20183 17
+ 20177 20196
+ 20177 1
= 20197 20198
= 20196 1
+ 20172 5
+ 20157 20201
+ 20182 17
+ 20178 20203
+ 20178 1
= 20204 20205
= 20203 1
+ 20160 5
+ 20159 20208
+ 20181 17
+ 20180 20210
+ 20180 1
= 20211 20212
= 20210 1
+ 5 8714
+ 17 20215
+ 127 25
+ 17 128
= 20217 20218
spec 6914 5 6915
spec 20219 8714 20220
+ 8714 5
+ 17 20222
+ 8729 17
+ 127 20224
= 20225 128
+ 8729 1
+ 1 8729
= 20227 20228
spec 15 8714 2615
spec 20229 5 20230
refl 20223
law 20232
subst 20226 20222 20215 20231 20233
+ 20181 1
+ 127 20227
= 20235 20236
spec 6934 8714 6935
spec 20237 5 20238
subst 20214 20223 20216 20234 20239
subst 20214 20216 20161 20221 20240
refl 20209
law 20242
subst 20213 20208 20161 20241 20243
+ 20182 1
+ 20180 20235
= 20245 20246
* 142 13613
* 17 20248
+ 20249 5
+ 20250 1
+ 20249 8
= 20251 20252
all 20253
spec 23 20159 2615
spec 20254 20160 20255
spec 20247 5 20256
subst 20207 20209 20162 20244 20257
refl 20202
law 20259
subst 20206 20201 20162 20258 20260
+ 20183 1
+ 20178 20245
= 20262 20263
* 17 19425
+ 20265 5
+ 20266 1
+ 20265 8
= 20267 20268
all 20269
spec 23 20157 2615
spec 20270 20172 20271
spec 20264 5 20272
subst 20200 20202 20163 20261 20273
refl 20195
law 20275
subst 20199 20194 20163 20274 20276
+ 20184 1
+ 20177 20262
= 20278 20279
* 17 869
+ 20281 5
+ 20282 1
+ 20281 8
= 20283 20284
all 20285
spec 23 20156 2615
spec 20286 20173 20287
spec 20280 5 20288
subst 20193 20195 20164 20277 20289
refl 20189
law 20291
subst 20192 20188 20164 20290 20292
+ 20185 1
+ 1448 20278
= 20294 20295
+ 20222 1
= 20297 12747
all 20298
spec 23 64 2615
spec 20299 20174 20300
spec 20296 5 20301
subst 20187 20189 20165 20293 20302
= 20169 42
= 20168 1
+ 20157 17
+ 64 20306
* 20307 14482
+ 20178 127
+ 1448 20309
* 20310 13557
= 20311 1
+ 64 20156
+ 20313 20173
+ 1448 20177
+ 20315 1
+ 1448 20198
= 20316 20317
spec 20299 20156 20300
spec 20318 20173 20319
* 64 14482
* 20306 14482
+ 20321 20322
* 1448 13557
* 20309 13557
+ 20324 20325
= 20326 1
+ 20313 20322
+ 20315 20325
= 20329 20316
= 20325 1
+ 20157 20159
+ 20332 20160
+ 20178 20180
+ 20334 1
+ 20178 20212
= 20335 20336
spec 20270 20159 20271
spec 20337 20160 20338
* 20157 14482
* 17 14482
+ 20340 20341
* 20178 13557
* 127 13557
+ 20343 20344
= 20345 1
+ 20332 20341
+ 20334 20344
= 20348 20335
= 20344 1
+ 13263 8714
+ 13806 8729
= 20352 20228
spec 53 17 2615
refl 20351
law 20355
subst 20353 13263 17 20354 20356
* 127 231
+ 13806 253
= 20358 20359
* 142 8
+ 1833 1835
= 20361 20362
all 20363
spec 74 17 2615
spec 20364 51 20365
spec 20360 127 20366
subst 20350 20351 20160 20357 20367
refl 20347
law 20369
subst 20349 20341 20160 20368 20370
+ 1 20344
= 20345 20372
= 20343 1
* 20157 51
* 20157 127
+ 20375 20376
* 20178 51
* 20178 142
+ 20378 20379
= 20380 1
+ 20157 20376
+ 20178 20379
= 20383 20205
= 20379 1
* 8714 127
* 1 20386
* 8729 142
* 5 20388
= 20389 59
* 8729 1
* 127 1835
= 20391 20392
spec 9929 127 9930
spec 20393 127 20394
refl 20387
law 20396
subst 20390 20386 20158 20395 20397
* 20178 1
* 5 20391
= 20399 20400
spec 85 8714 8866
spec 20401 127 20402
subst 20385 20387 20159 20398 20403
refl 20382
law 20405
subst 20384 20376 20159 20404 20406
+ 1 20379
= 20380 20408
spec 53 20157 2615
refl 20377
law 20411
subst 20409 20375 20157 20410 20412
subst 20381 20382 20332 20407 20413
* 20178 231
+ 20378 20399
= 20415 20416
* 20265 8
* 20265 5
* 20265 1
+ 20419 20420
= 20418 20421
all 20422
spec 74 20157 2615
spec 20423 51 20424
spec 20417 127 20425
subst 20374 20377 20332 20414 20426
refl 20342
law 20428
subst 20373 20340 20332 20427 20429
subst 20346 20347 20333 20371 20430
* 20309 1
+ 20399 253
= 20432 20433
* 20266 1
+ 20420 59
= 20435 20436
all 20437
spec 80 20157 2615
spec 20438 17 20439
spec 20434 14482 20440
subst 20331 20342 20333 20431 20441
subst 20331 20333 20173 20339 20442
refl 20328
law 20444
subst 20330 20322 20173 20443 20445
+ 1 20325
= 20326 20447
= 20324 1
* 64 51
* 64 127
+ 20450 20451
* 1448 51
* 1448 142
+ 20453 20454
= 20455 1
+ 64 20451
+ 1448 20454
= 20458 12736
spec 8865 127 8867
refl 20457
law 20461
subst 20459 20451 20156 20460 20462
+ 1 20454
= 20455 20464
spec 53 64 2615
refl 20452
law 20467
subst 20465 20450 64 20466 20468
subst 20456 20457 20313 20463 20469
* 1448 231
+ 20453 8863
= 20471 20472
* 8714 8
* 8714 5
+ 20475 9989
= 20474 20476
all 20477
spec 74 64 2615
spec 20478 51 20479
spec 20473 127 20480
subst 20449 20452 20313 20470 20481
refl 20323
law 20483
subst 20448 20321 20313 20482 20484
subst 20327 20328 20314 20446 20485
* 20310 1
+ 8863 20432
= 20487 20488
* 20222 1
+ 9989 59
= 20490 20491
all 20492
spec 80 64 2615
spec 20493 20306 20494
spec 20489 14482 20495
subst 20312 20323 20314 20486 20496
subst 20312 20314 20175 20320 20497
* 20307 298
* 20310 576
= 20500 20487
= 576 1
spec 6924 51 6925
= 1 14509
= 14509 1
= 19735 208
refl 13572
law 20507
subst 20506 6258 127 6260 20508
addS 127 0
law 20510
subst 20505 13572 298 20509 20511
refl 11117
law 20513
subst 20504 11117 298 20512 20514
subst 20502 11117 14482 20503 20515
refl 20499
law 20517
subst 20501 298 14482 20516 20518
* 1 576
= 20168 20520
= 20167 1
+ 64 20157
+ 20523 17
+ 1448 20178
+ 20525 1
+ 1448 20205
= 20526 20527
spec 20299 20157 20300
spec 20528 17 20529
= 20167 6366
= 20166 1
* 1 20215
* 5 25
+ 1448 59
= 20534 20535
spec 73 5 3601
spec 20536 8714 20537
= 20166 59
= 2139 1
= 2139 42
spec 9549 17 9550
refl 460
law 20543
subst 20541 363 8714 20542 20544
subst 20540 20222 20215 20231 20545
refl 463
law 20547
subst 20539 460 20215 20546 20548
subst 20532 20533 20523 20538 20549
refl 464
law 20551
subst 20531 463 20523 20550 20552
subst 20522 20524 20307 20530 20553
refl 465
law 20555
subst 20521 464 20307 20554 20556
subst 20305 20499 20308 20519 20557
subst 20305 20308 20175 20498 20558
refl 466
law 20560
subst 20304 465 20175 20559 20561
subst 20171 20176 20165 20303 20562
subst 20170 466 20165 20563 20561
+ 20159 20215
+ 20157 20565
+ 20156 20566
+ 64 20567
+ 17 20568
+ 17 8729
+ 20180 20570
+ 20178 20571
+ 20177 20572
+ 1448 20573
+ 127 20574
= 20575 1
+ 17 20567
+ 64 20577
+ 127 20573
+ 1448 20579
= 20580 12736
= 20579 1
+ 17 20566
+ 20156 20583
+ 127 20572
+ 20177 20585
= 20586 20198
= 20585 1
+ 17 20565
+ 20157 20589
+ 127 20571
+ 20178 20591
= 20592 20205
= 20591 1
+ 20159 20216
+ 127 20570
+ 20180 20596
= 20597 20212
refl 20595
law 20599
subst 20598 20216 20161 20221 20600
+ 127 20212
+ 20180 128
= 20602 20603
spec 6914 20159 6915
spec 20604 20215 20605
subst 20594 20595 20162 20601 20606
refl 20590
law 20608
subst 20593 20589 20162 20607 20609
+ 127 20205
+ 20178 128
= 20611 20612
spec 6914 20157 6915
spec 20613 20565 20614
subst 20588 20590 20163 20610 20615
refl 20584
law 20617
subst 20587 20583 20163 20616 20618
+ 127 20198
+ 20177 128
= 20620 20621
spec 6914 20156 6915
spec 20622 20566 20623
subst 20582 20584 20164 20619 20624
refl 20578
law 20626
subst 20581 20577 20164 20625 20627
+ 127 12736
+ 1448 128
= 20629 20630
spec 6914 64 6915
spec 20631 20567 20632
subst 20576 20578 20165 20628 20633
= 20154 128
= 20153 1
+ 1 1030
+ 51 20637
* 20638 20215
+ 5 9561
+ 51 20640
* 20641 20570
= 20642 1
+ 20156 20332
+ 64 20644
+ 20215 20645
+ 20177 20334
+ 1448 20647
+ 20570 20648
= 20649 1
+ 20159 8714
+ 20157 20651
+ 20156 20652
+ 64 20653
+ 5 20654
+ 20180 8729
+ 20178 20656
+ 20177 20657
+ 1448 20658
+ 17 20659
= 20660 1
+ 5 20653
+ 64 20662
+ 17 20658
+ 1448 20664
= 20665 12736
= 20664 1
+ 5 20652
+ 20156 20668
+ 17 20657
+ 20177 20670
= 20671 20198
= 20670 1
+ 5 20651
+ 20157 20674
+ 17 20656
+ 20178 20676
= 20677 20205
+ 17 20212
+ 20180 25
= 20679 20680
spec 4317 20159 4318
spec 20681 8714 20682
refl 20675
law 20684
subst 20678 20674 20565 20683 20685
+ 17 20205
+ 20178 25
= 20687 20688
spec 4317 20157 4318
spec 20689 20651 20690
subst 20673 20675 20566 20686 20691
refl 20669
law 20693
subst 20672 20668 20566 20692 20694
+ 17 20198
+ 20177 25
= 20696 20697
spec 4317 20156 4318
spec 20698 20652 20699
subst 20667 20669 20567 20695 20700
refl 20663
law 20702
subst 20666 20662 20567 20701 20703
+ 17 12736
+ 1448 25
= 20705 20706
spec 4317 64 4318
spec 20707 20653 20708
subst 20661 20663 20568 20704 20709
+ 8714 20645
+ 5 20711
+ 8729 20648
+ 17 20713
= 20714 25
= 20713 1
+ 8714 20644
+ 64 20717
+ 8729 20647
+ 1448 20719
= 20720 12736
= 20719 1
+ 8714 20332
+ 20156 20723
+ 8729 20334
+ 20177 20725
= 20726 20198
= 20725 1
+ 8714 20159
+ 20157 20729
+ 8729 20180
+ 20178 20731
= 20732 20205
spec 20229 20159 20230
refl 20730
law 20735
subst 20733 20729 20651 20734 20736
+ 8729 20205
+ 20178 20227
= 20738 20739
+ 19425 8
+ 19425 1
+ 5 20742
= 20741 20743
all 20744
spec 34 8714 2615
spec 20745 20157 20746
spec 20740 20159 20747
subst 20728 20730 20652 20737 20748
refl 20724
law 20750
subst 20727 20723 20652 20749 20751
+ 8729 20198
+ 20177 20227
= 20753 20754
spec 20745 20156 20746
spec 20755 20332 20756
subst 20722 20724 20653 20752 20757
refl 20718
law 20759
subst 20721 20717 20653 20758 20760
+ 8729 12736
+ 1448 20227
= 20762 20763
spec 20745 64 20746
spec 20764 20644 20765
subst 20716 20718 20654 20761 20766
refl 20712
law 20768
subst 20715 20711 20654 20767 20769
+ 20570 1
+ 17 20227
= 20771 20772
spec 4441 8714 4442
spec 20773 20645 20774
subst 20650 20712 20655 20770 20775
subst 20650 20655 20568 20710 20776
* 51 20215
* 20637 20215
+ 20778 20779
* 51 20570
* 20640 20570
+ 20781 20782
= 20783 1
+ 20215 20779
+ 20570 20782
= 20786 20771
= 20782 1
+ 20156 20159
+ 20523 20789
+ 20177 20180
+ 20525 20791
= 20792 1
+ 20157 20789
+ 64 20794
+ 20178 20791
+ 1448 20796
= 20797 12736
+ 20178 20198
+ 20177 20205
= 20799 20800
+ 20265 1
+ 5 20802
= 20268 20803
all 20804
spec 34 20157 2615
spec 20805 20156 20806
spec 20801 20159 20807
refl 20795
law 20809
subst 20798 20794 20644 20808 20810
spec 20528 20789 20529
subst 20793 20795 20645 20811 20812
* 1030 20215
+ 20533 20814
* 5 20570
* 9561 20570
+ 20816 20817
= 20818 1
+ 20523 20814
+ 20525 20817
= 20821 20526
= 20817 1
* 1030 5
* 1030 8714
+ 20824 20825
* 9561 17
* 9561 8729
+ 20827 20828
= 20829 1
+ 20156 20825
+ 20177 20828
= 20832 20198
= 20828 1
* 127 8714
* 1 20835
* 142 8729
* 5 20837
= 20838 59
= 20837 1
* 363 127
* 2138 142
= 20842 9548
refl 20841
law 20844
subst 20843 363 8714 20542 20845
= 1 20842
* 2138 1
* 142 253
= 20848 20849
spec 14431 17 14432
spec 20850 127 20851
subst 20847 20841 20835 20852 20845
subst 20840 20841 20386 20846 20853
subst 20840 20386 20158 20395 20854
refl 20836
law 20856
subst 20839 20835 20158 20855 20857
spec 14420 8714 14421
subst 20834 20836 20159 20858 20859
refl 20831
law 20861
subst 20833 20825 20159 20860 20862
+ 1 20828
= 20829 20864
= 20827 1
* 1 163
* 5 161
= 20868 59
spec 9549 5 9550
refl 20867
law 20871
subst 20869 163 1192 20870 20872
spec 14420 5 14421
subst 20866 20867 20156 20873 20874
refl 20826
law 20876
subst 20865 20824 20156 20875 20877
subst 20830 20831 20789 20863 20878
* 9561 25
+ 20827 14418
= 20880 20881
* 17 379
* 20883 8
* 20883 5
* 20883 1
+ 20885 20886
= 20884 20887
all 20888
spec 74 1030 2615
spec 20889 5 20890
spec 20882 8714 20891
subst 20823 20826 20789 20879 20892
refl 20820
law 20894
subst 20822 20814 20789 20893 20895
+ 1 20817
= 20818 20897
refl 20815
law 20899
subst 20898 20533 20523 20538 20900
subst 20819 20820 20790 20896 20901
* 20640 1
+ 59 14418
= 20903 20904
spec 79 1030 19646
spec 20905 20215 20906
subst 20788 20815 20790 20902 20907
subst 20788 20790 20645 20813 20908
refl 20785
law 20910
subst 20787 20779 20645 20909 20911
+ 1 20782
= 20783 20913
= 20781 1
* 51 8714
+ 734 20916
* 51 8729
+ 4344 20918
= 20919 1
+ 5 20916
+ 17 20918
= 20922 25
spec 56 8714 2615
refl 20921
law 20925
subst 20923 20916 8714 20924 20926
+ 1 20918
= 20919 20928
refl 20917
law 20930
subst 20929 734 5 4350 20931
subst 20920 20921 20215 20927 20932
* 51 25
+ 4344 55
= 20934 20935
spec 4367 5 4368
spec 20936 8714 20937
subst 20915 20917 20215 20933 20938
refl 20780
law 20940
subst 20914 20778 20215 20939 20941
subst 20784 20785 20646 20912 20942
* 20641 1
+ 55 20903
= 20944 20945
spec 3527 20637 3528
spec 20946 20215 20947
subst 20643 20780 20646 20943 20948
subst 20643 20646 20568 20777 20949
* 20638 460
* 20641 2139
= 20952 20944
refl 20951
law 20954
subst 20953 460 20215 20546 20955
* 1 2139
= 20153 20957
= 681 1
+ 20637 51
+ 20640 51
= 20961 1
+ 51 1030
+ 1 20963
spec 3478 1030 3480
+ 1030 51
+ 1 20966
+ 9561 51
+ 5 20968
= 20969 8
+ 9561 1
+ 1 9561
= 20971 20972
spec 15 1030 2615
spec 20973 51 20974
refl 20967
law 20976
subst 20970 20966 20963 20975 20977
+ 20640 1
+ 5 20971
= 20979 20980
spec 22 1030 3495
spec 20981 51 20982
subst 20962 20967 20964 20978 20983
subst 20962 20964 20638 20965 20984
s 20637
= 1 20961
+ 20637 0
s 20988
+ 20640 0
s 20990
= 20991 208
add0 20637
law 20993
refl 20989
law 20995
subst 20992 20988 20637 20994 20996
addS 20637 0
law 20998
subst 20962 20989 20986 20997 20999
refl 20960
law 21001
subst 20987 20960 20986 21000 21002
= 681 208
= 583 1
* 14482 1
* 13557 5
= 21007 1
+ 55 253
+ 734 1833
= 21010 1
+ 1 253
+ 5 1833
= 21013 8
refl 21012
law 21015
subst 21014 253 1030 9551 21016
+ 1 1833
= 21010 21018
refl 21009
law 21020
subst 21019 55 1 3512 21021
subst 21011 21012 20637 21017 21022
* 13557 1
+ 55 1835
= 21024 21025
spec 3527 127 3528
spec 21026 1 21027
subst 21008 21009 20637 21023 21028
= 583 64
refl 303
law 21031
subst 21030 298 14482 20516 21032
subst 21005 21006 20637 21029 21033
refl 459
law 21035
subst 21004 303 20637 21034 21036
subst 20959 20986 20960 21003 21037
subst 20959 20960 20638 20985 21038
refl 461
law 21040
subst 20958 459 20638 21039 21041
subst 20636 20951 20639 20956 21042
subst 20636 20639 20568 20950 21043
refl 462
law 21045
subst 20635 461 20568 21044 21046
subst 20155 20569 20165 20634 21047
subst 20155 20165 466 20564 21048
gen 21049
gen 21050
gen 21051
gen 21052
mp 471 20152 21053
intro 21054
imp 438 19009
all 21056
imp 21057 89
all 21058
imp 21059 89
imp 219 21060
all 21061
spec 21061 1 2615
spec 107 1 2615
mp 107 21063 21064
intro 21065
imp 302 19009
all 21067
imp 21068 89
all 21069
imp 21070 89
imp 394 21071
imp 21061 21072
all 21073
= 7 0
imp 21075 89
all 21076
imp 21077 89
imp 21078 449
all 21079
imp 21080 89
all 21081
imp 21082 89
imp 112 21083
ind 21061
s 7511
* 21086 1
* 318 0
s 21088
= 21087 21089
imp 21090 89
all 21091
imp 21092 89
imp 21078 21093
all 21094
spec 21081 0 2615
spec 196 1 2615
imp 112 201
imp 752 21098
spec 6419 0 6420
spec 21099 1 21100
mp 21078 21101 2615
mp 112 21102 7761
mp 195 21097 21103
intro 21104
dne 21105
intro 21106
gen 21107
mp 21095 21096 21108
intro 21109
intro 21110
mp 21084 21085 21111
spec 18270 5 18271
mp 117 21113 18273
mp 394 21114 2615
mp 219 2615 21115
* 8605 17
s 21117
= 19019 21118
imp 21119 89
all 21120
imp 21121 89
imp 8014 21122
all 21123
imp 21124 89
all 21125
imp 21126 89
* 399 5
= 21128 19196
imp 21129 89
all 21130
imp 21131 89
imp 21132 89
all 21133
* 529 5
= 21135 19207
imp 21136 89
all 21137
imp 21138 89
imp 21139 89
all 21140
imp 21141 89
imp 2025 21142
imp 6571 21143
imp 17778 21144
imp 1622 21145
imp 7502 3043
imp 244 21147
all 21148
* 700 5
s 19232
= 21150 21151
imp 21152 89
all 21153
imp 21154 89
imp 21155 89
all 21156
imp 21157 89
imp 394 21158
imp 13111 21159
imp 21149 21160
imp 5329 21161
all 21162
= 59 705
imp 21164 89
all 21165
imp 21166 89
imp 378 21167
imp 244 21168
all 21169
* 790 5
* 8998 1
s 21172
= 21171 21173
imp 21174 89
all 21175
imp 21176 89
imp 21177 89
all 21178
imp 21179 89
imp 394 21180
imp 390 21181
imp 21170 21182
imp 5384 21183
all 21184
all 21185
spec 415 127 2615
spec 21186 17 21187
spec 21163 17 21188
spec 21146 5 21189
mp 374 21190 2615
mp 386 21191 2615
mp 6567 21192 6614
mp 812 21193 2615
* 12979 17
s 21195
= 19344 21196
imp 21197 89
all 21198
imp 21199 89
imp 8029 21200
all 21201
imp 21202 89
all 21203
imp 21204 89
= 7 861
imp 21206 89
all 21207
imp 21208 89
* 18028 1
* 12997 17
s 21211
= 21210 21212
imp 21213 89
all 21214
imp 21215 89
imp 21209 21216
all 21217
imp 21218 89
all 21219
imp 21220 89
* 142 21196
+ 21222 17
* 12979 21223
s 21224
= 19344 21225
imp 21226 89
all 21227
imp 21228 89
imp 8029 21229
all 21230
* 17 19196
+ 21232 1
spec 21219 21233 2615
* 790 1
= 21235 5
imp 21236 89
all 21237
imp 21238 89
s 19417
* 19068 21240
* 127 21240
+ 21242 5
* 8605 21243
s 21244
= 1 21225
* 12979 1
s 21247
* 142 21248
+ 21249 1
* 12979 21250
s 21251
* 19318 21248
= 21252 21253
* 12997 1
s 21255
* 5 21256
+ 21257 1
* 12997 21258
s 21259
* 12997 5
s 21261
* 21262 21256
= 21260 21263
all 21264
spec 426 8605 2615
spec 21265 127 21266
spec 21254 5 21267
refl 21245
law 21269
subst 21246 21245 21241 21268 21270
imp 4069 89
* 19318 21196
= 19344 21273
imp 21274 89
all 21275
imp 21276 89
* 12997 379
s 21278
= 21235 21279
imp 21280 89
all 21281
imp 21282 89
* 21279 5
= 21235 21284
imp 21285 89
all 21286
imp 21287 89
imp 21283 21288
= 19277 17
imp 21290 89
all 21291
imp 21292 89
= 19277 69
imp 21294 89
all 21295
imp 21296 89
imp 21293 21297
all 21298
* 208 527
s 21300
spec 264 21301 2615
spec 21299 19068 21302
spec 21289 21240 21303
= 21210 21279
imp 21305 89
all 21306
imp 21307 89
imp 5346 21308
spec 21309 1 2615
spec 224 142 18963
spec 266 142 7743
mp 8029 21312 2615
mp 17288 21311 21313
mp 21272 21314 2615
mp 2147 21310 21315
mp 19348 21304 21316
mp 21277 2615 21317
intro 21318
* 12997 127
s 21320
* 21279 21321
= 21210 21322
imp 21323 89
all 21324
imp 21325 89
subst 2092 1 142 2615 3932
* 861 705
s 21328
* 21329 1
= 21330 5
imp 21331 89
all 21332
imp 21333 89
* 21240 19068
= 1 21273
* 19318 1
* 1 19318
= 21337 21338
spec 66 19068 2615
spec 21339 21240 21340
refl 21241
law 21342
subst 21336 21241 21335 21341 21343
* 16999 1
= 21345 21196
imp 21346 89
all 21347
imp 21348 89
= 21330 21321
imp 21350 89
all 21351
imp 21352 89
* 21321 5
= 21330 21354
imp 21355 89
all 21356
imp 21357 89
imp 21353 21358
* 1156 795
s 21360
* 21361 1
= 21362 17
imp 21363 89
all 21364
imp 21365 89
= 21362 69
imp 21367 89
all 21368
imp 21369 89
imp 21366 21370
all 21371
spec 264 16970 2615
spec 21372 21240 21373
spec 21359 19068 21374
* 16970 17
= 21376 21240
spec 21347 17 2615
mp 21377 21378 2615
intro 21379
mp 21349 21375 21380
subst 21334 21335 21241 21344 21381
subst 21326 142 1 21327 21382
mp 21277 2615 21383
intro 21384
mp 21272 21319 21385
intro 21386
dne 21387
subst 21239 21241 21245 21271 21388
intro 21389
gen 21390
mp 21231 21234 21391
intro 21392
mp 21221 2615 21393
intro 21394
gen 21395
mp 21131 2615 21396
intro 21397
dne 21398
mp 21205 2615 21399
intro 21400
gen 21401
mp 21134 21194 21402
intro 21403
dne 21404
mp 21127 2615 21405
intro 21406
gen 21407
mp 21059 21116 21408
intro 21409
dne 21410
intro 21411
intro 21412
gen 21413
mp 21074 21112 21414
mp 21062 21066 21415
intro 21416
intro 21417
gen 21418
gen 21419
mp 458 21055 21420
intro 21421
s 163
* 17 21423
+ 21424 5
* 127 21425
s 21426
= 21427 1
* 5 13150
* 1 21429
+ 1396 1448
+ 21430 21431
+ 51 21432
s 363
* 21434 21423
= 1 21435
= 21435 1
+ 51 1448
+ 51 1396
* 21438 21439
+ 51 8714
+ 51 1192
* 21441 21442
= 21443 1
+ 21430 1448
+ 21439 21445
* 5 20158
+ 21447 8714
+ 21442 21448
= 21449 1
+ 1396 21445
+ 51 21451
+ 1192 21448
+ 51 21453
= 21454 231
+ 21447 1
+ 1192 21456
+ 1192 1
+ 21447 21458
= 21457 21459
+ 16207 8
+ 16207 1
+ 5 21462
= 21461 21463
all 21464
spec 34 1396 2615
spec 21465 21430 21466
spec 21460 1448 21467
refl 21452
law 21469
subst 21455 21451 21432 21468 21470
+ 21442 1
+ 51 21458
= 21472 21473
spec 4328 1396 4329
spec 21474 21445 21475
subst 21450 21452 21433 21471 21476
* 51 21439
* 1448 21439
+ 21478 21479
* 51 21442
* 8714 21442
+ 21481 21482
= 21483 1
+ 21439 21479
+ 21442 21482
= 21486 21472
= 21482 1
+ 1448 21430
+ 1 8714
= 12748 21490
spec 15 1448 2615
spec 21491 21430 21492
* 1448 1396
+ 20453 21494
* 8714 51
* 8714 1192
+ 21496 21497
= 21498 1
+ 1448 21494
+ 8714 21497
= 21501 12748
= 21497 1
* 1 13150
* 5 21504
* 5 13219
* 17 21506
= 21507 1
* 64 13150
spec 8865 13150 8867
* 59 13150
* 69 13219
* 1 13219
= 21512 21513
refl 21511
law 21515
subst 21514 59 64 8875 21516
= 1 21512
spec 84 13150 8885
subst 21518 21511 21505 21519 21516
subst 21508 21511 21509 21517 21520
subst 21508 21509 21430 21510 21521
* 17 1396
* 5 21523
* 127 1192
* 17 21525
= 21526 70
= 21525 1
* 1396 17
spec 9916 17 9917
* 70 17
* 163 127
= 21532 1030
refl 21531
law 21534
subst 21533 70 1396 7241 21535
= 1 21532
spec 8882 17 9931
subst 21537 21531 21523 21538 21535
subst 21528 21531 21529 21536 21539
subst 21528 21529 21504 21530 21540
refl 21524
law 21542
subst 21527 21523 21504 21541 21543
spec 9991 1396 9992
subst 21503 21524 21505 21544 21545
subst 21503 21505 21430 21522 21546
refl 21500
law 21548
subst 21502 21494 21430 21547 21549
+ 1 21497
= 21498 21551
spec 53 1448 2615
refl 21495
law 21554
subst 21552 20453 1448 21553 21555
subst 21499 21500 21489 21550 21556
* 8714 231
+ 21496 9989
= 21558 21559
* 8729 8
* 8729 5
+ 21562 20391
= 21561 21563
all 21564
spec 74 1448 2615
spec 21565 51 21566
spec 21560 1396 21567
subst 21488 21495 21489 21557 21568
subst 21488 21489 21445 21493 21569
refl 21485
law 21571
subst 21487 21479 21445 21570 21572
+ 1 21482
= 21483 21574
= 21481 1
* 51 1396
+ 4342 21577
* 51 1192
+ 4342 21579
= 21580 1
+ 51 21577
+ 51 21579
= 21583 231
spec 56 1396 2615
refl 21582
law 21586
subst 21584 21577 1396 21585 21587
+ 1 21579
= 21580 21589
refl 21578
law 21591
subst 21590 4342 51 4356 21592
subst 21581 21582 21439 21588 21593
spec 4363 1396 4369
subst 21576 21578 21439 21594 21595
refl 21480
law 21597
subst 21575 21478 21439 21596 21598
subst 21484 21485 21446 21573 21599
* 21441 1
+ 55 9989
= 21601 21602
spec 3527 1448 3528
spec 21603 21439 21604
subst 21444 21480 21446 21600 21605
subst 21444 21446 21433 21477 21606
* 21438 417
* 21441 21423
= 21609 21601
= 21423 1
+ 1396 51
+ 1 1192
= 21458 21613
spec 15 1396 2615
spec 21614 51 21615
s 1396
+ 1192 51
= 1 21618
= 21618 1
+ 1396 0
s 21621
+ 1192 0
s 21623
= 21624 208
add0 1396
law 21626
refl 21622
law 21628
subst 21625 21621 1396 21627 21629
addS 1396 0
law 21631
subst 21620 21622 21617 21630 21632
refl 21612
law 21634
subst 21619 21612 21617 21633 21635
= 21423 208
refl 417
law 21638
subst 21637 70 1396 7241 21639
subst 21611 21617 21612 21636 21640
subst 21611 21612 21439 21616 21641
refl 21608
law 21643
subst 21610 417 21439 21642 21644
* 1 21423
= 21435 21646
= 21434 1
spec 21491 51 21492
+ 8714 51
= 1 21650
= 21650 1
+ 1448 0
s 21653
+ 8714 0
s 21655
= 21656 208
add0 1448
law 21658
refl 21654
law 21660
subst 21657 21653 1448 21659 21661
addS 1448 0
law 21663
subst 21652 21654 1449 21662 21664
refl 12733
law 21666
subst 21651 12733 1449 21665 21667
= 21434 208
refl 422
law 21670
subst 21669 69 1448 3868 21671
subst 21648 1449 12733 21668 21672
subst 21648 12733 21438 21649 21673
refl 423
law 21675
subst 21647 422 21438 21674 21676
subst 21437 21608 21440 21645 21677
subst 21437 21440 21433 21607 21678
subst 21436 423 21433 21679 21676
+ 21432 51
+ 1192 8714
+ 21447 21682
+ 21683 51
= 21684 1
+ 51 21431
+ 21430 21686
+ 21447 231
+ 51 21456
= 21688 21689
* 17 20179
+ 21691 8
+ 21691 1
+ 5 21693
= 21692 21694
all 21695
spec 34 21430 2615
spec 21696 51 21697
spec 21690 21431 21698
+ 21431 51
+ 21430 21700
+ 21682 51
+ 21447 21702
= 21703 21456
= 21702 1
+ 1396 21438
+ 1192 231
= 21707 21473
spec 21465 51 21466
spec 21708 1448 21709
+ 1396 12733
+ 1192 21650
= 21712 21458
refl 21711
law 21714
subst 21713 12733 21438 21649 21715
+ 21682 1
+ 1192 12748
= 21717 21718
+ 16207 5
+ 21720 1
= 21721 21461
all 21722
spec 23 1396 2615
spec 21723 1448 21724
spec 21719 51 21725
subst 21705 21711 21706 21716 21726
subst 21705 21706 21686 21710 21727
refl 21701
law 21729
subst 21704 21700 21686 21728 21730
+ 21683 1
+ 21447 21717
= 21732 21733
+ 21691 5
+ 21735 1
= 21736 21692
all 21737
spec 23 21430 2615
spec 21738 21431 21739
spec 21734 51 21740
subst 21685 21701 21687 21731 21741
subst 21685 21687 21433 21699 21742
s 21432
= 1 21684
+ 21432 0
s 21746
+ 21683 0
s 21748
= 21749 208
add0 21432
law 21751
refl 21747
law 21753
subst 21750 21746 21432 21752 21754
addS 21432 0
law 21756
subst 21685 21747 21744 21755 21757
refl 21681
law 21759
subst 21745 21681 21744 21758 21760
= 21427 208
= 21426 1
* 1 1448
+ 21764 5
+ 1 21765
* 17 21766
* 5 8714
+ 21768 17
+ 5 21769
* 127 21770
= 21771 1
* 17 21765
+ 70 21773
* 127 21769
+ 163 21775
= 21776 1
+ 1396 21773
+ 1192 21775
= 21779 21458
= 21775 1
* 17 21764
+ 21782 69
* 127 21768
+ 21784 363
= 21785 1
+ 21430 69
+ 21447 363
= 21788 21456
refl 21787
law 21790
subst 21789 69 1448 3868 21791
+ 1 363
= 21785 21793
= 21784 1
* 17 1448
* 1 21796
* 5 20835
= 21798 59
= 20835 1
* 1448 17
spec 9991 17 9992
* 69 17
= 20841 1030
refl 21803
law 21805
subst 21804 69 1448 3868 21806
= 1 20841
spec 10003 17 10004
subst 21808 21803 21796 21809 21806
subst 21800 21803 21801 21807 21810
subst 21800 21801 21429 21802 21811
refl 21797
law 21813
subst 21799 21796 21429 21812 21814
* 1396 1448
spec 9916 1448 9917
* 70 1448
* 163 8714
= 21819 20157
refl 21818
law 21821
subst 21820 70 1396 7241 21822
= 1 21819
spec 8882 1448 9931
subst 21824 21818 21782 21825 21822
subst 21795 21818 21816 21823 21826
subst 21795 21816 21797 21817 21827
subst 21795 21797 21430 21815 21828
refl 21783
law 21830
subst 21794 21782 21430 21829 21831
subst 21786 21787 21445 21792 21832
+ 21768 1
* 127 21834
+ 21784 253
= 21835 21836
spec 20364 21764 20365
spec 21837 5 21838
subst 21781 21783 21445 21833 21839
refl 21778
law 21841
subst 21780 21773 21445 21840 21842
+ 1 21775
= 21776 21844
refl 21774
law 21846
subst 21845 70 1396 7241 21847
subst 21777 21778 21451 21843 21848
spec 20364 1 20365
spec 13283 21765 21850
subst 21772 21774 21451 21849 21851
subst 21772 21451 21432 21468 21852
= 21426 253
= 21425 1
+ 21765 1
+ 21769 5
= 21857 1
+ 21764 13
+ 21768 8
+ 5 21834
= 21860 21861
* 17 8729
+ 21863 8
+ 21863 1
+ 5 21865
= 21864 21866
all 21867
spec 34 21764 2615
spec 21868 1 21869
spec 21862 5 21870
+ 21764 8
+ 21768 18
= 21873 21834
refl 21872
law 21875
subst 21874 8 13 10681 21876
+ 21769 1
+ 21768 25
= 21878 21879
+ 21863 5
+ 21881 1
= 21882 21864
all 21883
spec 23 21764 2615
spec 21884 5 21885
spec 21880 1 21886
subst 21858 21872 21859 21877 21887
subst 21858 21859 21766 21871 21888
= 21425 13
= 21424 1
* 5 21439
* 17 21442
= 21893 1
+ 5 21764
spec 4388 21764 4389
* 5 1396
+ 3582 21897
* 17 1192
+ 13263 21899
= 21900 1
+ 5 21897
+ 17 21899
= 21903 25
= 21899 1
* 64 17
spec 8865 17 8867
* 59 17
* 69 127
= 21909 1030
refl 21908
law 21911
subst 21910 59 64 8875 21912
= 1 21909
spec 84 17 8885
subst 21914 21908 21897 21915 21912
subst 21905 21908 21906 21913 21916
subst 21905 21906 21764 21907 21917
refl 21902
law 21919
subst 21904 21897 21764 21918 21920
+ 1 21899
= 21900 21922
refl 21898
law 21924
subst 21923 3582 5 13274 21925
subst 21901 21902 21895 21921 21926
spec 13280 1396 13286
subst 21894 21898 21895 21927 21928
subst 21894 21895 21765 21896 21929
= 21424 70
refl 418
law 21932
subst 21931 417 21439 21642 21933
subst 21891 21892 21765 21930 21934
refl 419
law 21936
subst 21890 418 21765 21935 21937
subst 21855 21856 21766 21889 21938
refl 420
law 21940
subst 21854 419 21766 21939 21941
subst 21763 21767 21432 21853 21942
refl 421
law 21944
subst 21762 420 21432 21943 21945
subst 21428 21744 21681 21761 21946
subst 21428 21681 21433 21743 21947
subst 21428 21433 423 21680 21948
gen 21949
gen 21950
gen 21951
mp 427 21422 21952
intro 21953
* 12528 5
* 16970 1
s 21956
= 21955 21957
imp 21958 89
all 21959
imp 21960 89
imp 21961 89
all 21962
imp 21963 89
= 58 379
imp 21965 89
all 21966
spec 17777 208 2615
spec 235 1 2615
mp 235 21968 21969
spec 6415 127 6421
+ 208 5
= 21972 17
spec 436 5 2615
+ 6 17
= 21975 1
+ 51 13
+ 183 5
= 1 21978
= 21978 1
+ 4300 5
= 21981 1
+ 51 18
= 21983 231
refl 3477
law 21985
subst 21984 8 13 10681 21986
spec 4325 1 4330
subst 21982 3477 21977 21987 21988
= 21978 13
refl 7
law 21991
subst 21990 6 3523 4410 21992
subst 21980 4326 21977 21989 21993
subst 21979 7 21977 21994 21992
+ 231 5
spec 4328 1 4329
spec 4327 5 21997
= 21975 42
= 1 3484
= 3484 1
s 3763
= 4395 208
refl 22002
law 22004
subst 22003 3763 1 15048 22005
addS 1 0
law 22007
subst 22001 22002 208 22006 22008
refl 3482
law 22010
subst 22000 3482 208 22009 22011
subst 13555 3482 231 3488 22012
refl 21972
law 22014
subst 21999 208 231 22013 22015
subst 21976 21996 21977 21998 22016
subst 21976 21977 7 21995 22017
subst 21976 7 17 2615 22018
mp 21973 21974 22019
intro 22020
mp 438 21971 22021
mp 15008 22022 2615
mp 2025 21970 22023
* 17907 5
s 21345
= 22025 22026
imp 22027 89
all 22028
imp 22029 89
imp 22030 89
all 22031
imp 22032 89
* 12528 1
* 12527 12527
* 12527 22035
s 22036
= 22034 22037
imp 22038 89
all 22039
= 231 12527
imp 22041 89
all 22042
imp 22043 89
spec 361 395 2615
= 231 583
imp 22046 89
all 22047
imp 22048 89
imp 244 22049
imp 5077 22050
spec 251 183 2615
spec 22051 379 22052
mp 5073 22053 19174
mp 5329 22054 2615
mp 22044 22045 22055
* 578 705
s 22057
* 22058 5
s 21330
= 22059 22060
imp 22061 89
all 22062
imp 22063 89
imp 22064 89
all 22065
imp 22066 89
* 576 17
* 576 17906
* 22068 22069
+ 22070 5
* 17907 22071
= 22072 22026
imp 22073 89
all 22074
imp 22075 89
* 298 12527
* 3431 22077
+ 22078 1
spec 22065 22079 2615
* 12528 22079
* 16970 22078
s 22082
= 22081 22083
spec 22074 22078 2615
= 22072 1
* 12528 22078
+ 22087 22034
* 17907 22070
+ 22089 22025
= 22090 1
+ 22087 22037
* 17906 17906
* 17906 22093
s 22094
+ 22089 22095
= 22096 1
* 528 22078
s 22098
+ 22087 22099
* 16908 22070
s 22101
+ 22089 22102
= 22103 1
+ 12528 528
* 22105 22078
s 22106
+ 17907 16908
* 22108 22070
s 22109
* 1 22070
s 22111
= 22110 22112
= 1 16999
= 16999 1
+ 298 183
* 22116 527
s 22117
+ 576 298
* 22119 534
s 22120
= 22121 1
+ 12527 528
s 22123
= 1 22108
+ 17907 1
+ 17906 1
s 22127
= 22126 22128
spec 11 12527 2615
spec 22129 528 22130
refl 22105
law 22132
subst 22125 22105 22124 22131 22133
= 22121 208
* 22119 1
+ 586 303
= 22136 22137
+ 578 5
* 22139 1
+ 18465 59
= 22140 22141
all 22142
spec 80 298 2615
spec 22143 183 22144
spec 22138 527 22145
refl 22118
law 22147
subst 22135 22117 22123 22146 22148
subst 22122 22124 22105 22134 22149
s 8858
= 16999 22151
+ 298 17
s 22153
= 1 22119
addS 298 17
law 22156
refl 22116
law 22158
subst 22155 22116 22154 22157 22159
= 578 208
+ 576 127
= 1 22162
refl 22153
law 22164
subst 22163 22153 142 2615 22165
refl 576
law 22167
subst 22161 142 22153 22166 22168
subst 19732 22154 22116 22160 22169
refl 16970
law 22171
subst 22152 576 22116 22170 22172
subst 22115 22118 22105 22150 22173
subst 22114 16970 22105 22174 22172
refl 22107
law 22176
subst 22113 22105 16970 22175 22177
+ 22087 22098
s 22179
+ 22089 22101
s 22181
= 22182 208
= 1 22109
* 22108 1
* 17907 1
* 16908 1
+ 22186 22187
= 22185 22188
+ 22058 5
* 22190 1
* 22058 1
+ 22192 59
= 22191 22193
all 22194
spec 80 12528 2615
spec 22195 528 22196
spec 22189 22078 22197
refl 22106
law 22199
subst 22184 22106 22179 22198 22200
refl 22180
law 22202
subst 22183 22179 22106 22201 22203
addS 22087 22098
law 22205
subst 22104 22180 22107 22204 22206
subst 22104 22107 22083 22178 22207
+ 22089 208
= 22096 22209
= 1 22101
= 22101 1
* 183 3431
* 527 22077
* 22213 22214
* 534 22069
* 1 22216
= 22217 22094
* 298 22068
= 1 22219
= 22219 1
* 298 7523
* 298 17
* 576 22223
= 22224 586
refl 22222
law 22226
subst 22225 7523 527 2615 22227
+ 21768 1192
+ 1448 22229
+ 5 22230
= 1 22224
= 22224 1
+ 5 1448
* 14482 22234
* 13557 20160
= 22236 1
+ 22234 22229
+ 20160 1
+ 17 12748
= 22239 22240
spec 4441 1448 4442
spec 22241 22229 22242
* 51 22234
* 127 22234
+ 22244 22245
* 51 20160
* 142 20160
+ 22247 22248
= 22249 1
+ 22234 22245
+ 20160 22248
= 22252 22239
= 22248 1
+ 1192 21768
+ 1 16207
= 21462 22256
spec 15 1192 2615
spec 22257 21768 22258
* 127 1448
+ 163 22260
* 142 8714
+ 161 22262
= 22263 1
+ 1192 22260
+ 16207 22262
= 22266 21462
= 22262 1
* 5 363
* 17 2138
= 22270 70
refl 22269
law 22272
subst 22271 363 8714 20542 22273
* 1192 17
* 16207 1
* 17 1835
= 22276 22277
spec 8883 127 8884
spec 22278 17 22279
* 163 17
* 161 127
= 22282 1030
refl 22281
law 22284
subst 22283 163 1192 20870 22285
= 1 22282
* 161 1
* 142 70
= 22288 22289
spec 14431 5 14432
spec 22290 17 22291
subst 22287 22281 22260 22292 22285
subst 22268 22281 22275 22286 22293
subst 22268 22275 22269 22280 22294
subst 22268 22269 21768 22274 22295
refl 22265
law 22297
subst 22267 22260 21768 22296 22298
+ 1 22262
= 22263 22300
refl 22261
law 22302
subst 22301 163 1192 20870 22303
subst 22264 22265 22255 22299 22304
* 142 25
+ 161 1835
= 22306 22307
spec 13830 5 13831
spec 22308 1448 22309
subst 22254 22261 22255 22305 22310
subst 22254 22255 22229 22259 22311
refl 22251
law 22313
subst 22253 22245 22229 22312 22314
+ 1 22248
= 22249 22316
= 22247 1
* 51 1448
+ 734 22319
+ 4344 20916
= 22321 1
+ 5 22319
+ 17 20916
= 22324 25
spec 56 1448 2615
refl 22323
law 22327
subst 22325 22319 1448 22326 22328
+ 1 20916
= 22321 22330
refl 22320
law 22332
subst 22331 734 5 4350 22333
subst 22322 22323 22234 22329 22334
spec 20936 1448 20937
subst 22318 22320 22234 22335 22336
refl 22246
law 22338
subst 22317 22244 22234 22337 22339
subst 22250 22251 22238 22315 22340
spec 21026 22234 21027
subst 22237 22246 22238 22341 22342
subst 22237 22238 22231 22243 22343
* 14482 7523
* 13557 22223
= 22346 21024
= 22223 1
* 4300 5
* 14482 17
= 22350 1
+ 734 69
+ 4344 363
= 22353 1
+ 5 69
+ 17 363
= 22356 25
refl 22355
law 22358
subst 22357 69 1448 3868 22359
= 22353 21793
refl 22352
law 22362
subst 22361 734 5 4350 22363
subst 22354 22355 22234 22360 22364
= 21006 21009
spec 3527 17 3528
spec 22366 5 22367
subst 22351 22352 22234 22365 22368
= 22223 1396
refl 7523
law 22371
subst 22370 183 4300 13583 22372
subst 22348 22349 22234 22369 22373
refl 22345
law 22375
subst 22347 7523 22234 22374 22376
* 1 22223
= 22224 22378
subst 22379 298 14482 20516 22227
subst 22233 22345 22235 22377 22380
subst 22233 22235 22231 22344 22381
subst 22232 22222 22231 22382 22227
+ 5 1192
* 4300 22384
+ 17 16207
* 14482 22386
= 22387 1
+ 1448 21768
+ 22384 22389
+ 8714 21863
+ 22386 22391
= 22392 1
+ 1192 22389
+ 5 22394
+ 16207 22391
+ 17 22396
= 22397 25
= 22396 1
+ 1448 22255
+ 16207 21863
+ 8714 22401
= 22402 12748
refl 22400
law 22404
subst 22403 22255 22229 22259 22405
+ 16207 12748
+ 8714 21462
= 22407 22408
+ 869 8
+ 869 1
+ 5 22411
= 22410 22412
all 22413
spec 34 1192 2615
spec 22414 1448 22415
spec 22409 21768 22416
subst 22399 22400 22230 22406 22417
refl 22395
law 22419
subst 22398 22394 22230 22418 22420
+ 22386 1
+ 17 21462
= 22422 22423
spec 4441 1192 4442
spec 22424 22389 22425
subst 22393 22395 22231 22421 22426
* 51 22384
* 17 22384
+ 22428 22429
* 51 22386
* 127 22386
+ 22431 22432
= 22433 1
+ 22384 22429
+ 22386 22432
= 22436 22422
= 22432 1
+ 69 21899
* 127 16207
+ 363 22440
= 22441 1
+ 1448 21899
+ 8714 22440
= 22444 12748
= 22440 1
* 1448 127
spec 9991 127 9992
* 363 142
= 22449 9548
refl 21909
law 22451
subst 22450 69 1448 3868 22452
= 1 22449
spec 10003 127 10004
subst 22454 21909 21899 22455 22452
subst 22446 21909 22447 22453 22456
subst 22446 22447 21768 22448 22457
refl 22443
law 22459
subst 22445 21899 21768 22458 22460
+ 1 22440
= 22441 22462
refl 22439
law 22464
subst 22463 69 1448 3868 22465
subst 22442 22443 22389 22461 22466
* 127 25
+ 363 253
= 22468 22469
spec 20364 5 20365
spec 22470 1192 22471
subst 22438 22439 22389 22467 22472
refl 22435
law 22474
subst 22437 22429 22389 22473 22475
+ 1 22432
= 22433 22477
= 22431 1
+ 734 21579
* 51 16207
+ 4344 22481
= 22482 1
+ 5 21579
+ 17 22481
= 22485 25
spec 56 1192 2615
refl 22484
law 22488
subst 22486 21579 1192 22487 22489
+ 1 22481
= 22482 22491
refl 22480
law 22493
subst 22492 734 5 4350 22494
subst 22483 22484 22384 22490 22495
spec 20936 1192 20937
subst 22479 22480 22384 22496 22497
refl 22430
law 22499
subst 22478 22428 22384 22498 22500
subst 22434 22435 22390 22476 22501
spec 22366 22384 22367
subst 22388 22430 22390 22502 22503
subst 22388 22390 22231 22427 22504
* 4300 3431
* 14482 22068
= 22507 21006
= 22068 1
* 14482 5
* 13557 17
= 22511 1
+ 734 163
+ 4344 161
= 22514 1
+ 5 163
+ 17 161
= 22517 25
refl 22516
law 22519
subst 22518 163 1192 20870 22520
+ 1 161
= 22514 22522
refl 22513
law 22524
subst 22523 734 5 4350 22525
subst 22515 22516 22384 22521 22526
spec 21026 5 21027
subst 22512 22513 22384 22527 22528
= 22068 1396
refl 3431
law 22531
subst 22530 298 14482 20516 22532
subst 22509 22510 22384 22529 22533
refl 22506
law 22535
subst 22508 3431 22384 22534 22536
* 1 22068
= 22219 22538
refl 22213
law 22540
subst 22539 183 4300 13583 22541
subst 22221 22506 22385 22537 22542
subst 22221 22385 22231 22505 22543
subst 22221 22231 22222 22383 22544
subst 22221 22222 12527 22228 22545
subst 22220 22213 12527 22546 22541
* 17906 1
= 22548 22094
= 1 22216
= 22216 1
* 527 298
* 22552 12527
* 534 576
* 22554 17906
* 1 17906
= 22555 22556
spec 9865 298 9866
refl 22553
law 22559
subst 22557 22552 12527 22558 22560
= 1 22555
* 22554 1
* 534 586
= 22563 22564
spec 9886 298 9887
spec 22565 12527 22566
subst 22562 22553 22214 22567 22560
subst 22551 22553 22035 22561 22568
refl 22214
law 22570
subst 22550 22214 22035 22569 22571
refl 22036
law 22573
subst 22549 22035 22214 22572 22574
subst 22218 12527 22213 22547 22575
* 22068 1
* 16908 22577
* 22219 5361
= 22578 22579
* 16954 59
* 583 5416
= 22581 22582
all 22583
* 15528 59
* 1003 70
= 22585 22586
all 22587
all 22588
spec 369 183 2615
spec 22589 527 22590
spec 22584 3431 22591
spec 22580 22077 22592
subst 22212 22215 22036 22576 22593
refl 22098
law 22595
subst 22211 22098 22036 22594 22596
refl 22092
law 22598
subst 22210 22036 22098 22597 22599
subst 22097 22100 22083 22208 22600
+ 22089 1
= 22090 22602
refl 22088
law 22604
subst 22603 22034 22037 2615 22605
subst 22091 22092 22083 22601 22606
+ 22070 1
* 17907 22608
+ 22089 22186
= 22609 22610
* 22058 8
+ 22059 22192
= 22612 22613
all 22614
spec 74 12528 2615
spec 22615 22078 22616
spec 22611 1 22617
subst 22086 22088 22083 22607 22618
mp 22084 22085 22619
intro 22620
mp 22076 22080 22621
intro 22622
mp 22067 2615 22623
intro 22624
gen 22625
mp 22040 22056 22626
intro 22627
dne 22628
mp 22033 2615 22629
intro 22630
gen 22631
mp 21967 22024 22632
intro 22633
dne 22634
mp 21964 2615 22635
intro 22636
gen 22637
mp 393 2615 22638
intro 22639
dne 22640
intro 22641
intro 22642
intro 22643
intro 22644
gen 22645
gen 22646
gen 22647
gen 22648
mp 416 21954 22649
intro 22650
* 2138 69
= 22652 1
* 127 83
* 127 69
* 142 22655
= 22656 1
* 127 8864
* 161 163
= 1 22659
spec 22290 70 22291
refl 365
law 22662
subst 22660 365 22658 22661 22663
= 22656 1835
= 22655 1
* 17 163
= 1 22667
= 22667 1
= 22667 70
refl 8864
law 22671
subst 22670 70 1396 7241 22672
subst 22669 21897 21764 21918 22673
subst 22668 8864 21764 22674 22672
* 17 64
= 22260 1
* 1 69
= 22269 59
refl 22678
law 22680
subst 22679 69 1448 3868 22681
* 1396 5
spec 9916 5 9917
* 70 5
= 22281 1396
refl 22685
law 22687
subst 22686 70 1396 7241 22688
= 1 22281
spec 8882 5 9931
subst 22690 22685 22676 22691 22688
subst 22677 22685 22683 22689 22692
subst 22677 22683 22678 22684 22693
subst 22677 22678 21764 22682 22694
= 22655 253
refl 83
law 22697
subst 22696 59 64 8875 22698
subst 22666 22676 21764 22695 22699
subst 22666 21764 8864 22675 22700
refl 22654
law 22702
subst 22665 83 8864 22701 22703
subst 22657 22658 365 22664 22704
spec 20850 59 20851
subst 22653 22654 365 22705 22706
gen 22707
gen 22708
gen 22709
gen 22710
mp 370 22651 22711
intro 22712
* 17 13150
s 22714
= 7526 22715
imp 22716 89
all 22717
imp 22718 89
s 59
* 6 22720
= 22721 356
spec 22717 22720 2615
s 64
* 208 22724
* 1 1384
s 22726
= 22725 22727
* 6 5
s 22729
* 16627 22730
= 22731 1
+ 1384 22726
+ 1384 22733
+ 1384 22734
+ 1 22735
+ 1 22736
+ 1 22737
+ 51 22738
+ 51 22739
* 208 208
* 208 22741
s 22742
* 6 13126
s 22744
= 1 22745
= 22745 1
+ 22739 51
+ 354 355
+ 354 22749
+ 354 22750
+ 5 22751
+ 5 22752
+ 5 22753
+ 51 22754
+ 22755 51
= 22756 1
+ 22738 51
+ 51 22758
+ 22754 51
+ 51 22760
= 22761 231
= 22760 1
+ 51 22737
+ 1 22764
spec 3478 22737 3480
+ 22737 51
+ 1 22767
+ 22753 51
+ 5 22769
= 22770 8
= 22769 1
+ 51 22736
+ 1 22773
spec 3478 22736 3480
+ 22736 51
+ 1 22776
+ 22752 51
+ 5 22778
= 22779 8
= 22778 1
+ 51 22735
+ 1 22782
spec 3478 22735 3480
+ 22735 51
+ 1 22785
+ 22751 51
+ 5 22787
= 22788 8
= 22787 1
+ 51 22734
+ 1384 22791
+ 354 231
+ 354 1
+ 51 22794
= 22793 22795
+ 13150 8
+ 5 13208
= 22797 22798
all 22799
spec 34 1384 2615
spec 22800 51 22801
spec 22796 22734 22802
+ 22734 51
+ 1384 22804
+ 22750 51
+ 354 22806
= 22807 22794
= 22806 1
+ 51 22733
+ 1384 22810
spec 22796 22733 22802
+ 22733 51
+ 1384 22813
+ 22749 51
+ 354 22815
= 22816 22794
= 22815 1
+ 51 22726
+ 1384 22819
spec 22796 22726 22802
+ 22726 51
+ 1384 22822
+ 355 51
+ 354 22824
= 22825 22794
+ 355 1
+ 1 355
= 22827 22828
spec 15 22726 2615
spec 22829 51 22830
refl 22823
law 22832
subst 22826 22822 22819 22831 22833
+ 22749 1
+ 354 22827
= 22835 22836
+ 13150 5
+ 22838 1
= 22839 22797
all 22840
spec 23 1384 2615
spec 22841 22726 22842
spec 22837 51 22843
subst 22818 22823 22820 22834 22844
subst 22818 22820 22810 22821 22845
refl 22814
law 22847
subst 22817 22813 22810 22846 22848
+ 22750 1
+ 354 22835
= 22850 22851
spec 22841 22733 22842
spec 22852 51 22853
subst 22809 22814 22811 22849 22854
subst 22809 22811 22791 22812 22855
refl 22805
law 22857
subst 22808 22804 22791 22856 22858
+ 22751 1
+ 354 22850
= 22860 22861
spec 22841 22734 22842
spec 22862 51 22863
subst 22790 22805 22792 22859 22864
subst 22790 22792 22782 22803 22865
refl 22786
law 22867
subst 22789 22785 22782 22866 22868
+ 22752 1
+ 5 22860
= 22870 22871
spec 22 22735 3495
spec 22872 51 22873
subst 22781 22786 22783 22869 22874
subst 22781 22783 22773 22784 22875
refl 22777
law 22877
subst 22780 22776 22773 22876 22878
+ 22753 1
+ 5 22870
= 22880 22881
spec 22 22736 3495
spec 22882 51 22883
subst 22772 22777 22774 22879 22884
subst 22772 22774 22764 22775 22885
refl 22768
law 22887
subst 22771 22767 22764 22886 22888
+ 22754 1
+ 5 22880
= 22890 22891
spec 22 22737 3495
spec 22892 51 22893
subst 22763 22768 22765 22889 22894
subst 22763 22765 22739 22766 22895
refl 22759
law 22897
subst 22762 22758 22739 22896 22898
+ 22755 1
+ 51 22890
= 22900 22901
spec 4328 22738 4329
spec 22902 51 22903
subst 22757 22759 22740 22899 22904
s 22739
= 1 22756
+ 22739 0
s 22908
+ 22755 0
s 22910
= 22911 208
add0 22739
law 22913
refl 22909
law 22915
subst 22912 22908 22739 22914 22916
addS 22739 0
law 22918
subst 22757 22909 22906 22917 22919
refl 22748
law 22921
subst 22907 22748 22906 22920 22922
= 22745 208
= 22744 1
+ 1 1384
+ 1 22926
+ 51 22927
* 231 22928
* 3523 13145
= 22930 1
+ 1 22734
+ 22928 22932
+ 5 22750
+ 13145 22934
= 22935 1
+ 22927 22932
+ 51 22937
+ 13144 22934
+ 51 22939
= 22940 231
= 22939 1
+ 22926 22932
+ 1 22943
+ 13143 22934
+ 5 22945
= 22946 8
= 22945 1
+ 1384 22932
+ 1 22949
+ 354 22934
+ 5 22951
= 22952 8
+ 354 8
+ 5 22794
= 22954 22955
spec 22800 1 22801
spec 22956 22734 22957
refl 22950
law 22959
subst 22953 22949 22736 22958 22960
+ 13143 1
= 22962 22955
spec 22 1384 3495
spec 22963 22932 22964
subst 22948 22950 22737 22961 22965
refl 22944
law 22967
subst 22947 22943 22737 22966 22968
+ 13144 1
+ 5 22962
= 22970 22971
spec 22 22926 3495
spec 22972 22932 22973
subst 22942 22944 22738 22969 22974
refl 22938
law 22976
subst 22941 22937 22738 22975 22977
+ 13145 1
+ 51 22970
= 22979 22980
spec 4328 22927 4329
spec 22981 22932 22982
subst 22936 22938 22739 22978 22983
* 51 22928
* 1 22928
+ 22985 22986
* 51 13145
* 5 13145
+ 22988 22989
= 22990 1
+ 22928 22986
+ 13145 22989
= 22993 22979
= 22989 1
* 1 22927
+ 52 22996
* 5 13144
+ 3582 22998
= 22999 1
+ 1 22996
+ 5 22998
= 23002 8
= 22998 1
* 1 22926
+ 1384 23005
* 5 13143
+ 354 23007
= 23008 22794
* 5 8
+ 354 59
= 23010 23011
spec 73 1 3601
spec 23012 1384 23013
refl 23006
law 23015
subst 23009 23005 22733 23014 23016
spec 23012 22926 23013
subst 23004 23006 22734 23017 23018
refl 23001
law 23020
subst 23003 22996 22734 23019 23021
+ 1 22998
= 22999 23023
refl 22997
law 23025
subst 23024 52 1 3588 23026
subst 23000 23001 22932 23022 23027
spec 3600 22927 3602
subst 22995 22997 22932 23028 23029
refl 22992
law 23031
subst 22994 22986 22932 23030 23032
+ 1 22989
= 22990 23034
= 22988 1
* 51 22927
+ 4342 23037
* 51 13144
+ 4342 23039
= 23040 1
+ 51 23037
+ 51 23039
= 23043 231
= 23039 1
* 51 22926
+ 55 23046
* 51 13143
+ 734 23048
= 23049 1
+ 1 23046
+ 5 23048
= 23052 8
= 23048 1
* 51 1384
+ 55 23055
* 51 354
+ 734 23057
= 23058 1
+ 1 23055
+ 5 23057
= 23061 8
spec 56 1384 2615
refl 23060
law 23064
subst 23062 23055 1384 23063 23065
+ 1 23057
= 23058 23067
refl 23056
law 23069
subst 23068 55 1 3512 23070
subst 23059 23060 22926 23066 23071
spec 4367 1 4368
spec 4366 1384 23073
subst 23054 23056 22926 23072 23074
refl 23051
law 23076
subst 23053 23046 22926 23075 23077
+ 1 23048
= 23049 23079
refl 23047
law 23081
subst 23080 55 1 3512 23082
subst 23050 23051 22927 23078 23083
spec 4366 22926 23073
subst 23045 23047 22927 23084 23085
refl 23042
law 23087
subst 23044 23037 22927 23086 23088
+ 1 23039
= 23040 23090
refl 23038
law 23092
subst 23091 4342 51 4356 23093
subst 23041 23042 22928 23089 23094
spec 4363 22927 4369
subst 23036 23038 22928 23095 23096
refl 22987
law 23098
subst 23035 22985 22928 23097 23099
subst 22991 22992 22933 23033 23100
spec 3527 1 3528
spec 3526 22928 23102
subst 22931 22987 22933 23101 23103
subst 22931 22933 22739 22984 23104
* 231 22741
* 3523 13126
= 23107 3524
= 13126 1
* 231 231
= 13384 1
+ 231 22926
spec 4327 22926 21997
* 1 231
+ 4361 23114
= 13389 1
+ 231 23114
= 13392 4326
= 13261 1
+ 52 1384
+ 1 354
= 13271 23121
refl 23120
law 23123
subst 23122 52 1 3588 23124
spec 3600 1 3602
subst 23119 23120 22926 23125 23126
refl 23117
law 23128
subst 23118 23114 22926 23127 23129
+ 1 13261
= 13389 23131
= 4333 1
= 4343 1
+ 51 55
= 4347 231
refl 23135
law 23137
subst 23136 55 1 3512 23138
= 4343 3516
refl 4362
law 23141
subst 23140 4342 51 4356 23142
subst 23134 23135 231 23139 23143
spec 4363 1 4369
subst 23133 4362 231 23144 23145
refl 23115
law 23147
subst 23132 4361 231 23146 23148
subst 23116 23117 23112 23130 23149
spec 3526 231 23102
subst 23111 23115 23112 23150 23151
subst 23111 23112 22928 23113 23152
* 231 208
= 13410 3524
refl 23154
law 23156
subst 23155 208 231 22013 23157
* 1 6
= 13126 23159
refl 22741
law 23161
subst 23160 208 231 22013 23162
subst 23109 23154 23110 23158 23163
subst 23109 23110 22928 23153 23164
refl 23106
law 23166
subst 23108 22741 22928 23165 23167
* 1 13126
= 22744 23169
refl 22742
law 23171
subst 23170 208 231 22013 23172
subst 22925 23106 22929 23168 23173
subst 22925 22929 22739 23105 23174
refl 22743
law 23176
subst 22924 22742 22739 23175 23177
subst 22747 22906 22748 22923 23178
subst 22747 22748 22740 22905 23179
subst 22746 22743 22740 23180 23177
+ 51 22926
* 11138 23182
* 13257 13155
= 23184 1
+ 1 22932
+ 51 23186
+ 23182 23187
+ 5 22934
+ 51 23189
+ 13155 23190
= 23191 1
+ 22926 23187
+ 51 23193
+ 13143 23190
+ 51 23195
= 23196 231
= 23195 1
+ 1384 23187
+ 1 23199
+ 354 23190
+ 5 23201
= 23202 8
= 23201 1
+ 1384 23186
+ 51 23205
+ 354 23189
+ 51 23207
= 23208 231
= 23207 1
spec 22956 22932 22957
subst 23210 22950 22737 22961 23211
refl 23206
law 23213
subst 23209 23205 22737 23212 23214
spec 22796 23186 22802
subst 23204 23206 22764 23215 23216
refl 23200
law 23218
subst 23203 23199 22764 23217 23219
spec 22963 23187 22964
subst 23198 23200 22765 23220 23221
subst 23198 22765 22739 22766 23222
refl 23194
law 23224
subst 23197 23193 22739 23223 23225
+ 13155 1
+ 51 22962
= 23227 23228
spec 4328 22926 4329
spec 23229 23187 23230
subst 23192 23194 22740 23226 23231
* 51 23182
* 231 23182
+ 23233 23234
* 51 13155
* 3523 13155
+ 23236 23237
= 23238 1
+ 23182 23234
+ 13155 23237
= 23241 23227
= 23237 1
+ 1 22733
+ 23182 23244
+ 5 22749
+ 13155 23246
= 23247 1
+ 22926 23244
+ 51 23249
+ 13143 23246
+ 51 23251
= 23252 231
= 23251 1
+ 1384 23244
+ 1 23255
+ 354 23246
+ 5 23257
= 23258 8
spec 22956 22733 22957
refl 23256
law 23261
subst 23259 23255 22932 23260 23262
spec 22963 23244 22964
subst 23254 23256 23186 23263 23264
refl 23250
law 23266
subst 23253 23249 23186 23265 23267
spec 23229 23244 23230
subst 23248 23250 23187 23268 23269
* 1 23182
+ 23233 23271
* 5 13155
+ 23236 23273
= 23274 1
+ 23182 23271
+ 13155 23273
= 23277 23227
= 23273 1
+ 52 23005
+ 3582 23007
= 23281 1
+ 1 23005
+ 5 23007
= 23284 8
refl 23283
law 23286
subst 23285 23005 22733 23014 23287
+ 1 23007
= 23281 23289
refl 23280
law 23291
subst 23290 52 1 3588 23292
subst 23282 23283 23244 23288 23293
spec 3600 22926 3602
subst 23279 23280 23244 23294 23295
refl 23276
law 23297
subst 23278 23271 23244 23296 23298
+ 1 23273
= 23274 23300
= 23236 1
+ 4342 23046
+ 4342 23048
= 23304 1
+ 51 23046
+ 51 23048
= 23307 231
refl 23306
law 23309
subst 23308 23046 22926 23075 23310
= 23304 23079
refl 23303
law 23313
subst 23312 4342 51 4356 23314
subst 23305 23306 23182 23311 23315
spec 4363 22926 4369
subst 23302 23303 23182 23316 23317
refl 23272
law 23319
subst 23301 23233 23182 23318 23320
subst 23275 23276 23245 23299 23321
spec 3526 23182 23102
subst 23243 23272 23245 23322 23323
subst 23243 23245 23187 23270 23324
refl 23240
law 23326
subst 23242 23234 23187 23325 23327
+ 1 23237
= 23238 23329
refl 23235
law 23331
subst 23330 23233 23182 23318 23332
subst 23239 23240 23188 23328 23333
* 13257 1
+ 55 3524
= 23335 23336
spec 3527 231 3528
spec 23337 23182 23338
subst 23185 23235 23188 23334 23339
subst 23185 23188 22740 23232 23340
* 208 1
s 23342
* 11138 23343
* 13257 22730
= 23345 23335
= 22730 1
+ 22926 51
= 13334 1
+ 51 1384
+ 1 23350
spec 3478 1384 3480
+ 1384 51
+ 1 23353
= 13340 8
= 22794 23121
spec 15 1384 2615
spec 23356 51 23357
refl 23354
law 23359
subst 23355 23353 23350 23358 23360
spec 22963 51 22964
subst 23349 23354 23351 23361 23362
subst 23349 23351 23182 23352 23363
s 22926
= 1 13334
+ 22926 0
s 23367
+ 13143 0
s 23369
= 23370 208
add0 22926
law 23372
refl 23368
law 23374
subst 23371 23367 22926 23373 23375
addS 22926 0
law 23377
subst 23349 23368 23365 23376 23378
refl 23348
law 23380
subst 23366 23348 23365 23379 23381
= 22730 208
= 22729 1
* 231 1
* 3523 5
= 23386 1
+ 55 1384
+ 734 354
= 23389 23121
refl 23388
law 23391
subst 23390 55 1 3512 23392
spec 3526 1 23102
subst 23387 23388 22926 23393 23394
= 22729 64
refl 23342
law 23397
subst 23396 208 231 22013 23398
subst 23384 23385 22926 23395 23399
refl 23343
law 23401
subst 23383 23342 22926 23400 23402
subst 23347 23365 23348 23382 23403
subst 23347 23348 23182 23364 23404
refl 23344
law 23406
subst 23346 23343 23182 23405 23407
* 1 22730
= 22731 23409
s 208
= 16627 1
+ 231 51
+ 3523 51
= 23414 1
+ 51 3482
= 13304 231
refl 23416
law 23418
subst 23417 3482 231 3488 23419
spec 4327 51 21997
subst 23415 23416 11138 23420 23421
s 231
= 1 23414
+ 231 0
s 23425
+ 3523 0
s 23427
= 23428 208
add0 231
law 23430
refl 23426
law 23432
subst 23429 23425 231 23431 23433
addS 231 0
law 23435
subst 23415 23426 23423 23434 23436
refl 23413
law 23438
subst 23424 23413 23423 23437 23439
= 16627 208
refl 23411
law 23442
subst 23441 208 231 22013 23443
subst 23412 23423 23413 23440 23444
subst 23412 23413 11138 23422 23445
* 23411 23343
refl 23447
law 23448
subst 23410 23411 11138 23446 23449
subst 22732 23344 23183 23408 23450
subst 22732 23183 22740 23341 23451
subst 22732 22740 22743 23181 23452
subst 22728 208 5 7994 23453
mp 22722 22723 23454
intro 23455
mp 22719 2615 23456
intro 23457
gen 23458
mp 211 7987 23459
intro 23460
dne 23461
intro 23462
gen 23463
mp 362 22713 23464
intro 23465
spec 213 1 2615
mp 207 23467 7842
intro 23468
gen 23469
mp 353 23466 23470
intro 23471
imp 331 89
all 23473
= 18291 17
imp 23475 89
all 23476
imp 23477 89
imp 23478 89
imp 631 23479
imp 23480 89
imp 23481 89
all 23482
imp 23483 89
* 208 5
spec 315 23485 2615
spec 23484 17 23486
imp 8458 89
spec 8457 1 2615
imp 18298 639
* 396 1
+ 23491 5
= 23492 527
imp 23493 89
all 23494
imp 23495 89
imp 23496 89
imp 8462 23497
imp 23498 89
imp 23499 8471
all 23500
= 324 534
imp 23502 89
all 23503
imp 23504 89
imp 23505 89
imp 322 23506
imp 23507 89
imp 23508 8481
all 23509
all 23510
spec 344 127 2615
spec 23511 17 23512
spec 23501 5 23513
spec 23490 1 23514
mp 331 23515 2615
mp 340 23489 23516
intro 23517
mp 23488 2615 23518
intro 23519
gen 23520
mp 23474 23487 23521
intro 23522
dne 23523
gen 23524
gen 23525
gen 23526
mp 351 23472 23527
intro 23528
mp 330 2615 18414
intro 23530
dne 23531
mp 322 2615 23532
mp 328 2615 2615
intro 23534
intro 23535
mp 330 2615 23536
intro 23537
dne 23538
spec 479 1 2615
= 1 18427
subst 23541 324 142 2615 18435
subst 2943 324 333 18436 23542
mp 334 23540 23543
intro 23544
mp 481 2615 23545
intro 23546
gen 23547
mp 327 23539 23548
intro 23549
dne 23550
mp 337 23533 23551
intro 23552
intro 23553
gen 23554
gen 23555
gen 23556
gen 23557
mp 345 23529 23558
intro 23559
= 304 183
imp 23561 89
all 23562
imp 23563 89
imp 23564 89
imp 302 23565
imp 23566 89
imp 23567 89
all 23568
imp 23569 89
imp 314 23570
all 23571
= 7999 0
imp 23573 89
all 23574
imp 23575 89
imp 23576 89
imp 7998 23577
imp 23578 89
imp 23579 89
all 23580
imp 23581 89
ind 314
+ 58 0
= 23584 0
imp 23585 89
all 23586
imp 23587 89
imp 23588 89
imp 235 23589
imp 23590 89
spec 23580 0 2615
mp 235 2615 21969
* 208 0
+ 23594 0
= 23595 0
spec 23586 0 2615
* 6 0
+ 23598 0
= 23599 1
mul0 208
law 23601
add0 23594
law 23603
subst 23600 23594 0 23602 23604
mp 23596 23597 23605
intro 23606
mp 23588 23593 23607
intro 23608
mp 23591 23592 23609
intro 23610
mp 23582 23583 23611
+ 586 5
= 23613 298
imp 23614 89
all 23615
imp 23616 89
imp 23617 89
imp 8014 23618
imp 23619 89
imp 23620 89
all 23621
imp 23622 89
mp 308 2615 2615
intro 23624
intro 23625
mp 310 2615 23626
intro 23627
dne 23628
+ 18465 5
= 23630 576
imp 23631 89
all 23632
imp 23633 89
imp 23634 89
imp 8029 23635
imp 23636 89
imp 23637 89
all 23638
imp 23639 89
= 6 298
imp 23641 89
= 16353 576
imp 23643 89
all 23644
imp 23645 89
+ 586 183
= 23647 298
imp 23648 89
all 23649
imp 23650 89
imp 23651 89
imp 23646 23652
imp 23653 89
spec 23638 6 2615
imp 4387 89
= 16358 5
imp 23657 89
all 23658
imp 23659 89
imp 23656 23660
imp 4545 23661
spec 225 6 2615
spec 23662 298 23663
mp 17692 23664 2615
mp 23642 23665 2615
mp 23646 2615 23666
+ 303 6
= 23668 183
spec 23649 1 2615
+ 583 183
= 23671 1
s 304
s 18457
= 23674 208
refl 23673
law 23676
subst 23675 304 17 2615 23677
addS 303 5
law 23679
subst 23672 23673 183 23678 23680
mp 23669 23670 23681
intro 23682
mp 23651 23667 23683
intro 23684
mp 23654 23655 23685
intro 23686
mp 23640 2615 23687
intro 23688
+ 586 0
= 23690 298
imp 23691 89
all 23692
imp 23693 89
imp 23694 89
imp 5077 23695
imp 23696 89
spec 23638 0 2615
spec 235 127 2615
mp 5077 2615 23699
* 298 208
+ 23701 0
= 23702 183
spec 23692 208 2615
+ 18874 0
= 23705 1
+ 303 298
= 18719 1
+ 64 1
+ 64 183
= 23709 23710
= 1 576
= 1 183
refl 6
law 23714
subst 23713 6 298 2615 23715
refl 298
law 23717
subst 23712 298 6 23716 23718
+ 58 6
refl 23720
law 23721
subst 23711 6 298 23719 23722
subst 23708 23668 183 23681 23723
mulS 298 1
law 23725
add0 23701
law 23727
subst 23706 23701 23707 23726 23728
subst 23706 23707 183 23724 23729
mp 23703 23704 23730
intro 23731
mp 23694 23700 23732
intro 23733
mp 23697 23698 23734
intro 23735
mp 23640 2615 23736
intro 23737
mp 23642 23689 23738
intro 23739
dne 23740
mp 23640 2615 23741
intro 23742
gen 23743
mp 307 23629 23744
intro 23745
dne 23746
intro 23747
mp 310 2615 18611
intro 23749
dne 23750
mp 302 23748 23751
mp 23623 2615 23752
intro 23753
gen 23754
mp 313 2615 23755
intro 23756
dne 23757
intro 23758
gen 23759
mp 23572 23612 23760
gen 23761
mp 316 23560 23762
intro 23763
= 8 298
imp 23765 89
all 23766
imp 23767 89
imp 23768 283
imp 244 23769
all 23770
imp 23771 287
imp 23772 89
imp 23773 89
imp 244 23774
imp 23775 89
imp 23776 89
all 23777
imp 23778 89
imp 295 23779
all 23780
imp 1767 283
imp 244 23782
all 23783
imp 23784 215
imp 23785 89
imp 23786 89
imp 244 23787
imp 23788 89
imp 23789 89
all 23790
imp 23791 89
ind 295
= 59 183
imp 23794 89
all 23795
imp 23796 89
imp 1767 23797
imp 244 23798
all 23799
imp 117 89
imp 23800 23801
imp 23802 89
imp 23803 89
imp 235 23804
imp 23805 89
spec 23790 208 2615
= 231 0
imp 23808 89
all 23809
imp 23810 89
spec 196 0 2615
spec 5086 1 5087
spec 5085 0 23813
mp 244 23814 2615
mp 1767 23815 2615
mp 23811 23812 23816
intro 23817
dne 23818
intro 23819
intro 23820
gen 23821
mp 23800 2615 23822
mp 117 23823 18273
intro 23824
mp 23803 23593 23825
intro 23826
mp 23806 23807 23827
intro 23828
mp 23792 23793 23829
= 8 576
imp 23831 89
all 23832
imp 23833 89
imp 23834 283
imp 244 23835
all 23836
imp 650 89
imp 23837 23838
imp 23839 89
imp 23840 89
imp 244 23841
imp 23842 89
imp 23843 89
all 23844
imp 23845 89
* 5 183
= 231 23847
imp 23848 89
all 23849
imp 23850 89
* 17 298
= 59 23852
imp 23853 89
all 23854
imp 23855 89
imp 23768 23856
imp 244 23857
all 23858
= 128 23847
imp 23860 89
all 23861
imp 23862 89
imp 23863 89
imp 23859 23864
imp 23865 89
imp 23866 89
imp 23851 23867
imp 23868 89
spec 23844 23159 2615
spec 250 6 11693
mp 244 23871 2615
spec 235 5 2615
mp 7862 23872 23873
mp 23851 2615 23874
imp 23713 89
spec 3876 183 3878
imp 378 431
imp 244 23878
spec 23879 1 2615
mp 244 23880 2615
spec 266 17 7743
spec 224 183 18963
mp 23768 23883 2615
mp 23876 23884 2615
mp 302 23882 23885
mp 279 23881 23886
mp 283 23877 23887
mp 23856 2615 23888
intro 23889
= 64 23847
spec 23854 5 2615
= 1396 23852
subst 2092 1 183 2615 3932
* 1 298
= 303 23895
spec 66 183 2615
spec 23896 5 23897
subst 23893 183 1 23894 23898
mp 23891 23892 23899
intro 23900
mp 23856 2615 23901
intro 23902
mp 23876 23890 23903
intro 23904
dne 23905
intro 23906
intro 23907
gen 23908
mp 23859 2615 23909
= 8 23847
imp 23911 89
all 23912
imp 23913 89
spec 12221 1 12222
spec 6510 23159 23915
mp 136 23916 2615
spec 274 1 2615
spec 273 6 23918
mp 7862 23919 23873
mp 23914 23917 23920
mp 23863 23910 23921
intro 23922
mp 23866 23875 23923
intro 23924
mp 23869 23870 23925
intro 23926
intro 23927
mp 136 2615 2615
intro 23929
intro 23930
mp 288 2615 23931
intro 23932
dne 23933
mp 136 23928 23934
intro 23935
mp 286 2615 2615
intro 23937
intro 23938
mp 288 2615 23939
intro 23940
dne 23941
mp 286 23936 23942
intro 23943
mp 289 2615 2615
intro 23945
intro 23946
mp 291 2615 23947
intro 23948
dne 23949
mp 289 23944 23950
intro 23951
mp 291 2615 17653
intro 23953
dne 23954
mp 244 23952 23955
intro 23956
mp 292 23957 2615
mp 23846 2615 23958
intro 23959
gen 23960
mp 294 2615 23961
intro 23962
dne 23963
intro 23964
gen 23965
mp 23781 23830 23966
gen 23967
mp 297 23764 23968
intro 23969
+ 13263 1
= 23971 69
imp 23972 89
all 23973
imp 23974 89
= 25 13263
imp 23976 89
all 23977
imp 23978 89
= 128 13806
imp 23980 89
all 23981
imp 23982 89
+ 13806 1
= 23984 5
imp 23985 89
all 23986
imp 23987 89
imp 23988 136
imp 23983 23989
spec 6511 3582 6512
spec 23990 59 23991
= 5 3582
spec 18966 3582 18967
= 1 13263
refl 3582
law 23996
subst 23995 3582 5 13274 23997
mp 23993 23994 23998
mp 23979 23992 23999
= 23984 163
imp 24001 89
all 24002
imp 24003 89
imp 244 24004
imp 6567 24005
= 162 1833
imp 24007 89
all 24008
imp 24009 89
imp 123 24010
imp 6571 24011
all 24012
= 7175 163
imp 24014 89
all 24015
imp 24016 89
imp 123 24017
imp 7498 24018
all 24019
all 24020
spec 172 5 2615
spec 24021 5 24022
spec 24013 51 24023
spec 24006 1 24024
mp 17684 24025 17686
mp 244 24026 2615
mp 23975 24000 24027
intro 24028
gen 24029
gen 24030
mp 275 23970 24031
intro 24032
+ 4391 1
= 24034 3484
imp 24035 89
all 24036
imp 24037 89
= 6932 18
imp 24039 89
all 24040
imp 24041 89
imp 24042 6508
all 24043
spec 181 5 2615
spec 24044 1 24045
spec 179 51 24046
= 184 3484
imp 24048 89
all 24049
imp 24050 89
= 24034 183
imp 24052 89
all 24053
imp 24054 89
+ 11117 1
= 24056 298
imp 24057 89
all 24058
imp 24059 89
= 24056 5
imp 24061 89
all 24062
imp 24063 89
imp 4545 24064
imp 24060 24065
+ 14509 1
= 24067 17
imp 24068 89
all 24069
imp 24070 89
= 24067 5
imp 24072 89
all 24073
imp 24074 89
imp 123 24075
imp 24071 24076
all 24077
spec 140 3484 2615
spec 24078 6 24079
spec 24066 3482 24080
= 3484 6
imp 4393 24064
spec 125 3484 2615
spec 24083 6 24084
subst 23713 6 3523 4410 23715
subst 4393 3523 6 24086 4390
mp 24082 24085 24087
mp 24055 24081 24088
= 7 3484
imp 24090 89
all 24091
imp 24092 89
imp 201 4545
imp 7510 24094
spec 6360 208 6361
spec 24095 3482 24096
mp 188 24097 2615
= 208 3482
imp 13555 201
spec 125 208 2615
spec 24100 3482 24101
subst 22000 3482 231 3488 22011
subst 13555 231 3482 24103 22013
mp 24099 24102 24104
mp 24093 24098 24105
mp 24051 24089 24106
mp 24038 24047 24107
intro 24108
gen 24109
gen 24110
mp 268 24033 24111
intro 24112
= 1835 363
imp 24114 89
all 24115
imp 24116 89
* 127 64
= 24118 69
spec 24115 64 2615
* 142 1448
= 24121 1
* 253 5
* 1833 17
= 24124 1396
refl 24123
law 24126
subst 24125 253 17 2615 24127
= 1 24124
spec 9928 5 14433
subst 24129 24123 24118 24130 24127
subst 24122 24123 69 24128 24131
mp 24119 24120 24132
intro 24133
mp 24117 2615 24134
intro 24135
gen 24136
mp 256 2615 24137
intro 24138
dne 24139
intro 24140
gen 24141
gen 24142
gen 24143
mp 265 24113 24144
intro 24145
+ 4342 1
= 24147 69
imp 24148 89
all 24149
imp 24150 89
= 231 4342
imp 24152 89
all 24153
imp 24154 89
= 24147 5
imp 24156 89
all 24157
imp 24158 89
imp 24159 244
imp 24155 24160
spec 5086 4342 5087
spec 24161 59 24162
= 51 4342
imp 3747 244
spec 125 51 2615
spec 24165 4342 24166
= 1 4342
refl 4342
law 24169
subst 24168 4342 51 4356 24170
mp 24164 24167 24171
mp 24155 24163 24172
= 24147 163
imp 24174 89
all 24175
imp 24176 89
imp 244 24177
imp 508 24178
= 19154 1833
imp 24180 89
all 24181
imp 24182 89
imp 123 24183
imp 374 24184
all 24185
spec 19169 5 19170
spec 24186 51 24187
spec 24179 1 24188
mp 240 24189 2615
mp 244 24190 2615
mp 24151 24173 24191
intro 24192
intro 24193
gen 24194
gen 24195
mp 252 24146 24196
intro 24197
gen 7868
mp 236 24198 24199
intro 24200
spec 6360 1 6361
spec 6418 5 24202
spec 16608 1 16609
mp 123 24204 2615
mp 202 24205 2615
mp 201 24203 24206
mp 219 24207 2615
mp 6443 6444 24208
intro 24209
dne 24210
intro 24211
intro 24212
gen 24213
gen 24214
mp 230 24201 24215
intro 24216
mp 207 23467 2615
spec 1987 1 2615
+ 576 5
= 24220 1
= 1 148
refl 150
law 24223
subst 24222 150 17 2615 24224
subst 2053 17 150 24225 7879
= 24220 143
+ 51 6366
+ 127 208
+ 142 6
= 1 24230
= 24230 1
+ 142 3523
= 24233 1
+ 51 6576
= 24235 231
spec 6924 1 6925
refl 11125
law 24238
subst 24236 128 6366 24237 24239
+ 142 231
+ 51 143
= 24241 24242
spec 19951 51 19952
spec 24243 1 24244
subst 24234 11125 24228 24240 24245
= 24230 143
refl 24229
law 24248
subst 24247 208 231 22013 24249
subst 24232 11124 24228 24246 24250
subst 24231 24229 24228 24251 24249
+ 14482 1
+ 13557 5
= 24254 1
+ 13557 1
= 24256 24242
spec 4328 127 4329
spec 24257 1 24258
subst 24255 11125 24228 24240 24259
= 24220 13
refl 680
law 24262
subst 24261 298 14482 20516 24263
subst 24221 24253 24228 24260 24264
subst 24221 24228 24229 24252 24265
subst 24227 208 5 7994 24266
subst 24221 150 17 24226 24267
mp 4941 24219 24268
intro 24269
mp 1989 2615 24270
intro 24271
gen 24272
mp 211 24218 24273
intro 24274
dne 24275
mp 4944 2615 24276
intro 24277
= 127 128
subst 24279 0 1 3941 6706
subst 6693 25 5 2615 24280
mp 37 2615 24281
intro 24282
dne 24283
mp 4944 2615 24284
intro 24285
mp 207 24278 24286
intro 24287
dne 24288
mp 4944 2615 24289
intro 24290
gen 24291
mp 122 2615 24292
intro 24293
dne 24294
intro 24295
intro 24296
gen 24297
gen 24298
mp 226 24217 24299
intro 24300
= 8 183
imp 24302 89
all 24303
imp 24304 89
imp 2533 24305
all 24306
imp 221 24307
all 24308
imp 112 89
imp 24310 1767
all 24311
ind 221
mp 112 2615 7761
intro 24314
dne 24315
intro 24316
gen 24317
mp 24312 24313 24318
= 25 298
imp 24320 89
all 24321
imp 24322 89
spec 190 1 2615
spec 189 17 24324
imp 23838 378
spec 24326 1 2615
imp 650 7478
spec 190 17 2615
spec 24328 1 24329
mp 136 24330 2615
subst 5081 208 5 7994 24331
mp 4944 2615 24332
intro 24333
mp 287 24327 24334
mp 279 24325 24335
subst 23834 208 5 7994 24336
mp 24323 2615 24337
intro 24338
gen 24339
mp 211 24218 24340
intro 24341
dne 24342
mp 24305 2615 24343
intro 24344
spec 112 6 2615
subst 23768 0 1 3941 24346
mp 24305 2615 24347
intro 24348
mp 207 24345 24349
intro 24350
dne 24351
intro 24352
gen 24353
intro 24354
gen 24355
mp 24309 24319 24356
mp 222 24301 24357
intro 24358
= 208 0
imp 24360 89
imp 13612 89
all 24362
imp 24363 89
imp 24361 24364
imp 213 24365
all 24366
imp 5480 89
= 0 208
imp 24369 89
all 24370
imp 24371 89
imp 24368 24372
ind 213
mp 5480 2615 5531
intro 24375
dne 24376
intro 24377
mp 24373 24374 24378
= 208 208
spec 24362 1 2615
mp 24380 24381 14000
intro 24382
intro 24383
intro 24384
gen 24385
mp 24367 24379 24386
mp 214 24359 24387
intro 24388
mp 201 24203 2615
spec 125 1 2615
spec 124 5 24391
mp 2092 24392 6230
mp 219 24390 24393
mp 6443 6444 24394
intro 24395
intro 24396
gen 24397
gen 24398
mp 205 24389 24399
intro 24400
nz 1
law 24402
+ 5 208
= 24404 4394
+ 1 6
= 24406 3763
= 6 0
imp 24407 24408
= 13432 13
= 183 5
imp 24410 24411
all 24412
spec 46 208 2615
spec 24413 0 24414
spec 24409 5 24415
+ 17 6
= 24417 1
subst 21980 5 4394 6799 2615
+ 17 3523
= 24420 1
spec 4313 1 4319
subst 24421 3477 21977 21987 24422
= 24417 25
refl 24404
law 24425
subst 24424 208 231 22013 24426
subst 24418 3476 21977 24423 24427
subst 24418 21977 7 21995 24428
subst 24418 7 4394 24419 24429
mp 24405 24416 24430
mp 24360 24403 24431
mp 89 2615 24432
intro 24433
gen 24434
mp 194 2615 24435
intro 24436
dne 24437
intro 24438
gen 24439
mp 197 24401 24440
intro 24441
spec 7508 1 2615
+ 298 5
= 24444 208
subst 2072 5 25 6679 3192
= 24444 1
+ 51 42
s 25
s 150
= 1 24450
= 24450 1
+ 42 51
+ 2237 51
= 24454 1
+ 1 4300
spec 3478 17 3480
+ 1 4391
+ 5 11117
= 24459 8
refl 24458
law 24461
subst 24460 4391 4300 11120 24462
= 6445 4315
spec 22 17 3495
spec 24464 51 24465
subst 24455 24458 24456 24463 24466
subst 24455 24456 24448 24457 24467
s 42
= 1 24454
+ 42 0
s 24471
+ 2237 0
s 24473
= 24474 208
add0 42
law 24476
refl 24472
law 24478
subst 24475 24471 42 24477 24479
addS 42 0
law 24481
subst 24455 24472 24469 24480 24482
refl 24453
law 24484
subst 24470 24453 24469 24483 24485
= 24450 208
refl 24449
law 24488
subst 24487 25 42 6369 24489
subst 24452 24469 24453 24486 24490
subst 24452 24453 24448 24468 24491
subst 24451 24449 24448 24492 24489
+ 14482 5
= 24494 1
+ 51 150
= 24496 231
refl 4312
law 24498
subst 24497 25 42 6369 24499
= 24253 11125
spec 4328 17 4329
spec 24501 1 24502
subst 24495 4312 24448 24500 24503
= 24444 13
refl 184
law 24506
subst 24505 183 4300 13583 24507
subst 24447 4324 24448 24504 24508
subst 24447 24448 24449 24493 24509
subst 24445 25 5 24446 24510
mp 185 24443 24511
intro 24512
mp 7510 2615 24513
intro 24514
gen 24515
mp 122 2615 24516
intro 24517
dne 24518
intro 24519
gen 24520
gen 24521
mp 191 24442 24522
intro 24523
spec 145 1 2615
+ 128 5
= 24526 18
= 6932 128
= 6576 127
imp 24528 24529
= 6588 8
= 6587 5
imp 24531 24532
all 24533
spec 40 128 2615
spec 24534 17 24535
spec 24530 5 24536
+ 6576 17
= 24538 1
+ 1 2237
+ 148 5
= 1 24541
= 24541 1
+ 2190 5
= 24544 1
+ 5 6366
spec 32 127 19815
+ 17 6576
= 24548 25
refl 4315
law 24550
subst 24549 128 6366 24237 24551
+ 17 143
= 6454 24553
spec 4441 127 4442
spec 24554 1 24555
subst 24545 4315 24546 24552 24556
subst 24545 24546 24540 24547 24557
= 24541 13
refl 174
law 24560
subst 24559 150 2237 10537 24561
subst 24543 6445 24540 24558 24562
subst 24542 174 24540 24563 24561
+ 6366 5
+ 6329 17
= 24566 1
+ 1 150
+ 5 148
= 24569 8
refl 24568
law 24571
subst 24570 150 2237 10537 24572
+ 6329 1
= 24574 6912
spec 22 127 3495
spec 24575 5 24576
subst 24567 24568 24540 24573 24577
= 24538 42
refl 24526
law 24580
subst 24579 128 6366 24237 24581
subst 24539 24565 24540 24578 24582
subst 24539 24540 174 24564 24583
subst 24539 174 18 2615 24584
mp 24527 24537 24585
mp 129 24525 24586
intro 24587
mp 147 2615 24588
intro 24589
gen 24590
mp 177 2615 24591
intro 24592
dne 24593
intro 24594
gen 24595
gen 24596
gen 24597
mp 182 24524 24598
intro 24599
+ 1238 1
= 24601 161
imp 24602 89
all 24603
imp 24604 89
+ 14336 1
= 24606 1238
imp 24607 89
all 24608
imp 24609 89
+ 1192 1835
+ 1238 24611
= 24612 161
spec 24608 24611 2615
+ 16207 64
+ 14336 24615
= 24616 1030
= 1 6600
refl 490
law 24619
subst 24618 490 142 2615 24620
subst 2967 142 490 24621 2969
* 6600 5
+ 16207 24623
+ 14336 24624
* 6600 1
= 24625 24626
= 1 6576
refl 128
law 24629
subst 24628 128 17 2615 24630
subst 2053 17 128 24631 7879
= 24625 1
+ 1192 869
+ 6897 24634
+ 64 24635
* 490 128
* 6600 6576
= 1 24638
= 24638 1
* 6336 6366
+ 17 527
* 24642 6329
= 24643 1
+ 64 1192
+ 6897 869
+ 24645 24646
+ 1448 16207
+ 909 14758
+ 24648 24649
= 24650 1
+ 1192 24646
+ 64 24652
+ 16207 24649
+ 1448 24654
= 24655 12736
+ 16207 6907
+ 909 21462
= 24657 24658
spec 22414 6897 22415
spec 24659 869 24660
refl 24653
law 24662
subst 24656 24652 24635 24661 24663
+ 24648 1
+ 1448 21462
= 24665 24666
spec 20299 1192 20300
spec 24667 24646 24668
subst 24651 24653 24636 24664 24669
* 5 6366
* 379 6366
+ 24671 24672
* 17 6329
* 527 6329
+ 24674 24675
= 24676 1
+ 24645 24672
+ 24648 24675
= 24679 24665
= 24675 1
+ 1802 1238
+ 2308 14336
= 24683 1
+ 6897 1238
+ 909 14336
= 24686 6907
spec 6942 127 6943
refl 24685
law 24689
subst 24687 1238 869 24688 24690
+ 1 14336
= 24683 24692
refl 24682
law 24694
subst 24693 1802 6897 6944 24695
subst 24684 24685 24646 24691 24696
* 527 8
+ 2308 2310
= 24698 24699
spec 10977 1 10978
spec 24700 127 24701
subst 24681 24682 24646 24697 24702
refl 24678
law 24704
subst 24680 24672 24646 24703 24705
+ 1 24675
= 24676 24707
= 24674 1
+ 59 1192
+ 69 16207
= 24711 22256
refl 24710
law 24713
subst 24712 59 64 8875 24714
spec 13284 1 13285
spec 72 127 24716
subst 24709 24710 24645 24715 24717
refl 24673
law 24719
subst 24708 24671 24645 24718 24720
subst 24677 24678 24647 24706 24721
* 24642 1
+ 70 2310
= 24723 24724
* 150 1
+ 253 59
= 24726 24727
all 24728
spec 80 5 2615
spec 24729 379 24730
spec 24725 6366 24731
subst 24644 24673 24647 24722 24732
subst 24644 24647 24636 24670 24733
* 6336 128
* 24642 6576
= 24736 24723
refl 24735
law 24738
subst 24737 128 6366 24237 24739
* 1 6576
= 24638 24741
spec 10319 5 10320
refl 24637
law 24744
subst 24742 490 6336 24743 24745
subst 24640 24735 24641 24740 24746
subst 24640 24641 24636 24734 24747
subst 24639 24637 24636 24748 24745
+ 6897 1192
+ 64 24750
+ 869 24751
+ 909 16207
+ 1448 24753
+ 14758 24754
= 24755 1
+ 869 24750
+ 64 24757
+ 14758 24753
+ 1448 24759
= 24760 12736
= 24759 1
+ 869 1192
+ 6897 24763
+ 14758 16207
+ 909 24765
= 24766 6907
+ 14758 1
+ 1 14758
= 24768 24769
spec 15 869 2615
spec 24770 1192 24771
refl 24764
law 24773
subst 24767 24763 24634 24772 24774
+ 14758 6907
+ 909 24768
= 24776 24777
+ 16155 8
+ 16155 1
+ 5 24780
= 24779 24781
all 24782
spec 34 869 2615
spec 24783 6897 24784
spec 24778 1192 24785
subst 24762 24764 24635 24775 24786
refl 24758
law 24788
subst 24761 24757 24635 24787 24789
+ 14758 12736
+ 1448 24768
= 24791 24792
spec 24783 64 24784
spec 24793 24750 24794
subst 24756 24758 24636 24790 24795
* 490 1
+ 1192 24797
+ 869 24798
+ 14758 24624
= 24800 24768
= 24624 1
+ 64 6897
+ 1192 24803
+ 1448 909
+ 16207 24805
= 24806 1
+ 1192 6897
+ 64 24808
+ 16207 909
+ 1448 24810
= 24811 12736
spec 22257 6897 22258
refl 24809
law 24814
subst 24812 24808 24750 24813 24815
+ 16207 12736
= 24817 24666
spec 22414 64 22415
spec 24818 6897 24819
subst 24807 24809 24751 24816 24820
= 24624 21462
= 24623 1
* 6336 1
* 24642 5
= 24825 1
+ 59 1802
+ 69 2308
= 24828 1
+ 64 1802
+ 1448 2308
= 24831 12736
refl 24830
law 24833
subst 24832 1802 6897 6944 24834
= 24828 10946
refl 24827
law 24837
subst 24836 59 64 8875 24838
subst 24829 24830 24803 24835 24839
spec 24725 1 24731
subst 24826 24827 24803 24840 24841
= 24623 64
refl 24797
law 24844
subst 24843 490 6336 24743 24845
subst 24823 24824 24803 24842 24846
refl 24798
law 24848
subst 24822 24797 24803 24847 24849
subst 24802 24804 24751 24821 24850
refl 24799
law 24852
subst 24801 24798 24751 24851 24853
+ 1 24624
= 24625 24855
+ 1238 24798
refl 24857
law 24858
subst 24856 1238 869 24688 24859
subst 24633 24799 24752 24854 24860
subst 24633 24752 24636 24796 24861
subst 24633 24636 24637 24749 24862
subst 24627 128 17 24632 24863
subst 24617 490 142 24622 24864
mp 24613 24614 24865
intro 24866
mp 24610 2615 24867
intro 24868
gen 24869
mp 131 2615 24870
intro 24871
dne 24872
mp 24605 2615 24873
intro 24874
gen 24875
mp 146 2615 24876
intro 24877
dne 24878
intro 24879
intro 24880
gen 24881
gen 24882
gen 24883
gen 24884
mp 173 24600 24885
intro 24886
+ 14474 1
= 24888 148
imp 24889 89
all 24890
imp 24891 89
+ 1241 1
= 24893 14474
imp 24894 89
all 24895
imp 24896 89
+ 14474 8
= 24898 148
spec 24895 8 2615
+ 1241 18
= 24901 6366
= 24901 6601
= 24901 1
+ 5 6861
+ 1 24905
+ 490 128
+ 6600 6576
= 1 24908
= 24908 1
+ 6336 6366
+ 24642 6329
= 24912 1
+ 1 6861
+ 5 24914
spec 32 6861 19815
+ 379 6366
+ 5 24917
+ 527 6329
+ 17 24919
= 24920 25
= 24919 1
+ 1 14474
+ 5 1241
= 24924 8
spec 10319 127 10320
refl 24923
law 24927
subst 24925 14474 6861 24926 24928
+ 534 8
+ 5 10447
= 24930 24931
all 24932
spec 34 379 2615
spec 24933 1 24934
spec 10212 127 24935
subst 24922 24923 24914 24929 24936
refl 24918
law 24938
subst 24921 24917 24914 24937 24939
+ 24642 1
+ 17 2938
= 24941 24942
spec 4441 379 4442
spec 24943 6366 24944
subst 24913 24918 24915 24940 24945
subst 24913 24915 24906 24916 24946
+ 6336 128
+ 24642 6576
= 24949 24941
refl 24948
law 24951
subst 24950 128 6366 24237 24952
+ 1 6576
= 24908 24954
refl 24907
law 24956
subst 24955 490 6336 24743 24957
subst 24910 24948 24911 24953 24958
subst 24910 24911 24906 24947 24959
subst 24909 24907 24906 24960 24957
+ 6861 13
+ 6871 6416
= 24963 1
+ 1 6336
+ 127 24965
+ 5 24642
+ 142 24967
= 24968 1
+ 127 6336
+ 1 24970
+ 142 24642
+ 5 24972
= 24973 8
+ 142 25
= 24975 24553
spec 19951 5 19952
spec 24976 379 24977
refl 24971
law 24979
subst 24974 24970 24905 24978 24980
spec 6913 6336 19959
subst 24969 24971 24906 24981 24982
+ 379 13
+ 127 24984
+ 527 6416
+ 142 24986
= 24987 143
= 24986 1
+ 1 490
+ 5 6600
= 24991 8
refl 24990
law 24993
subst 24992 490 6336 24743 24994
spec 10212 5 24935
subst 24989 24990 24965 24995 24996
refl 24985
law 24998
subst 24988 24984 24965 24997 24999
+ 6871 1
+ 142 2938
= 25001 25002
= 10726 19948
all 25004
spec 23 127 2615
spec 25005 379 25006
spec 25003 13 25007
subst 24964 24985 24966 25000 25008
subst 24964 24966 24906 24983 25009
+ 6861 8
+ 6871 18
= 25012 25001
refl 25011
law 25014
subst 25013 8 13 10681 25015
+ 1 18
= 24901 25017
refl 24898
law 25019
subst 25018 14474 6861 24926 25020
subst 24904 25011 24962 25016 25021
subst 24904 24962 24906 25010 25022
subst 24904 24906 24907 24961 25023
subst 24903 128 17 24632 25024
subst 24902 490 142 24622 25025
mp 24899 24900 25026
intro 25027
mp 24897 2615 25028
intro 25029
gen 25030
mp 131 2615 25031
intro 25032
dne 25033
mp 24892 2615 25034
intro 25035
gen 25036
mp 146 2615 25037
intro 25038
dne 25039
intro 25040
intro 25041
gen 25042
gen 25043
gen 25044
gen 25045
mp 160 24887 25046
intro 25047
= 6911 17
spec 7496 8 2615
+ 379 18
= 25051 1
= 25051 13
= 1 6587
subst 25054 6576 127 2615 17353
subst 4069 127 6576 25055 13138
+ 1 6329
+ 6587 5
= 1 25058
= 25058 1
+ 6466 5
= 25061 1
+ 5 6923
spec 32 142 19815
+ 17 490
= 25065 25
spec 6981 1 6982
refl 6912
law 25068
subst 25066 143 6923 25067 25069
+ 17 2933
= 6467 25071
spec 4441 142 4442
spec 25072 1 25073
subst 25062 6912 25063 25070 25074
subst 25062 25063 25057 25064 25075
= 25058 13
spec 6981 5 6982
refl 6932
law 25079
subst 25077 6576 6329 25078 25080
subst 25060 24574 25057 25076 25081
subst 25059 6932 25057 25082 25080
+ 142 13
+ 379 6416
= 25085 1
+ 5 6587
= 25087 8
refl 24954
law 25089
subst 25088 6576 6329 25078 25090
spec 10213 1 10214
spec 19950 5 25092
subst 25086 24954 25057 25091 25093
= 25051 2933
refl 6911
law 25096
subst 25095 8 13 10681 25097
subst 25052 25084 25057 25094 25098
subst 25052 25057 6932 25083 25099
subst 25053 6576 127 25056 25100
subst 25052 128 17 24632 25101
mp 25049 25050 25102
intro 25103
mp 7498 2615 25104
intro 25105
gen 25106
mp 131 2615 25107
intro 25108
dne 25109
mp 6508 2615 25110
intro 25111
gen 25112
mp 131 2615 25113
intro 25114
dne 25115
intro 25116
intro 25117
gen 25118
gen 25119
gen 25120
mp 141 25048 25121
intro 25122
spec 121 0 2615
= 4396 1
subst 25125 5 1 2615 4400
mp 15043 25124 25126
intro 25127
intro 25128
gen 25129
gen 25130
mp 126 25123 25131
intro 25132
= 3482 208
spec 115 51 2615
= 1 6
subst 25136 208 231 22013 14000
subst 22001 231 208 25137 3488
mp 25134 25135 25138
intro 25139
gen 25140
mp 118 25133 25141
intro 25142
spec 110 1 2615
mp 3 25144 7315
intro 25145
gen 25146
mp 113 25143 25147
intro 25148
= 3763 1
spec 105 0 2615
mp 25150 25151 15048
intro 25152
gen 25153
mp 108 25149 25154
intro 25155
* 1 0
= 25157 0
spec 100 0 2615
mul0 1
law 25160
mp 25158 25159 25161
intro 25162
gen 25163
mp 103 25156 25164
intro 25165
spec 95 1 2615
mp 56 25167 3512
intro 25168
gen 25169
mp 98 25166 25170
intro 25171
spec 90 51 2615
mp 53 25173 3588
intro 25174
gen 25175
mp 93 25172 25176
intro 25177
* 69 208
* 5 208
* 17 25180
= 25179 25181
imp 84 25182
all 25183
* 59 0
* 5 25157
= 25185 25186
ind 84
* 69 0
= 25189 1
= 5539 70
= 1 5535
refl 25157
law 25193
subst 25192 25157 0 25161 25194
refl 5535
law 25196
subst 25191 0 25157 25195 25197
= 1 5539
subst 25199 5535 0 5547 25197
subst 4775 5535 25186 25198 25200
mul0 59
law 25202
subst 25190 0 25186 25201 25203
mp 25187 25188 25204
* 363 6
= 25206 1
+ 82 69
* 363 5
+ 25209 363
= 25210 1
+ 83 69
+ 22655 363
= 25213 1
+ 59 5
* 17 25215
+ 69 17
* 127 25217
= 25218 253
* 17 6
= 1 25220
mulS 5 1
law 25222
refl 25180
law 25224
subst 25221 25180 25215 25223 25225
refl 25216
law 25227
subst 25219 25215 25180 25226 25228
= 1 25218
* 127 2005
+ 22655 253
= 25231 25232
spec 20364 59 20365
spec 25233 5 25234
subst 25230 25216 25212 25235 25228
subst 25214 25216 25181 25229 25236
= 25210 21793
refl 25208
law 25239
subst 25238 82 83 2615 25240
subst 25211 25212 25181 25237 25241
mulS 69 1
law 25243
subst 25207 25208 25181 25242 25244
intro 25245
gen 25246
mp 25184 25205 25247
gen 25248
gen 25249
mp 87 25178 25250
intro 25251
* 1893 5
= 25253 1
* 1 18
* 5 1893
= 25256 1
+ 1396 64
+ 1192 1448
= 25259 1
+ 70 64
+ 163 1448
= 25262 7094
spec 66 1 2615
spec 65 5 25264
refl 25261
law 25266
subst 25263 64 59 25265 25267
= 25259 12737
spec 65 17 25264
refl 25258
law 25271
subst 25269 1396 70 25270 25272
subst 25260 25261 77 25268 25273
* 5 128
+ 1192 59
= 25275 25276
spec 73 17 3601
spec 25277 5 25278
subst 25257 25258 77 25274 25279
* 1893 1
* 1 1893
= 25281 25282
spec 66 18 2615
spec 25283 1 25284
subst 25254 25255 77 25280 25285
gen 25286
gen 25287
gen 25288
mp 81 25252 25289
intro 25290
* 17 24404
* 17 208
+ 69 25293
= 25292 25294
imp 72 25295
all 25296
* 5 3763
+ 59 5535
= 25298 25299
ind 72
* 17 4394
= 25302 1
= 69 1
+ 59 0
+ 69 0
= 25306 2005
refl 25305
law 25308
subst 25307 0 5535 25200 25309
= 1 25306
add0 59
law 25312
subst 25311 25305 59 25313 25309
subst 25304 25305 25299 25310 25314
= 25302 70
refl 25298
law 25317
subst 25316 3763 1 15048 25318
subst 25303 59 25299 25315 25319
mp 25300 25301 25320
* 127 24417
= 25322 1
* 17 9
s 18
* 127 25325
= 25326 1
+ 68 17
* 127 18
+ 25329 127
= 25330 1
+ 71 17
+ 363 163
+ 25333 127
= 25334 1
+ 70 17
+ 69 25336
+ 163 127
+ 363 25338
= 25339 2026
* 127 6
= 1 25341
mulS 17 1
law 25343
refl 25293
law 25345
subst 25342 25293 25336 25344 25346
refl 25337
law 25348
subst 25340 25336 25293 25347 25349
+ 25333 1
+ 363 7094
= 25351 25352
+ 3855 1
+ 2138 8
= 25354 25355
all 25356
spec 23 69 2615
spec 25357 70 25358
spec 25353 17 25359
subst 25335 25337 25294 25350 25360
= 25330 6366
refl 25328
law 25363
subst 25362 68 71 2615 25364
subst 25331 25332 25294 25361 25365
mulS 17 8
law 25367
subst 25327 25328 25294 25366 25368
= 25322 253
addS 5 1
law 25371
refl 25292
law 25373
subst 25370 24404 9 25372 25374
subst 25323 25324 25294 25369 25375
intro 25376
gen 25377
mp 25297 25321 25378
gen 25379
gen 25380
mp 75 25291 25381
intro 25382
= 25180 23485
imp 65 25384
all 25385
= 25157 48
ind 65
= 5535 1
subst 3960 48 0 3959 3962
subst 25389 0 48 25390 25161
mp 25387 25388 25391
= 25220 1
= 25217 1
+ 64 5
* 6 17
= 1 25396
spec 62 1 2615
spec 61 5 25398
refl 23485
law 25400
subst 25397 23485 25395 25399 25401
= 25217 42
refl 25215
law 25404
subst 25403 59 64 2615 25405
subst 25394 25395 23485 25402 25406
subst 25393 25215 23485 25407 25223
intro 25408
gen 25409
mp 25386 25392 25410
gen 25411
mp 67 25383 25412
intro 25413
* 6 208
+ 25180 208
= 25415 25416
imp 61 25417
all 25418
+ 25157 0
= 23594 25420
ind 61
= 23598 1
= 1 5536
add0 25157
law 25425
refl 25420
law 25427
subst 25424 25420 25157 25426 25428
subst 4775 25157 25420 25429 25195
subst 25423 0 25420 25430 23602
mp 25421 25422 25431
* 183 6
= 25433 1
+ 7523 183
= 25435 1
+ 60 6
+ 69 5
+ 25438 183
= 25439 1
+ 60 5
s 25441
+ 25438 17
s 25443
= 25444 1
+ 25215 1
s 25446
+ 25217 5
s 25448
= 25449 1
+ 25215 208
+ 25217 6
= 25452 24406
refl 25451
law 25454
subst 25453 25215 25180 25226 25455
= 1 25452
addS 25215 1
law 25458
subst 25457 25451 25447 25459 25455
subst 25450 25451 25416 25456 25460
= 25444 208
+ 25438 1
+ 2005 5
= 25463 25464
+ 460 1
+ 2026 5
= 25466 25467
all 25468
spec 29 59 2615
spec 25469 1 25470
spec 25465 5 25471
refl 25442
law 25473
subst 25462 25441 25446 25472 25474
subst 25445 25447 25416 25461 25475
addS 60 5
law 25477
subst 25440 25442 25416 25476 25478
= 25435 13432
subst 25480 58 60 2615 23722
subst 25436 25437 25416 25479 25481
mulS 6 1
law 25483
subst 25434 23720 25416 25482 25484
intro 25485
gen 25486
mp 25419 25432 25487
gen 25488
mp 63 25414 25489
intro 25490
* 51 208
= 25492 208
imp 56 25493
all 25494
* 51 0
= 25496 0
ind 56
mul0 51
law 25499
mp 25497 25498 25500
* 51 6
= 25502 1
+ 55 51
+ 734 51
= 25505 1
+ 55 0
s 25507
+ 734 0
s 25509
= 25510 1
s 55
= 735 208
refl 25512
law 25514
subst 25513 55 1 2615 25515
= 25510 208
add0 55
law 25518
refl 25508
law 25520
subst 25517 25507 55 25519 25521
subst 25511 25512 208 25516 25522
addS 55 0
law 25524
subst 25506 25508 208 25523 25525
mulS 51 1
law 25527
subst 25503 25504 208 25526 25528
intro 25529
gen 25530
mp 25495 25501 25531
mp 57 25491 25532
intro 25533
= 3582 1
+ 25157 1
+ 5535 5
= 25537 1
= 25537 13
refl 25536
law 25540
subst 25539 25157 0 25161 25541
subst 25538 2 1 7315 25542
mulS 1 0
law 25544
subst 25535 25536 1 25543 25545
gen 25546
mp 54 25534 25547
intro 25548
* 0 208
= 25550 0
imp 49 25551
all 25552
* 0 0
= 25554 0
ind 49
mul0 0
law 25557
mp 25555 25556 25558
* 0 6
= 25560 1
+ 48 0
+ 2263 0
= 25563 1
add0 48
law 25565
subst 25564 48 0 2615 25566
mulS 0 1
law 25568
subst 25561 25562 0 25567 25569
intro 25570
gen 25571
mp 25553 25559 25572
mp 50 25549 25573
intro 25574
= 128 25
imp 25576 5575
= 143 8
imp 25578 5641
all 25579
spec 40 17 2615
spec 25580 5 25581
spec 25577 1 25582
= 2237 1
spec 14 5 3487
subst 25584 13 8 25585 2615
subst 6686 42 8 25586 6369
mp 36 25583 25587
intro 25588
gen 25589
gen 25590
gen 25591
mp 47 25575 25592
intro 25593
+ 17 208
= 25595 24404
imp 25596 37
imp 38 25597
all 25598
= 4394 3763
imp 25600 119
ind 38
subst 25125 3763 1 15048 2615
subst 1747 4394 1 25603 6799
intro 25604
mp 25601 25602 25605
= 24449 9
inj 25 8
law 25608
+ 127 6
= 25610 1
subst 25611 24404 9 25372 2615
= 1 25610
addS 17 1
law 25614
refl 25595
law 25616
subst 25613 25595 24449 25615 25617
subst 24452 25595 9 25612 25618
mp 25607 25609 25619
mp 36 2615 25620
intro 25621
intro 25622
gen 25623
mp 25599 25606 25624
gen 25625
gen 25626
mp 41 25594 25627
intro 25628
+ 127 18
= 25630 1
+ 1893 5
= 25632 1
+ 6416 1
= 2227 20218
spec 4441 17 4442
spec 25635 1 25636
= 25632 13
refl 19
law 25639
subst 25638 18 6416 6426 25640
subst 25633 25634 31 25637 25641
= 1 25632
+ 1893 1
= 25644 20217
spec 6934 5 6935
spec 25645 1 25646
subst 25643 19 20 25647 25640
subst 25631 19 31 25642 25648
gen 25649
gen 25650
gen 25651
mp 35 25629 25652
intro 25653
+ 17 13
+ 150 17
= 1 25656
spec 6934 1 6935
spec 4440 5 25658
refl 26
law 25660
subst 25657 26 25655 25659 25661
= 25630 128
refl 20
law 25664
subst 25663 8 13 10681 25665
subst 25631 25655 26 25662 25666
subst 25633 20 26 25667 25647
gen 25668
gen 25669
gen 25670
mp 30 25654 25671
intro 25672
+ 18 208
+ 17 24404
= 25674 25675
imp 21 25676
all 25677
+ 8 0
+ 5 3763
= 25679 25680
ind 21
+ 18 0
= 25683 1
= 18 25
= 1 4394
refl 3763
law 25687
subst 25686 3763 1 15048 25688
subst 25685 1 3763 25689 6801
add0 8
law 25691
subst 25684 8 25680 25690 25692
mp 25681 25682 25693
+ 1893 6
= 25695 1
s 19
s 25632
= 25698 1
s 20
s 25630
= 25701 1
+ 17 9
+ 127 25325
= 25704 128
= 1 24417
subst 25706 24404 9 25372 24426
refl 25703
law 25708
subst 25705 9 24404 25707 25709
= 1 25704
addS 17 8
law 25712
subst 25711 25703 25700 25713 25709
subst 25702 25703 25675 25710 25714
= 25698 208
refl 25697
law 25717
subst 25716 19 20 2615 25718
subst 25699 25700 25675 25715 25719
addS 18 1
law 25721
subst 25696 25697 25675 25720 25722
intro 25723
gen 25724
mp 25678 25694 25725
gen 25726
gen 25727
mp 24 25673 25728
intro 25729
= 24404 21972
imp 14 25731
all 25732
= 3763 2
ind 14
= 1 10716
refl 2
law 25737
subst 25736 2 1 7315 25738
subst 15043 1 2 25739 15048
mp 25734 25735 25740
= 25325 1
s 13
= 1 21975
spec 11 1 2615
spec 10 5 25745
subst 25744 21972 25743 25746 22015
= 25325 208
refl 9
law 25749
subst 25748 8 13 2615 25750
subst 25742 25743 21972 25747 25751
subst 24418 9 21972 25752 25372
intro 25753
gen 25754
mp 25733 25741 25755
gen 25756
mp 16 25730 25757
intro 25758
+ 6 208
s 24404
= 25760 25761
imp 10 25762
all 25763
+ 208 0
= 25765 22002
ind 10
+ 6 0
= 25768 1
subst 13612 1 3763 25689 14000
add0 208
law 25771
subst 25769 208 22002 25770 25772
mp 25766 25767 25773
+ 183 6
= 25775 1
s 7
s 21978
= 25778 1
s 9
s 25325
= 25781 208
refl 25780
law 25783
subst 25782 9 24404 25707 25784
= 25778 208
refl 25777
law 25787
subst 25786 7 9 2615 25788
subst 25779 25780 25761 25785 25789
addS 6 1
law 25791
subst 25776 25777 25761 25790 25792
intro 25793
gen 25794
mp 25764 25774 25795
gen 25796
mp 12 25759 25797
intro 25798
+ 0 208
= 25800 208
imp 3 25801
all 25802
= 5542 0
ind 3
mp 25804 25805 5544
+ 0 6
= 25807 1
s 2
s 10716
= 25810 208
refl 25809
law 25812
subst 25811 2 1 2615 25813
addS 0 1
law 25815
subst 25808 25809 208 25814 25816
intro 25817
gen 25818
mp 25803 25806 25819
mp 4 25799 25820"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n8) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n7 = (Nat.succ n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ (n7 * n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n7 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (Nat.succ n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = (n1 + (Nat.succ (Nat.succ 0))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * (Nat.succ (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n9) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * (Nat.succ (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n9) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n8 = (Nat.succ n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n8 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (Nat.succ n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((((∀ n4 : Nat, (((n2 + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n3 = 0)) → False)) → False) → (n1 = n3)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 = n1) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (Nat.succ n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (Nat.succ n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * (Nat.succ (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n8) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n11) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * (Nat.succ (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n11) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n11) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n10 = (Nat.succ n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n10 * n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n10 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * (Nat.succ (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n8) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n11) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * (Nat.succ (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n11) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n11) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n10 = (Nat.succ n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n10 * n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n10 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n2) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n3) → False)) → False) → (n6 = (Nat.succ 0)))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n8) * n11))) + n9)))))))) ∧ (n7 = (Nat.succ n9)))))) ∧ ((∃ n8 : Nat, (((Nat.succ (n7 * n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n7 * n6))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n3)))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ (n2 = (Nat.succ n4)))))) → (n2 = (n1 + (Nat.succ (Nat.succ 0))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * (Nat.succ (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n9)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * (Nat.succ (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n9) * n12))) + n10)))))))) ∧ (n8 = (Nat.succ n10)))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n8 * n7))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n1)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (n2 = (Nat.succ n5)))))) → ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) → (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ ((∃ n4 : Nat, ((n2 + n4) = (Nat.succ (Nat.succ 0)))) → (n3 = 0))) → (n1 = n3)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 = n1) → False) → ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ (n2 = (Nat.succ n7)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ (n3 = (Nat.succ n7)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * (Nat.succ (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n8) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n11)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * (Nat.succ (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n11) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n11) * n14))) + n12)))))))) ∧ (n10 = (Nat.succ n12)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n10 * n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n10 * n9))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * (Nat.succ (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n8) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n11)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * (Nat.succ (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n11) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n11) * n14))) + n12)))))))) ∧ (n10 = (Nat.succ n12)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n10 * n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n10 * n9))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)))))))) → (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n2)) → ((∃ n7 : Nat, ((n6 * n7) = n3)) → (n6 = (Nat.succ 0)))))))))))))))))))) :=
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
