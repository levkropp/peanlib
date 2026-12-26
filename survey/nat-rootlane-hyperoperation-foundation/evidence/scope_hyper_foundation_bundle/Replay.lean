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
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
s 10
+ 11 2
v n11
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n12
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n2
s 30
+ 31 2
v n9
* 1 33
s 34
= 32 35
imp 36 6
all 37
imp 38 6
v n10
* 2 35
+ 41 30
= 40 42
imp 43 6
all 44
imp 45 6
imp 46 6
imp 39 47
imp 48 6
v n1
s 50
+ 51 2
v n7
* 1 53
s 54
= 52 55
imp 56 6
all 57
imp 58 6
v n8
* 2 55
+ 61 50
= 60 62
imp 63 6
all 64
imp 65 6
imp 66 6
imp 59 67
imp 68 6
z
= 30 70
= 2 51
imp 71 72
s 70
= 30 74
= 50 70
v n15
= 2 77
imp 76 78
imp 75 79
s 74
= 30 81
= 2 70
imp 76 83
imp 82 84
s 81
+ 86 2
= 87 10
imp 88 6
all 89
imp 90 6
= 2 74
imp 76 92
imp 91 93
= 0 51
s 2
= 10 96
= 32 33
imp 98 6
all 99
imp 100 6
= 52 33
imp 102 6
all 103
imp 104 6
s 60
+ 106 2
v n16
* 31 108
s 109
= 107 110
imp 111 6
all 112
imp 113 6
v n17
* 2 110
+ 116 60
= 115 117
imp 118 6
all 119
imp 120 6
imp 121 6
imp 114 122
imp 123 6
v n14
* 31 125
s 126
= 3 127
imp 128 6
all 129
imp 130 6
* 2 127
+ 132 0
= 77 133
imp 134 6
all 135
imp 136 6
imp 137 6
imp 131 138
imp 139 6
* 31 20
s 141
= 12 142
imp 143 6
all 144
imp 145 6
v n13
* 2 142
+ 148 10
= 147 149
imp 150 6
all 151
imp 152 6
imp 153 6
imp 146 154
imp 155 6
v n5
s 157
+ 158 2
* 51 108
s 160
= 159 161
imp 162 6
all 163
imp 164 6
* 2 161
+ 166 157
= 115 167
imp 168 6
all 169
imp 170 6
imp 171 6
imp 165 172
imp 173 6
* 51 125
s 175
= 12 176
imp 177 6
all 178
imp 179 6
* 2 176
+ 181 10
= 77 182
imp 183 6
all 184
imp 185 6
imp 186 6
imp 180 187
imp 188 6
s 4
+ 190 2
* 51 20
s 192
= 191 193
imp 194 6
all 195
imp 196 6
* 2 193
+ 198 4
= 147 199
imp 200 6
all 201
imp 202 6
imp 203 6
imp 197 204
imp 205 6
imp 206 6
imp 189 207
imp 208 6
imp 209 6
imp 174 210
imp 211 6
imp 212 6
imp 156 213
imp 214 6
imp 215 6
imp 140 216
imp 217 6
imp 218 6
imp 124 219
imp 220 6
imp 221 6
imp 105 222
imp 223 6
imp 224 6
imp 101 225
imp 226 6
imp 227 6
all 228
imp 229 6
imp 230 6
all 231
imp 232 6
imp 233 6
all 234
imp 235 6
imp 97 236
imp 95 237
all 238
all 239
imp 240 6
imp 94 241
imp 242 6
imp 243 6
imp 85 244
imp 245 6
imp 246 6
imp 80 247
imp 248 6
imp 249 6
imp 73 250
imp 251 6
imp 69 252
imp 49 253
imp 29 254
imp 9 255
all 256
all 257
all 258
all 259
= 52 30
imp 261 6
all 262
imp 263 6
s 13
+ 265 2
* 51 53
s 267
= 266 268
imp 269 6
all 270
imp 271 6
* 2 268
+ 273 13
= 60 274
imp 275 6
all 276
imp 277 6
imp 278 6
imp 272 279
imp 280 6
s 40
+ 282 2
* 51 157
s 284
= 283 285
imp 286 6
all 287
imp 288 6
* 2 285
+ 290 40
= 4 291
imp 292 6
all 293
imp 294 6
imp 295 6
imp 289 296
imp 297 6
s 33
+ 299 2
* 51 10
s 301
= 300 302
imp 303 6
all 304
imp 305 6
* 2 302
+ 307 33
= 0 308
imp 309 6
all 310
imp 311 6
imp 312 6
imp 306 313
imp 314 6
imp 315 6
imp 298 316
imp 317 6
imp 318 6
imp 281 319
imp 320 6
imp 321 6
imp 264 322
imp 323 6
imp 324 6
imp 260 325
imp 326 6
imp 327 6
all 328
imp 329 6
imp 330 6
all 331
imp 332 6
imp 333 6
all 334
imp 335 6
imp 336 6
all 337
imp 338 6
imp 339 6
all 340
imp 341 6
imp 342 6
all 343
imp 344 6
imp 345 6
all 346
imp 347 6
imp 348 6
all 349
imp 350 6
imp 351 6
all 352
imp 353 6
all 354
all 355
all 356
= 2 108
imp 76 358
imp 75 359
imp 360 247
imp 361 6
imp 362 6
imp 73 363
imp 364 6
imp 69 365
imp 49 366
imp 29 367
imp 9 368
all 369
all 370
all 371
all 372
s 20
+ 374 2
= 375 268
imp 376 6
all 377
imp 378 6
+ 273 20
= 60 380
imp 381 6
all 382
imp 383 6
imp 384 6
imp 379 385
imp 386 6
= 266 285
imp 388 6
all 389
imp 390 6
+ 290 13
= 4 392
imp 393 6
all 394
imp 395 6
imp 396 6
imp 391 397
imp 398 6
= 283 302
imp 400 6
all 401
imp 402 6
+ 307 40
= 0 404
imp 405 6
all 406
imp 407 6
imp 408 6
imp 403 409
imp 410 6
imp 411 6
imp 399 412
imp 413 6
imp 414 6
imp 387 415
imp 416 6
imp 417 6
imp 264 418
imp 419 6
imp 420 6
imp 373 421
imp 422 6
imp 423 6
all 424
imp 425 6
imp 426 6
all 427
imp 428 6
imp 429 6
all 430
imp 431 6
imp 432 6
all 433
imp 434 6
imp 435 6
all 436
imp 437 6
imp 438 6
all 439
imp 440 6
imp 441 6
all 442
imp 443 6
imp 444 6
all 445
imp 446 6
imp 399 316
imp 448 6
imp 449 6
imp 387 450
imp 451 6
imp 452 6
imp 264 453
imp 454 6
imp 455 6
imp 373 456
imp 457 6
imp 458 6
all 459
imp 460 6
imp 461 6
all 462
imp 463 6
imp 464 6
all 465
imp 466 6
imp 467 6
all 468
imp 469 6
imp 470 6
all 471
imp 472 6
imp 473 6
all 474
imp 475 6
imp 476 6
all 477
imp 478 6
imp 479 6
all 480
imp 481 6
= 50 2
imp 482 483
imp 447 484
all 485
all 486
all 487
all 488
all 489
= 2 147
imp 76 491
imp 75 492
imp 493 247
imp 494 6
imp 495 6
imp 73 496
imp 497 6
imp 69 498
imp 49 499
imp 29 500
imp 9 501
all 502
all 503
all 504
all 505
+ 74 2
= 507 268
imp 508 6
all 509
imp 510 6
+ 273 70
= 60 512
imp 513 6
all 514
imp 515 6
imp 516 6
imp 511 517
imp 518 6
= 300 285
imp 520 6
all 521
imp 522 6
+ 290 33
= 4 524
imp 525 6
all 526
imp 527 6
imp 528 6
imp 523 529
imp 530 6
s 299
+ 532 2
= 533 302
imp 534 6
all 535
imp 536 6
+ 307 299
= 0 538
imp 539 6
all 540
imp 541 6
imp 542 6
imp 537 543
imp 544 6
imp 545 6
imp 531 546
imp 547 6
imp 548 6
imp 519 549
imp 550 6
imp 551 6
imp 264 552
imp 553 6
imp 554 6
imp 506 555
imp 556 6
imp 557 6
all 558
imp 559 6
imp 560 6
all 561
imp 562 6
imp 563 6
all 564
imp 565 6
imp 566 6
all 567
imp 568 6
imp 569 6
all 570
imp 571 6
imp 572 6
all 573
imp 574 6
imp 575 6
all 576
imp 577 6
imp 578 6
all 579
imp 580 6
all 581
all 582
= 2 20
imp 76 584
imp 75 585
imp 586 247
imp 587 6
imp 588 6
imp 73 589
imp 590 6
imp 69 591
imp 49 592
imp 29 593
imp 9 594
all 595
all 596
all 597
all 598
+ 81 2
= 600 268
imp 601 6
all 602
imp 603 6
+ 273 74
= 60 605
imp 606 6
all 607
imp 608 6
imp 609 6
imp 604 610
imp 611 6
= 507 285
imp 613 6
all 614
imp 615 6
+ 290 70
= 4 617
imp 618 6
all 619
imp 620 6
imp 621 6
imp 616 622
imp 623 6
imp 624 316
imp 625 6
imp 626 6
imp 612 627
imp 628 6
imp 629 6
imp 264 630
imp 631 6
imp 632 6
imp 599 633
imp 634 6
imp 635 6
all 636
imp 637 6
imp 638 6
all 639
imp 640 6
imp 641 6
all 642
imp 643 6
imp 644 6
all 645
imp 646 6
imp 647 6
all 648
imp 649 6
imp 650 6
all 651
imp 652 6
imp 653 6
all 654
imp 655 6
imp 656 6
all 657
imp 658 6
all 659
= 87 268
imp 661 6
all 662
imp 663 6
+ 273 81
= 60 665
imp 666 6
all 667
imp 668 6
imp 669 6
imp 664 670
imp 671 6
= 507 302
imp 673 6
all 674
imp 675 6
+ 307 70
= 0 677
imp 678 6
all 679
imp 680 6
imp 681 6
imp 676 682
imp 683 6
imp 684 6
imp 624 685
imp 686 6
imp 687 6
imp 672 688
imp 689 6
imp 690 6
imp 264 691
imp 692 6
imp 693 6
imp 599 694
imp 695 6
imp 696 6
all 697
imp 698 6
imp 699 6
all 700
imp 701 6
imp 702 6
all 703
imp 704 6
imp 705 6
all 706
imp 707 6
imp 708 6
all 709
imp 710 6
imp 711 6
all 712
imp 713 6
imp 714 6
all 715
imp 716 6
imp 717 6
all 718
imp 719 6
all 720
s 532
s 722
+ 723 2
= 724 268
imp 725 6
all 726
imp 727 6
+ 273 722
= 60 729
imp 730 6
all 731
imp 732 6
imp 733 6
imp 728 734
imp 735 6
= 600 302
imp 737 6
all 738
imp 739 6
+ 307 74
= 0 741
imp 742 6
all 743
imp 744 6
imp 745 6
imp 740 746
imp 747 6
imp 748 6
imp 624 749
imp 750 6
imp 751 6
imp 736 752
imp 753 6
imp 754 6
imp 264 755
imp 756 6
imp 757 6
imp 506 758
imp 759 6
imp 760 6
all 761
imp 762 6
imp 763 6
all 764
imp 765 6
imp 766 6
all 767
imp 768 6
imp 769 6
all 770
imp 771 6
imp 772 6
all 773
imp 774 6
imp 775 6
all 776
imp 777 6
imp 778 6
all 779
imp 780 6
imp 781 6
all 782
imp 783 6
all 784
all 785
s 374
+ 787 2
= 788 268
imp 789 6
all 790
imp 791 6
+ 273 374
= 60 793
imp 794 6
all 795
imp 796 6
imp 797 6
imp 792 798
imp 799 6
imp 800 415
imp 801 6
imp 802 6
imp 264 803
imp 804 6
imp 805 6
imp 373 806
imp 807 6
imp 808 6
all 809
imp 810 6
imp 811 6
all 812
imp 813 6
imp 814 6
all 815
imp 816 6
imp 817 6
all 818
imp 819 6
imp 820 6
all 821
imp 822 6
imp 823 6
all 824
imp 825 6
imp 826 6
all 827
imp 828 6
imp 829 6
all 830
imp 831 6
imp 387 319
imp 833 6
imp 834 6
imp 264 835
imp 836 6
imp 837 6
imp 373 838
imp 839 6
imp 840 6
all 841
imp 842 6
imp 843 6
all 844
imp 845 6
imp 846 6
all 847
imp 848 6
imp 849 6
all 850
imp 851 6
imp 852 6
all 853
imp 854 6
imp 855 6
all 856
imp 857 6
imp 858 6
all 859
imp 860 6
imp 861 6
all 862
imp 863 6
s 265
+ 865 2
= 866 285
imp 867 6
all 868
imp 869 6
+ 290 265
= 4 871
imp 872 6
all 873
imp 874 6
imp 875 6
imp 870 876
imp 877 6
imp 878 316
imp 879 6
imp 880 6
imp 800 881
imp 882 6
imp 883 6
imp 264 884
imp 885 6
imp 886 6
imp 373 887
imp 888 6
imp 889 6
all 890
imp 891 6
imp 892 6
all 893
imp 894 6
imp 895 6
all 896
imp 897 6
imp 898 6
all 899
imp 900 6
imp 901 6
all 902
imp 903 6
imp 904 6
all 905
imp 906 6
imp 907 6
all 908
imp 909 6
imp 910 6
all 911
imp 912 6
imp 864 913
imp 832 914
all 915
all 916
all 917
all 918
all 919
= 866 268
imp 921 6
all 922
imp 923 6
+ 273 265
= 60 925
imp 926 6
all 927
imp 928 6
imp 929 6
imp 924 930
imp 931 6
s 282
+ 933 2
= 934 285
imp 935 6
all 936
imp 937 6
+ 290 282
= 4 939
imp 940 6
all 941
imp 942 6
imp 943 6
imp 938 944
imp 945 6
imp 946 316
imp 947 6
imp 948 6
imp 932 949
imp 950 6
imp 951 6
imp 264 952
imp 953 6
imp 954 6
imp 260 955
imp 956 6
imp 957 6
all 958
imp 959 6
imp 960 6
all 961
imp 962 6
imp 963 6
all 964
imp 965 6
imp 966 6
all 967
imp 968 6
imp 969 6
all 970
imp 971 6
imp 972 6
all 973
imp 974 6
imp 975 6
all 976
imp 977 6
imp 978 6
all 979
imp 980 6
imp 800 450
imp 982 6
imp 983 6
imp 264 984
imp 985 6
imp 986 6
imp 373 987
imp 988 6
imp 989 6
all 990
imp 991 6
imp 992 6
all 993
imp 994 6
imp 995 6
all 996
imp 997 6
imp 998 6
all 999
imp 1000 6
imp 1001 6
all 1002
imp 1003 6
imp 1004 6
all 1005
imp 1006 6
imp 1007 6
all 1008
imp 1009 6
imp 1010 6
all 1011
imp 1012 6
imp 531 412
imp 1014 6
imp 1015 6
imp 387 1016
imp 1017 6
imp 1018 6
imp 264 1019
imp 1020 6
imp 1021 6
imp 373 1022
imp 1023 6
imp 1024 6
all 1025
imp 1026 6
imp 1027 6
all 1028
imp 1029 6
imp 1030 6
all 1031
imp 1032 6
imp 1033 6
all 1034
imp 1035 6
imp 1036 6
all 1037
imp 1038 6
imp 1039 6
all 1040
imp 1041 6
imp 1042 6
all 1043
imp 1044 6
imp 1045 6
all 1046
imp 1047 6
imp 1048 6
imp 1013 1049
imp 1050 6
imp 1051 6
all 1052
imp 1053 6
imp 981 1054
all 1055
all 1056
all 1057
all 1058
= 2 125
imp 76 1060
imp 75 1061
imp 1062 247
imp 1063 6
imp 1064 6
imp 73 1065
imp 1066 6
imp 69 1067
imp 49 1068
imp 29 1069
imp 9 1070
all 1071
all 1072
all 1073
all 1074
imp 519 319
imp 1076 6
imp 1077 6
imp 264 1078
imp 1079 6
imp 1080 6
imp 1075 1081
imp 1082 6
imp 1083 6
all 1084
imp 1085 6
imp 1086 6
all 1087
imp 1088 6
imp 1089 6
all 1090
imp 1091 6
imp 1092 6
all 1093
imp 1094 6
imp 1095 6
all 1096
imp 1097 6
imp 1098 6
all 1099
imp 1100 6
imp 1101 6
all 1102
imp 1103 6
imp 1104 6
all 1105
imp 1106 6
imp 1107 72
all 1108
all 1109
all 1110
imp 506 633
imp 1112 6
imp 1113 6
all 1114
imp 1115 6
imp 1116 6
all 1117
imp 1118 6
imp 1119 6
all 1120
imp 1121 6
imp 1122 6
all 1123
imp 1124 6
imp 1125 6
all 1126
imp 1127 6
imp 1128 6
all 1129
imp 1130 6
imp 1131 6
all 1132
imp 1133 6
imp 1134 6
all 1135
imp 1136 6
= 2 50
imp 1137 1138
all 1139
all 1140
imp 672 627
imp 1142 6
imp 1143 6
imp 264 1144
imp 1145 6
imp 1146 6
imp 506 1147
imp 1148 6
imp 1149 6
all 1150
imp 1151 6
imp 1152 6
all 1153
imp 1154 6
imp 1155 6
all 1156
imp 1157 6
imp 1158 6
all 1159
imp 1160 6
imp 1161 6
all 1162
imp 1163 6
imp 1164 6
all 1165
imp 1166 6
imp 1167 6
all 1168
imp 1169 6
imp 1170 6
all 1171
imp 1172 6
imp 1173 83
all 1174
all 1175
s 933
s 1177
+ 1178 2
= 1179 268
imp 1180 6
all 1181
imp 1182 6
+ 273 1177
= 60 1184
imp 1185 6
all 1186
imp 1187 6
imp 1188 6
imp 1183 1189
imp 1190 6
imp 1191 627
imp 1192 6
imp 1193 6
imp 264 1194
imp 1195 6
imp 1196 6
imp 1075 1197
imp 1198 6
imp 1199 6
all 1200
imp 1201 6
imp 1202 6
all 1203
imp 1204 6
imp 1205 6
all 1206
imp 1207 6
imp 1208 6
all 1209
imp 1210 6
imp 1211 6
all 1212
imp 1213 6
imp 1214 6
all 1215
imp 1216 6
imp 1217 6
all 1218
imp 1219 6
imp 1220 6
all 1221
imp 1222 6
imp 1223 92
all 1224
all 1225
all 1226
imp 1227 6
imp 1176 1228
imp 1229 6
imp 1230 6
imp 1141 1231
imp 1232 6
imp 1233 6
imp 1111 1234
imp 1235 6
imp 1236 6
imp 1059 1237
imp 1238 6
imp 1239 6
imp 920 1240
imp 1241 6
imp 1242 6
imp 786 1243
imp 1244 6
imp 1245 6
imp 721 1246
imp 1247 6
imp 1248 6
imp 660 1249
imp 1250 6
imp 1251 6
imp 583 1252
imp 1253 6
imp 1254 6
imp 490 1255
imp 1256 6
imp 1257 6
imp 357 1258
imp 1259 6"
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
= 562 112
imp 717 89
all 718
imp 719 89
s 133
+ 721 1
= 722 135
imp 723 89
all 724
imp 725 89
imp 108 726
imp 720 727
all 728
all 729
all 730
all 731
= 17 0
= 1 6
imp 733 734
= 17 51
= 5 0
v n18
= 1 738
imp 737 739
imp 736 740
s 51
= 17 742
imp 737 191
imp 743 744
s 742
+ 746 1
= 747 112
imp 748 89
all 749
imp 750 89
= 1 51
imp 737 752
imp 751 753
= 127 6
= 112 193
v n9
= 169 757
imp 758 89
all 759
imp 760 89
= 7 757
imp 762 89
all 763
imp 764 89
s 690
+ 766 1
v n22
* 168 768
s 769
= 767 770
imp 771 89
all 772
imp 773 89
v n23
* 1 770
+ 776 690
= 775 777
imp 778 89
all 779
imp 780 89
imp 781 89
imp 774 782
imp 783 89
v n20
* 168 785
s 786
= 562 787
imp 788 89
all 789
imp 790 89
v n21
* 1 787
+ 793 127
= 792 794
imp 795 89
all 796
imp 797 89
imp 798 89
imp 791 799
imp 800 89
* 168 738
s 802
= 665 803
imp 804 89
all 805
imp 806 89
v n19
* 1 803
+ 809 112
= 808 810
imp 811 89
all 812
imp 813 89
imp 814 89
imp 807 815
imp 816 89
+ 563 1
* 6 768
s 819
= 818 820
imp 821 89
all 822
imp 823 89
* 1 820
+ 825 364
= 775 826
imp 827 89
all 828
imp 829 89
imp 830 89
imp 824 831
imp 832 89
* 6 785
s 834
= 665 835
imp 836 89
all 837
imp 838 89
* 1 835
+ 840 112
= 792 841
imp 842 89
all 843
imp 844 89
imp 845 89
imp 839 846
imp 847 89
s 512
+ 849 1
* 6 738
s 851
= 850 852
imp 853 89
all 854
imp 855 89
* 1 852
+ 857 512
= 808 858
imp 859 89
all 860
imp 861 89
imp 862 89
imp 856 863
imp 864 89
imp 865 89
imp 848 866
imp 867 89
imp 868 89
imp 833 869
imp 870 89
imp 871 89
imp 817 872
imp 873 89
imp 874 89
imp 801 875
imp 876 89
imp 877 89
imp 784 878
imp 879 89
imp 880 89
imp 765 881
imp 882 89
imp 883 89
imp 761 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 889 89
all 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 756 895
imp 755 896
all 897
all 898
imp 899 89
imp 754 900
imp 901 89
imp 902 89
imp 745 903
imp 904 89
imp 905 89
imp 741 906
imp 907 89
imp 908 89
imp 735 909
imp 910 89
= 128 364
imp 912 89
all 913
imp 914 89
= 169 519
imp 916 89
all 917
imp 918 89
* 168 808
s 920
= 7 921
imp 922 89
all 923
imp 924 89
* 1 921
+ 926 5
= 785 927
imp 928 89
all 929
imp 930 89
imp 931 89
imp 925 932
imp 933 89
+ 690 17
s 935
v n13
* 936 937
s 938
= 7 939
imp 940 89
all 941
imp 942 89
v n14
* 1 939
+ 945 5
= 944 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 943 951
imp 952 89
imp 934 953
imp 919 954
all 955
all 956
v n17
* 168 958
s 959
= 7 960
imp 961 89
all 962
imp 963 89
* 1 960
+ 965 5
= 738 966
imp 967 89
all 968
imp 969 89
imp 970 89
imp 964 971
imp 972 89
v n11
* 936 974
s 975
= 7 976
imp 977 89
all 978
imp 979 89
v n12
* 1 976
+ 982 5
= 981 983
imp 984 89
all 985
imp 986 89
imp 987 89
imp 980 988
imp 989 89
imp 973 990
imp 919 991
all 992
all 993
v n15
* 168 995
s 996
= 7 997
imp 998 89
all 999
imp 1000 89
v n16
* 1 997
+ 1003 5
= 1002 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1001 1009
imp 1010 89
* 936 757
s 1012
= 7 1013
imp 1014 89
all 1015
imp 1016 89
v n10
* 1 1013
+ 1019 5
= 1018 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1017 1025
imp 1026 89
imp 1011 1027
imp 919 1028
all 1029
all 1030
+ 974 757
= 169 1032
imp 1033 89
all 1034
imp 1035 89
= 7 1032
imp 1037 89
all 1038
imp 1039 89
* 168 1002
s 1041
= 767 1042
imp 1043 89
all 1044
imp 1045 89
* 1 1042
+ 1047 690
= 958 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
imp 1046 1053
imp 1054 89
* 168 944
s 1056
= 562 1057
imp 1058 89
all 1059
imp 1060 89
* 1 1057
+ 1062 127
= 995 1063
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
imp 1061 1068
imp 1069 89
* 168 981
s 1071
= 665 1072
imp 1073 89
all 1074
imp 1075 89
* 1 1072
+ 1077 112
= 937 1078
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
imp 1076 1083
imp 1084 89
* 6 1002
s 1086
= 818 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 364
= 958 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
* 6 944
s 1101
= 665 1102
imp 1103 89
all 1104
imp 1105 89
* 1 1102
+ 1107 112
= 995 1108
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
imp 1106 1113
imp 1114 89
* 6 981
s 1116
= 850 1117
imp 1118 89
all 1119
imp 1120 89
* 1 1117
+ 1122 512
= 937 1123
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
imp 1121 1128
imp 1129 89
imp 1130 89
imp 1115 1131
imp 1132 89
imp 1133 89
imp 1100 1134
imp 1135 89
imp 1136 89
imp 1085 1137
imp 1138 89
imp 1139 89
imp 1070 1140
imp 1141 89
imp 1142 89
imp 1055 1143
imp 1144 89
imp 1145 89
imp 1040 1146
imp 1147 89
imp 1148 89
imp 1036 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
imp 756 1160
imp 755 1161
all 1162
all 1163
imp 1164 89
imp 754 1165
imp 1166 89
imp 1167 89
imp 745 1168
imp 1169 89
imp 1170 89
imp 741 1171
imp 1172 89
imp 1173 89
imp 735 1174
imp 1175 89
imp 1031 1176
imp 994 1177
imp 957 1178
imp 915 1179
imp 911 1180
all 1181
all 1182
all 1183
all 1184
all 1185
all 1186
all 1187
all 1188
all 1189
all 1190
all 1191
all 1192
all 1193
all 1194
all 1195
all 1196
all 1197
all 1198
all 1199
= 562 690
imp 1201 89
all 1202
imp 1203 89
* 561 808
s 1205
= 665 1206
imp 1207 89
all 1208
imp 1209 89
* 1 1206
+ 1211 112
= 785 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1210 1217
imp 1218 89
* 561 958
s 1220
= 169 1221
imp 1222 89
all 1223
imp 1224 89
* 1 1221
+ 1226 17
= 738 1227
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
imp 1225 1232
imp 1233 89
* 561 995
s 1235
= 7 1236
imp 1237 89
all 1238
imp 1239 89
* 1 1236
+ 1241 5
= 1002 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1240 1247
imp 1248 89
= 1 785
imp 737 1250
imp 736 1251
v n24
* 168 1253
s 1254
= 767 1255
imp 1256 89
all 1257
imp 1258 89
v n25
* 1 1255
+ 1261 690
= 1260 1262
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
imp 1259 1267
imp 1268 89
= 562 770
imp 1270 89
all 1271
imp 1272 89
+ 776 127
= 775 1274
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
imp 1273 1279
imp 1280 89
= 665 787
imp 1282 89
all 1283
imp 1284 89
+ 793 112
= 792 1286
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
imp 1285 1291
imp 1292 89
* 6 1253
s 1294
= 818 1295
imp 1296 89
all 1297
imp 1298 89
* 1 1295
+ 1300 364
= 1260 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1299 1306
imp 1307 89
= 665 820
imp 1309 89
all 1310
imp 1311 89
+ 825 112
= 775 1313
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
imp 1312 1318
imp 1319 89
= 850 835
imp 1321 89
all 1322
imp 1323 89
+ 840 512
= 792 1325
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
imp 1324 1330
imp 1331 89
imp 1332 89
imp 1320 1333
imp 1334 89
imp 1335 89
imp 1308 1336
imp 1337 89
imp 1338 89
imp 1293 1339
imp 1340 89
imp 1341 89
imp 1281 1342
imp 1343 89
imp 1344 89
imp 1269 1345
imp 1346 89
imp 1347 89
imp 765 1348
imp 1349 89
imp 1350 89
imp 761 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
imp 756 1362
imp 755 1363
all 1364
all 1365
imp 1366 89
imp 754 1367
imp 1368 89
imp 1369 89
imp 745 1370
imp 1371 89
imp 1372 89
imp 1252 1373
imp 1374 89
imp 1375 89
imp 735 1376
imp 1377 89
imp 1249 1378
imp 1234 1379
imp 1219 1380
imp 1204 1381
all 1382
all 1383
all 1384
all 1385
= 1 1002
imp 737 1387
imp 736 1388
= 767 787
imp 1390 89
all 1391
imp 1392 89
+ 793 690
= 792 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1393 1399
imp 1400 89
= 562 803
imp 1402 89
all 1403
imp 1404 89
+ 809 127
= 808 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
imp 1405 1411
imp 1412 89
= 665 1042
imp 1414 89
all 1415
imp 1416 89
+ 1047 112
= 958 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
= 818 835
imp 1426 89
all 1427
imp 1428 89
+ 840 364
= 792 1430
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 1429 1435
imp 1436 89
= 665 852
imp 1438 89
all 1439
imp 1440 89
+ 857 112
= 808 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1441 1447
imp 1448 89
= 850 1087
imp 1450 89
all 1451
imp 1452 89
+ 1092 512
= 958 1454
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
imp 1453 1459
imp 1460 89
imp 1461 89
imp 1449 1462
imp 1463 89
imp 1464 89
imp 1437 1465
imp 1466 89
imp 1467 89
imp 1425 1468
imp 1469 89
imp 1470 89
imp 1413 1471
imp 1472 89
imp 1473 89
imp 1401 1474
imp 1475 89
imp 1476 89
imp 765 1477
imp 1478 89
imp 1479 89
imp 761 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 756 1491
imp 755 1492
all 1493
all 1494
imp 1495 89
imp 754 1496
imp 1497 89
imp 1498 89
imp 745 1499
imp 1500 89
imp 1501 89
imp 1389 1502
imp 1503 89
imp 1504 89
imp 735 1505
imp 1506 89
* 168 974
s 1508
= 7 1509
imp 1510 89
all 1511
imp 1512 89
* 1 1509
+ 1514 5
= 981 1515
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 1513 1520
imp 1521 89
imp 973 1522
imp 683 1523
all 1524
all 1525
* 168 757
s 1527
= 7 1528
imp 1529 89
all 1530
imp 1531 89
* 1 1528
+ 1533 5
= 1018 1534
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 1532 1539
imp 1540 89
imp 1011 1541
imp 683 1542
all 1543
all 1544
* 168 937
s 1546
= 7 1547
imp 1548 89
all 1549
imp 1550 89
* 1 1547
+ 1552 5
= 944 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1551 1558
imp 1559 89
imp 1560 699
imp 683 1561
all 1562
all 1563
* 561 757
s 1565
= 665 1566
imp 1567 89
all 1568
imp 1569 89
* 1 1566
+ 1571 112
= 1018 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1570 1577
imp 1578 89
* 561 519
s 1580
= 169 1581
imp 1582 89
all 1583
imp 1584 89
* 1 1581
+ 1586 17
= 690 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 1585 1592
imp 1593 89
* 561 364
s 1595
= 7 1596
imp 1597 89
all 1598
imp 1599 89
* 1 1596
+ 1601 5
= 512 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
imp 1600 1607
imp 1608 89
= 562 766
imp 1610 89
all 1611
imp 1612 89
* 561 937
s 1614
= 665 1615
imp 1616 89
all 1617
imp 1618 89
* 1 1615
+ 1620 112
= 944 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 1619 1626
imp 1627 89
* 561 974
s 1629
= 169 1630
imp 1631 89
all 1632
imp 1633 89
* 1 1630
+ 1635 17
= 981 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
imp 1634 1641
imp 1642 89
= 7 1566
imp 1644 89
all 1645
imp 1646 89
+ 1571 5
= 1018 1648
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
imp 1647 1653
imp 1654 89
= 767 803
imp 1656 89
all 1657
imp 1658 89
+ 809 690
= 808 1660
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
imp 1659 1665
imp 1666 89
= 562 1042
imp 1668 89
all 1669
imp 1670 89
+ 1047 127
= 958 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 1671 1677
imp 1678 89
= 665 1057
imp 1680 89
all 1681
imp 1682 89
+ 1062 112
= 995 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 1683 1689
imp 1690 89
= 818 852
imp 1692 89
all 1693
imp 1694 89
+ 857 364
= 808 1696
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
imp 1695 1701
imp 1702 89
= 665 1087
imp 1704 89
all 1705
imp 1706 89
+ 1092 112
= 958 1708
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
imp 1707 1713
imp 1714 89
= 850 1102
imp 1716 89
all 1717
imp 1718 89
+ 1107 512
= 995 1720
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
imp 1719 1725
imp 1726 89
imp 1727 89
imp 1715 1728
imp 1729 89
imp 1730 89
imp 1703 1731
imp 1732 89
imp 1733 89
imp 1691 1734
imp 1735 89
imp 1736 89
imp 1679 1737
imp 1738 89
imp 1739 89
imp 1667 1740
imp 1741 89
imp 1742 89
imp 765 1743
imp 1744 89
imp 1745 89
imp 761 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 756 1757
imp 755 1758
all 1759
all 1760
imp 1761 89
imp 754 1762
imp 1763 89
imp 1764 89
imp 745 1765
imp 1766 89
imp 1767 89
imp 1252 1768
imp 1769 89
imp 1770 89
imp 735 1771
imp 1772 89
imp 1655 1773
imp 1643 1774
imp 1628 1775
imp 1613 1776
all 1777
all 1778
all 1779
all 1780
imp 1609 1781
imp 1594 1782
imp 1579 1783
imp 1564 1784
imp 1545 1785
imp 1526 1786
imp 1507 1787
imp 1386 1788
all 1789
all 1790
all 1791
all 1792
all 1793
all 1794
all 1795
all 1796
all 1797
all 1798
all 1799
all 1800
all 1801
all 1802
all 1803
all 1804
all 1805
= 1 944
imp 737 1807
imp 736 1808
imp 1809 1768
imp 1810 89
imp 1811 89
imp 735 1812
imp 1813 89
imp 1655 1814
imp 1643 1815
imp 1628 1816
imp 1204 1817
all 1818
all 1819
all 1820
all 1821
= 1 1018
imp 737 1823
imp 736 1824
= 767 1057
imp 1826 89
all 1827
imp 1828 89
+ 1062 690
= 995 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1829 1835
imp 1836 89
= 562 1072
imp 1838 89
all 1839
imp 1840 89
+ 1077 127
= 937 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1841 1847
imp 1848 89
* 168 1018
s 1850
= 665 1851
imp 1852 89
all 1853
imp 1854 89
* 1 1851
+ 1856 112
= 974 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1855 1862
imp 1863 89
= 818 1102
imp 1865 89
all 1866
imp 1867 89
+ 1107 364
= 995 1869
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
imp 1868 1874
imp 1875 89
= 665 1117
imp 1877 89
all 1878
imp 1879 89
+ 1122 112
= 937 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 1880 1886
imp 1887 89
* 6 1018
s 1889
= 850 1890
imp 1891 89
all 1892
imp 1893 89
* 1 1890
+ 1895 512
= 974 1896
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
imp 1894 1901
imp 1902 89
imp 1903 89
imp 1888 1904
imp 1905 89
imp 1906 89
imp 1876 1907
imp 1908 89
imp 1909 89
imp 1864 1910
imp 1911 89
imp 1912 89
imp 1849 1913
imp 1914 89
imp 1915 89
imp 1837 1916
imp 1917 89
imp 1918 89
imp 765 1919
imp 1920 89
imp 1921 89
imp 761 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 756 1933
imp 755 1934
all 1935
all 1936
imp 1937 89
imp 754 1938
imp 1939 89
imp 1940 89
imp 745 1941
imp 1942 89
imp 1943 89
imp 1825 1944
imp 1945 89
imp 1946 89
imp 735 1947
imp 1948 89
s 944
= 562 1950
imp 1951 89
all 1952
imp 1953 89
imp 1252 1944
imp 1955 89
imp 1956 89
imp 735 1957
imp 1958 89
imp 1609 1959
imp 1594 1960
imp 1579 1961
imp 1954 1962
all 1963
all 1964
all 1965
all 1966
s 757
+ 1968 1
s 1018
* 1970 364
s 1971
= 1969 1972
imp 1973 89
all 1974
imp 1975 89
* 1 1972
+ 1977 757
= 512 1978
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
imp 1976 1983
imp 1984 89
* 1970 112
s 1986
= 767 1987
imp 1988 89
all 1989
imp 1990 89
* 1 1987
+ 1992 690
= 127 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1991 1998
imp 1999 89
s 519
+ 2001 1
* 1970 5
s 2003
= 2002 2004
imp 2005 89
all 2006
imp 2007 89
* 1 2004
+ 2009 519
= 17 2010
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 2008 2015
imp 2016 89
imp 2017 89
imp 2000 2018
imp 2019 89
imp 2020 89
imp 1985 2021
imp 2022 89
imp 2023 89
imp 1967 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 1949 2044
imp 1822 2045
all 2046
all 2047
all 2048
all 2049
all 2050
all 2051
all 2052
all 2053
all 2054
all 2055
all 2056
= 169 690
imp 2058 89
all 2059
imp 2060 89
imp 1541 325
imp 2061 2062
all 2063
all 2064
* 936 112
s 2066
= 7 2067
imp 2068 89
all 2069
imp 2070 89
* 1 2067
+ 2072 5
= 127 2073
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
imp 2071 2078
imp 2079 89
imp 528 2080
imp 511 2081
all 2082
all 2083
imp 2084 89
imp 2065 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
all 2093
all 2094
all 2095
all 2096
all 2097
all 2098
imp 186 89
imp 2100 204
all 2101
all 2102
s 135
+ 2104 1
= 2105 18
imp 2106 89
all 2107
imp 2108 89
= 665 17
imp 2110 89
all 2111
imp 2112 89
imp 2109 2113
all 2114
all 2115
all 2116
= 562 512
imp 2118 89
all 2119
imp 2120 89
* 561 775
s 2122
= 665 2123
imp 2124 89
all 2125
imp 2126 89
* 1 2123
+ 2128 112
= 1253 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 2127 2134
imp 2135 89
* 561 792
s 2137
= 169 2138
imp 2139 89
all 2140
imp 2141 89
* 1 2138
+ 2143 17
= 768 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 2142 2149
imp 2150 89
= 7 1206
imp 2152 89
all 2153
imp 2154 89
+ 1211 5
= 785 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2155 2161
imp 2162 89
= 1 1253
imp 737 2164
imp 736 2165
v n28
* 168 2167
s 2168
= 767 2169
imp 2170 89
all 2171
imp 2172 89
v n29
* 1 2169
+ 2175 690
= 2174 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2173 2181
imp 2182 89
v n26
* 168 2184
s 2185
= 562 2186
imp 2187 89
all 2188
imp 2189 89
v n27
* 1 2186
+ 2192 127
= 2191 2193
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2190 2198
imp 2199 89
= 665 1255
imp 2201 89
all 2202
imp 2203 89
+ 1261 112
= 1260 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2204 2210
imp 2211 89
* 6 2167
s 2213
= 818 2214
imp 2215 89
all 2216
imp 2217 89
* 1 2214
+ 2219 364
= 2174 2220
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
imp 2218 2225
imp 2226 89
* 6 2184
s 2228
= 665 2229
imp 2230 89
all 2231
imp 2232 89
* 1 2229
+ 2234 112
= 2191 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2233 2240
imp 2241 89
= 850 1295
imp 2243 89
all 2244
imp 2245 89
+ 1300 512
= 1260 2247
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
imp 2246 2252
imp 2253 89
imp 2254 89
imp 2242 2255
imp 2256 89
imp 2257 89
imp 2227 2258
imp 2259 89
imp 2260 89
imp 2212 2261
imp 2262 89
imp 2263 89
imp 2200 2264
imp 2265 89
imp 2266 89
imp 2183 2267
imp 2268 89
imp 2269 89
imp 765 2270
imp 2271 89
imp 2272 89
imp 761 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 756 2284
imp 755 2285
all 2286
all 2287
imp 2288 89
imp 754 2289
imp 2290 89
imp 2291 89
imp 745 2292
imp 2293 89
imp 2294 89
imp 2166 2295
imp 2296 89
imp 2297 89
imp 735 2298
imp 2299 89
imp 2163 2300
imp 2151 2301
imp 2136 2302
imp 2121 2303
all 2304
all 2305
all 2306
all 2307
= 562 364
imp 2309 89
all 2310
imp 2311 89
= 665 1221
imp 2313 89
all 2314
imp 2315 89
+ 1226 112
= 738 2317
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
imp 2316 2322
imp 2323 89
= 169 1236
imp 2325 89
all 2326
imp 2327 89
+ 1241 17
= 1002 2329
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
imp 2328 2334
imp 2335 89
= 7 1615
imp 2337 89
all 2338
imp 2339 89
+ 1620 5
= 944 2341
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
imp 2340 2346
imp 2347 89
imp 2166 906
imp 2349 89
imp 2350 89
imp 735 2351
imp 2352 89
imp 2348 2353
imp 2336 2354
imp 2324 2355
imp 2312 2356
all 2357
all 2358
all 2359
all 2360
= 169 127
imp 2362 89
all 2363
imp 2364 89
* 168 792
s 2366
= 7 2367
imp 2368 89
all 2369
imp 2370 89
* 1 2367
+ 2372 5
= 768 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
imp 2371 2378
imp 2379 89
imp 2380 1541
imp 2365 2381
all 2382
all 2383
imp 934 699
imp 2365 2385
all 2386
all 2387
= 7 381
imp 2389 89
all 2390
imp 2391 89
* 1 381
+ 2393 5
= 512 2394
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2392 2399
imp 2400 89
imp 973 2401
imp 2365 2402
all 2403
all 2404
= 169 112
imp 2406 89
all 2407
imp 2408 89
* 721 757
s 2410
= 7 2411
imp 2412 89
all 2413
imp 2414 89
* 1 2411
+ 2416 5
= 1018 2417
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 2415 2422
imp 2423 89
imp 1011 2424
imp 2409 2425
all 2426
all 2427
* 721 519
s 2429
= 7 2430
imp 2431 89
all 2432
imp 2433 89
* 1 2430
+ 2435 5
= 690 2436
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 2434 2441
imp 2442 89
imp 1560 2443
imp 2409 2444
all 2445
all 2446
* 721 364
s 2448
= 7 2449
imp 2450 89
all 2451
imp 2452 89
* 1 2449
+ 2454 5
= 512 2455
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
imp 2453 2460
imp 2461 89
imp 1522 2462
imp 2409 2463
all 2464
all 2465
+ 512 364
= 562 2467
imp 2468 89
all 2469
imp 2470 89
= 665 1630
imp 2472 89
all 2473
imp 2474 89
+ 1635 112
= 981 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 2475 2481
imp 2482 89
= 169 1566
imp 2484 89
all 2485
imp 2486 89
+ 1571 17
= 1018 2488
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 2487 2493
imp 2494 89
= 7 1581
imp 2496 89
all 2497
imp 2498 89
+ 1586 5
= 690 2500
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
imp 2499 2505
imp 2506 89
imp 765 1146
imp 2508 89
imp 2509 89
imp 761 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 756 2521
imp 755 2522
all 2523
all 2524
imp 2525 89
imp 754 2526
imp 2527 89
imp 2528 89
imp 745 2529
imp 2530 89
imp 2531 89
imp 2166 2532
imp 2533 89
imp 2534 89
imp 735 2535
imp 2536 89
imp 2507 2537
imp 2495 2538
imp 2483 2539
imp 2471 2540
all 2541
all 2542
all 2543
all 2544
imp 2466 2545
imp 2447 2546
imp 2428 2547
imp 2405 2548
imp 2388 2549
imp 2384 2550
imp 2361 2551
imp 2308 2552
all 2553
all 2554
all 2555
all 2556
all 2557
all 2558
all 2559
all 2560
all 2561
all 2562
all 2563
all 2564
all 2565
all 2566
all 2567
all 2568
all 2569
all 2570
all 2571
all 2572
all 2573
imp 2348 911
imp 2336 2575
imp 2324 2576
imp 2121 2577
all 2578
all 2579
all 2580
all 2581
imp 741 2532
imp 2583 89
imp 2584 89
imp 735 2585
imp 2586 89
imp 2507 2587
imp 2495 2588
imp 2483 2589
imp 2312 2590
all 2591
all 2592
all 2593
all 2594
+ 981 974
= 562 2596
imp 2597 89
all 2598
imp 2599 89
imp 2166 1944
imp 2601 89
imp 2602 89
imp 735 2603
imp 2604 89
imp 1609 2605
imp 1594 2606
imp 1579 2607
imp 2600 2608
all 2609
all 2610
all 2611
all 2612
= 169 1018
imp 2614 89
all 2615
imp 2616 89
imp 2380 699
imp 2617 2618
all 2619
all 2620
imp 934 2401
imp 2617 2622
all 2623
all 2624
imp 973 325
imp 2617 2626
all 2627
all 2628
+ 1018 17
s 2630
* 2631 519
s 2632
= 7 2633
imp 2634 89
all 2635
imp 2636 89
* 1 2633
+ 2638 5
= 690 2639
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
imp 2637 2644
imp 2645 89
imp 1011 2646
imp 761 2647
all 2648
all 2649
* 2631 364
s 2651
= 7 2652
imp 2653 89
all 2654
imp 2655 89
* 1 2652
+ 2657 5
= 512 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2656 2663
imp 2664 89
imp 1560 2665
imp 761 2666
all 2667
all 2668
* 2631 112
s 2670
= 7 2671
imp 2672 89
all 2673
imp 2674 89
* 1 2671
+ 2676 5
= 127 2677
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 2675 2682
imp 2683 89
imp 1522 2684
imp 761 2685
all 2686
all 2687
imp 2688 89
imp 2669 2689
imp 2690 89
imp 2691 89
imp 2650 2692
imp 2693 89
imp 2694 89
imp 2629 2695
imp 2696 89
imp 2697 89
imp 2625 2698
imp 2699 89
imp 2700 89
imp 2621 2701
imp 2702 89
imp 2703 89
imp 2613 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2595 2724
imp 2582 2725
all 2726
all 2727
all 2728
all 2729
all 2730
all 2731
all 2732
all 2733
all 2734
all 2735
all 2736
all 2737
all 2738
all 2739
all 2740
= 1 937
imp 737 2742
imp 736 2743
imp 2744 2532
imp 2745 89
imp 2746 89
imp 735 2747
imp 2748 89
imp 2507 2749
imp 2495 2750
imp 2483 2751
imp 2121 2752
all 2753
all 2754
all 2755
all 2756
* 6 519
s 2758
= 216 2759
imp 2760 89
all 2761
imp 2762 89
* 1 2759
+ 2764 0
= 690 2765
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
imp 2763 2770
imp 2771 89
* 6 364
s 2773
= 1969 2774
imp 2775 89
all 2776
imp 2777 89
* 1 2774
+ 2779 757
= 512 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2778 2785
imp 2786 89
s 1968
+ 2788 1
* 6 112
s 2790
= 2789 2791
imp 2792 89
all 2793
imp 2794 89
* 1 2791
+ 2796 1968
= 127 2797
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
imp 2795 2802
imp 2803 89
imp 2804 89
imp 2787 2805
imp 2806 89
imp 2807 89
imp 2772 2808
imp 2809 89
imp 2810 89
imp 379 2811
imp 2812 89
imp 2813 89
imp 2757 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2057 2840
all 2841
all 2842
s 2788
s 2844
+ 2845 1
= 2846 2759
imp 2847 89
all 2848
imp 2849 89
+ 2764 2844
= 690 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2850 2856
imp 2857 89
= 216 2774
imp 2859 89
all 2860
imp 2861 89
+ 2779 0
= 512 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 2862 2868
imp 2869 89
+ 742 1
= 2871 2791
imp 2872 89
all 2873
imp 2874 89
+ 2796 51
= 127 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
imp 2875 2881
imp 2882 89
imp 2883 89
imp 2870 2884
imp 2885 89
imp 2886 89
imp 2858 2887
imp 2888 89
imp 2889 89
imp 379 2890
imp 2891 89
imp 2892 89
imp 2757 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2057 2919
all 2920
all 2921
= 1 981
imp 737 2923
imp 736 2924
imp 2925 2532
imp 2926 89
imp 2927 89
imp 735 2928
imp 2929 89
imp 2507 2930
imp 2495 2931
imp 2483 2932
imp 2121 2933
all 2934
all 2935
all 2936
all 2937
= 747 2759
imp 2939 89
all 2940
imp 2941 89
+ 2764 742
= 690 2943
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 2942 2948
imp 2949 89
= 216 2791
imp 2951 89
all 2952
imp 2953 89
+ 2796 0
= 127 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2954 2960
imp 2961 89
imp 2962 89
imp 2870 2963
imp 2964 89
imp 2965 89
imp 2950 2966
imp 2967 89
imp 2968 89
imp 379 2969
imp 2970 89
imp 2971 89
imp 2938 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2057 2998
all 2999
= 2871 2759
imp 3001 89
all 3002
imp 3003 89
+ 2764 51
= 690 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3004 3010
imp 3011 89
= 1969 2791
imp 3013 89
all 3014
imp 3015 89
+ 2796 757
= 127 3017
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 3016 3022
imp 3023 89
imp 3024 89
imp 2870 3025
imp 3026 89
imp 3027 89
imp 3012 3028
imp 3029 89
imp 3030 89
imp 379 3031
imp 3032 89
imp 3033 89
imp 2938 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 2057 3060
all 3061
imp 1809 2532
imp 3063 89
imp 3064 89
imp 735 3065
imp 3066 89
imp 2507 3067
imp 2495 3068
imp 2483 3069
imp 2121 3070
all 3071
all 3072
all 3073
all 3074
s 1970
+ 3076 1
= 3077 2759
imp 3078 89
all 3079
imp 3080 89
+ 2764 1970
= 690 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3081 3087
imp 3088 89
imp 3089 3028
imp 3090 89
imp 3091 89
imp 379 3092
imp 3093 89
imp 3094 89
imp 3075 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 2057 3124
all 3125
all 3126
imp 1389 2532
imp 3128 89
imp 3129 89
imp 735 3130
imp 3131 89
imp 2507 3132
imp 2495 3133
imp 2483 3134
imp 2121 3135
all 3136
all 3137
all 3138
all 3139
s 981
s 3141
+ 3142 1
= 3143 2759
imp 3144 89
all 3145
imp 3146 89
+ 2764 3141
= 690 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
imp 3147 3153
imp 3154 89
s 974
+ 3156 1
= 3157 2774
imp 3158 89
all 3159
imp 3160 89
+ 2779 974
= 512 3162
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 3161 3167
imp 3168 89
+ 1970 1
= 3170 2791
imp 3171 89
all 3172
imp 3173 89
+ 2796 1018
= 127 3175
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 3174 3180
imp 3181 89
imp 3182 89
imp 3169 3183
imp 3184 89
imp 3185 89
imp 3155 3186
imp 3187 89
imp 3188 89
imp 379 3189
imp 3190 89
imp 3191 89
imp 3140 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
+ 3141 1
= 3219 2759
imp 3220 89
all 3221
imp 3222 89
+ 2764 981
= 690 3224
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 3223 3229
imp 3230 89
= 3170 2774
imp 3232 89
all 3233
imp 3234 89
+ 2779 1018
= 512 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 3235 3241
imp 3242 89
imp 3243 3025
imp 3244 89
imp 3245 89
imp 3231 3246
imp 3247 89
imp 3248 89
imp 379 3249
imp 3250 89
imp 3251 89
imp 3140 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
s 3156
+ 3279 1
= 3280 2774
imp 3281 89
all 3282
imp 3283 89
+ 2779 3156
= 512 3285
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
imp 3284 3290
imp 3291 89
imp 3292 3025
imp 3293 89
imp 3294 89
imp 3155 3295
imp 3296 89
imp 3297 89
imp 379 3298
imp 3299 89
imp 3300 89
imp 3140 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 2741 3327
imp 2057 3328
imp 3278 3329
imp 3218 3330
all 3331
all 3332
all 3333
all 3334
all 3335
= 1 995
imp 737 3337
imp 736 3338
imp 3339 2532
imp 3340 89
imp 3341 89
imp 735 3342
imp 3343 89
imp 2507 3344
imp 2495 3345
imp 2483 3346
imp 2121 3347
all 3348
all 3349
all 3350
all 3351
= 3157 2759
imp 3353 89
all 3354
imp 3355 89
+ 2764 974
= 690 3357
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
imp 3356 3362
imp 3363 89
imp 3364 3246
imp 3365 89
imp 3366 89
imp 379 3367
imp 3368 89
imp 3369 89
imp 3352 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
all 3399
all 3400
imp 2741 3401
imp 2057 3402
all 3403
imp 2772 3246
imp 3405 89
imp 3406 89
imp 379 3407
imp 3408 89
imp 3409 89
imp 3075 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 734
all 3437
all 3438
all 3439
s 3076
s 3441
+ 3442 1
= 3443 2759
imp 3444 89
all 3445
imp 3446 89
+ 2764 3441
= 690 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 3447 3453
imp 3454 89
imp 3455 3028
imp 3456 89
imp 3457 89
imp 379 3458
imp 3459 89
imp 3460 89
imp 3075 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 752
all 3488
all 3489
all 3490
imp 2950 3028
imp 3492 89
imp 3493 89
imp 379 3494
imp 3495 89
imp 3496 89
imp 2757 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 191
all 3524
all 3525
imp 2757 3034
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
= 1 5
imp 3552 3553
all 3554
all 3555
= 3280 2759
imp 3557 89
all 3558
imp 3559 89
+ 2764 3156
= 690 3561
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
imp 3560 3566
imp 3567 89
imp 2870 3183
imp 3569 89
imp 3570 89
imp 3568 3571
imp 3572 89
imp 3573 89
imp 379 3574
imp 3575 89
imp 3576 89
imp 3352 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3568 3028
imp 3604 89
imp 3605 89
imp 379 3606
imp 3607 89
imp 3608 89
imp 3352 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 104
imp 3603 3636
all 3637
all 3638
all 3639
all 3640
= 3077 2774
imp 3642 89
all 3643
imp 3644 89
+ 2779 1970
= 512 3646
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
imp 3645 3651
imp 3652 89
imp 3653 3025
imp 3654 89
imp 3655 89
imp 3568 3656
imp 3657 89
imp 3658 89
imp 379 3659
imp 3660 89
imp 3661 89
imp 3352 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3169 3025
imp 3689 89
imp 3690 89
imp 3155 3691
imp 3692 89
imp 3693 89
imp 379 3694
imp 3695 89
imp 3696 89
imp 3140 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 2787 3183
imp 3724 89
imp 3725 89
imp 3231 3726
imp 3727 89
imp 3728 89
imp 379 3729
imp 3730 89
imp 3731 89
imp 3140 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3723 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3688 3764
all 3765
all 3766
all 3767
all 3768
imp 3231 3186
imp 3770 89
imp 3771 89
imp 379 3772
imp 3773 89
imp 3774 89
imp 3140 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3231 3691
imp 3802 89
imp 3803 89
imp 379 3804
imp 3805 89
imp 3806 89
imp 3140 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 104
imp 3801 3834
all 3835
all 3836
all 3837
all 3838
all 3839
all 2840
all 3841
all 3060
all 2998
all 2919
all 3845
imp 3278 3327
imp 3218 3847
all 3848
all 3849
all 3850
all 3851
all 3852
imp 3491 89
imp 3526 3854
imp 3855 89
imp 3856 89
imp 3556 3857
imp 3858 89
imp 3859 89
imp 3440 3860
imp 3861 89
imp 3862 89
imp 3769 3863
imp 3864 89
imp 3865 89
imp 3853 3866
imp 3867 89
imp 3868 89
imp 3846 3869
imp 3870 89
imp 3871 89
imp 3844 3872
imp 3873 89
imp 3874 89
imp 3843 3875
imp 3876 89
imp 3877 89
imp 3842 3878
imp 3879 89
imp 3880 89
imp 3840 3881
imp 3882 89
all 3401
hyp
spec 3403 1 3885
mp 2057 3886 3885
mp 2741 3887 3885
gen 3888
mp 3884 3885 3889
mp 3840 3885 3885
imp 3075 2814
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 2057 3917
spec 2842 5 3885
spec 3918 1 3919
mp 2057 3920 3885
gen 3921
gen 3922
mp 3842 3885 3923
spec 3061 1 3885
mp 2057 3925 3885
gen 3926
mp 3843 3885 3927
spec 2999 1 3885
mp 2057 3929 3885
gen 3930
mp 3844 3885 3931
imp 3075 2893
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 2057 3958
spec 2921 5 3885
spec 3959 1 3960
mp 2057 3961 3885
gen 3962
gen 3963
mp 3846 3885 3964
= 1 958
imp 737 3966
imp 736 3967
imp 3968 2532
imp 3969 89
imp 3970 89
imp 735 3971
imp 3972 89
imp 2507 3973
imp 2495 3974
imp 2483 3975
imp 2121 3976
all 3977
all 3978
all 3979
all 3980
s 937
s 3982
+ 3983 1
= 3984 2759
imp 3985 89
all 3986
imp 3987 89
+ 2764 3982
= 690 3989
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 3988 3994
imp 3995 89
= 3219 2774
imp 3997 89
all 3998
imp 3999 89
+ 2779 981
= 512 4001
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
imp 4000 4006
imp 4007 89
= 3157 2791
imp 4009 89
all 4010
imp 4011 89
+ 2796 974
= 127 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4012 4018
imp 4019 89
imp 4020 89
imp 4008 4021
imp 4022 89
imp 4023 89
imp 3996 4024
imp 4025 89
imp 4026 89
imp 379 4027
imp 4028 89
imp 4029 89
imp 3981 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
+ 3982 1
= 4057 2759
imp 4058 89
all 4059
imp 4060 89
+ 2764 937
= 690 4062
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
imp 4061 4067
imp 4068 89
imp 4069 3691
imp 4070 89
imp 4071 89
imp 379 4072
imp 4073 89
imp 4074 89
imp 3981 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
= 3143 2774
imp 4102 89
all 4103
imp 4104 89
+ 2779 3141
= 512 4106
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
imp 4105 4111
imp 4112 89
imp 4113 3025
imp 4114 89
imp 4115 89
imp 3996 4116
imp 4117 89
imp 4118 89
imp 379 4119
imp 4120 89
imp 4121 89
imp 3981 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 2741 4148
imp 2057 4149
imp 4101 4150
imp 4056 4151
imp 2121 2590
all 4153
all 4154
all 4155
all 4156
s 1950
+ 4158 1
= 4159 2759
imp 4160 89
all 4161
imp 4162 89
+ 2764 1950
= 690 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4163 4169
imp 4170 89
= 4057 2774
imp 4172 89
all 4173
imp 4174 89
+ 2779 937
= 512 4176
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
imp 4175 4181
imp 4182 89
imp 4183 3183
imp 4184 89
imp 4185 89
imp 4171 4186
imp 4187 89
imp 4188 89
imp 379 4189
imp 4190 89
imp 4191 89
imp 4157 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
+ 1950 1
= 4219 2759
imp 4220 89
all 4221
imp 4222 89
+ 2764 944
= 690 4224
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
imp 4223 4229
imp 4230 89
imp 4231 3246
imp 4232 89
imp 4233 89
imp 379 4234
imp 4235 89
imp 4236 89
imp 4157 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
= 3984 2774
imp 4264 89
all 4265
imp 4266 89
+ 2779 3982
= 512 4268
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
imp 4267 4273
imp 4274 89
imp 4275 3025
imp 4276 89
imp 4277 89
imp 4171 4278
imp 4279 89
imp 4280 89
imp 379 4281
imp 4282 89
imp 4283 89
imp 4157 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 2741 4310
imp 2057 4311
imp 4263 4312
imp 4218 4313
all 4314
= 1 808
imp 737 4316
imp 736 4317
imp 4318 2532
imp 4319 89
imp 4320 89
imp 735 4321
imp 4322 89
imp 2507 4323
imp 2495 4324
imp 2483 4325
imp 2121 4326
all 4327
all 4328
all 4329
all 4330
s 995
s 4332
+ 4333 1
= 4334 2759
imp 4335 89
all 4336
imp 4337 89
+ 2764 4332
= 690 4339
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
imp 4338 4344
imp 4345 89
imp 4346 3186
imp 4347 89
imp 4348 89
imp 379 4349
imp 4350 89
imp 4351 89
imp 4331 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
+ 4332 1
= 4379 2759
imp 4380 89
all 4381
imp 4382 89
+ 2764 995
= 690 4384
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
imp 4383 4389
imp 4390 89
imp 4391 3246
imp 4392 89
imp 4393 89
imp 379 4394
imp 4395 89
imp 4396 89
imp 4331 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4346 3295
imp 4424 89
imp 4425 89
imp 379 4426
imp 4427 89
imp 4428 89
imp 4331 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 2741 4455
imp 2057 4456
imp 4423 4457
imp 4378 4458
all 4459
all 4460
imp 1252 2532
imp 4462 89
imp 4463 89
imp 735 4464
imp 4465 89
imp 2507 4466
imp 2495 4467
imp 2483 4468
imp 2121 4469
all 4470
all 4471
all 4472
all 4473
imp 4474 3192
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4474 3252
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4474 3301
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 2741 4552
imp 2057 4553
imp 4526 4554
imp 4500 4555
all 4556
all 4557
all 4558
spec 3335 127 3885
spec 4559 112 4560
spec 4461 17 4561
spec 4315 5 4562
spec 4152 1 4563
mp 3218 4564 3885
mp 3278 4565 3885
mp 2057 4566 3885
mp 2741 4567 3885
intro 4568
intro 4569
gen 4570
gen 4571
gen 4572
gen 4573
gen 4574
mp 3853 3885 4575
mp 3769 3885 3885
mp 3440 3885 3885
mp 3556 3885 3885
mp 3526 3885 3885
mp 3491 4580 3885
intro 4581
mp 3856 4579 4582
intro 4583
mp 3859 4578 4584
intro 4585
mp 3862 4577 4586
intro 4587
mp 3865 4576 4588
intro 4589
mp 3868 3965 4590
intro 4591
mp 3871 3932 4592
intro 4593
mp 3874 3928 4594
intro 4595
mp 3877 3924 4596
intro 4597
mp 3880 3891 4598
intro 4599
mp 3883 3890 4600
intro 4601
intro 4602
mp 2741 4603 3885
intro 4604
mp 2057 4605 3885
intro 4606
imp 3723 104
imp 3218 4608
all 4609
all 4610
all 4611
imp 3838 4612
all 4613
imp 2772 3186
imp 4615 89
imp 4616 89
imp 379 4617
imp 4618 89
imp 4619 89
imp 3352 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 2772 3691
imp 4647 89
imp 4648 89
imp 379 4649
imp 4650 89
imp 4651 89
imp 3352 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 104
imp 4646 4679
all 4680
all 4681
all 4682
ind 3838
= 17 1
imp 4008 3025
imp 4686 89
imp 4687 89
imp 2772 4688
imp 4689 89
imp 4690 89
imp 379 4691
imp 4692 89
imp 4693 89
imp 3140 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
= 1 283
imp 4720 4721
imp 3981 3410
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 734
all 4749
spec 3439 112 3885
spec 4750 17 4751
spec 4722 1 4752
mp 4678 4753 3885
refl 1
law 4755
subst 3553 1 168 4754 4756
spec 4722 5 4752
mp 4646 4758 3885
subst 4685 168 1 4757 4759
intro 4760
intro 4761
gen 4762
gen 4763
gen 4764
mp 4683 4684 4765
imp 3292 3183
imp 4767 89
imp 4768 89
imp 3155 4769
imp 4770 89
imp 4771 89
imp 379 4772
imp 4773 89
imp 4774 89
imp 3140 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 3327 104
imp 4801 4802
all 4803
all 4804
imp 4611 4805
all 4806
ind 4611
imp 2870 4021
imp 4809 89
imp 4810 89
imp 3155 4811
imp 4812 89
imp 4813 89
imp 379 4814
imp 4815 89
imp 4816 89
imp 3140 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 3155 3028
imp 4844 89
imp 4845 89
imp 379 4846
imp 4847 89
imp 4848 89
imp 3140 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4875 4685
imp 4843 4876
imp 3996 3571
imp 4878 89
imp 4879 89
imp 379 4880
imp 4881 89
imp 4882 89
imp 3981 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 3996 3028
imp 4910 89
imp 4911 89
imp 379 4912
imp 4913 89
imp 4914 89
imp 3981 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 104
imp 4909 4942
all 4943
imp 4157 3577
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 4157 3609
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 104
imp 4970 4997
all 4998
all 4999
spec 3640 112 3885
spec 5000 17 5001
spec 4944 5 5002
spec 4877 1 5003
mp 3603 5004 3885
mp 3635 5005 3885
intro 5006
intro 5007
gen 5008
gen 5009
mp 3639 4808 5010
imp 3996 4688
imp 5012 89
imp 5013 89
imp 379 5014
imp 5015 89
imp 5016 89
imp 3981 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 2787 4021
imp 5044 89
imp 5045 89
imp 4069 5046
imp 5047 89
imp 5048 89
imp 379 5049
imp 5050 89
imp 5051 89
imp 3981 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 5043 5079
imp 5080 89
imp 5081 89
all 5082
imp 4183 3025
imp 5084 89
imp 5085 89
imp 4171 5086
imp 5087 89
imp 5088 89
imp 379 5089
imp 5090 89
imp 5091 89
imp 4157 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 4231 3726
imp 5119 89
imp 5120 89
imp 379 5121
imp 5122 89
imp 5123 89
imp 4157 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 5118 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
imp 4148 5156
imp 4171 3656
imp 5158 89
imp 5159 89
imp 379 5160
imp 5161 89
imp 5162 89
imp 4157 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 4346 3691
imp 5190 89
imp 5191 89
imp 379 5192
imp 5193 89
imp 5194 89
imp 4331 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 4391 3726
imp 5222 89
imp 5223 89
imp 379 5224
imp 5225 89
imp 5226 89
imp 4331 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
imp 5221 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 5189 5259
all 5260
imp 4331 3662
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 4474 3697
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 4474 3732
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 5313 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5287 5345
all 5346
all 5347
spec 3768 127 3885
spec 5348 112 5349
spec 5261 17 5350
spec 5157 5 5351
mp 4801 5352 3885
imp 4231 5046
imp 5354 89
imp 5355 89
imp 379 5356
imp 5357 89
imp 5358 89
imp 4157 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
imp 5118 5386
imp 5387 89
imp 5388 89
all 5389
imp 4113 3183
imp 5391 89
imp 5392 89
imp 3996 5393
imp 5394 89
imp 5395 89
imp 379 5396
imp 5397 89
imp 5398 89
imp 3981 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
= 4219 2774
imp 5426 89
all 5427
imp 5428 89
+ 2779 944
= 512 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 5429 5435
imp 5436 89
imp 5437 3025
imp 5438 89
imp 5439 89
imp 4346 5440
imp 5441 89
imp 5442 89
imp 379 5443
imp 5444 89
imp 5445 89
imp 4331 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5472 5254
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 4310 5477
imp 4346 3656
imp 5479 89
imp 5480 89
imp 379 5481
imp 5482 89
imp 5483 89
imp 4331 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
s 1002
s 5511
+ 5512 1
= 5513 2759
imp 5514 89
all 5515
imp 5516 89
+ 2764 5511
= 690 5518
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
imp 5517 5523
imp 5524 89
imp 5525 3691
imp 5526 89
imp 5527 89
imp 379 5528
imp 5529 89
imp 5530 89
imp 4474 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
+ 5511 1
= 5558 2759
imp 5559 89
all 5560
imp 5561 89
+ 2764 1002
= 690 5563
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
imp 5562 5568
imp 5569 89
imp 5570 3726
imp 5571 89
imp 5572 89
imp 379 5573
imp 5574 89
imp 5575 89
imp 4474 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
imp 5557 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
imp 5510 5608
all 5609
imp 4474 3662
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
= 1 792
imp 737 5637
imp 736 5638
imp 5639 2532
imp 5640 89
imp 5641 89
imp 735 5642
imp 5643 89
imp 2507 5644
imp 2495 5645
imp 2483 5646
imp 2121 5647
all 5648
all 5649
all 5650
all 5651
imp 5652 3697
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5652 3732
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
imp 5678 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5636 5710
all 5711
all 5712
spec 3768 364 3885
spec 5713 127 5714
spec 5610 112 5715
spec 5478 5 5716
mp 5425 5717 3885
= 112 17
imp 3243 4021
imp 5720 89
imp 5721 89
imp 4231 5722
imp 5723 89
imp 5724 89
imp 379 5725
imp 5726 89
imp 5727 89
imp 4157 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
= 3219 2791
imp 5755 89
all 5756
imp 5757 89
+ 2796 981
= 127 5759
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
imp 5758 5764
imp 5765 89
imp 5766 89
imp 3243 5767
imp 5768 89
imp 5769 89
imp 4231 5770
imp 5771 89
imp 5772 89
imp 379 5773
imp 5774 89
imp 5775 89
imp 4157 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
= 4057 2791
imp 5803 89
all 5804
imp 5805 89
+ 2796 937
= 127 5807
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
imp 5806 5812
imp 5813 89
imp 5814 89
imp 3169 5815
imp 5816 89
imp 5817 89
imp 4391 5818
imp 5819 89
imp 5820 89
imp 379 5821
imp 5822 89
imp 5823 89
imp 4331 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 4391 3691
imp 5851 89
imp 5852 89
imp 379 5853
imp 5854 89
imp 5855 89
imp 4331 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
= 127 1
imp 5882 5883
imp 5850 5884
imp 4008 3183
imp 5886 89
imp 5887 89
imp 5570 5888
imp 5889 89
imp 5890 89
imp 379 5891
imp 5892 89
imp 5893 89
imp 4474 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 5570 4688
imp 5921 89
imp 5922 89
imp 379 5923
imp 5924 89
imp 5925 89
imp 4474 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 104
imp 5920 5953
all 5954
s 958
+ 5956 1
= 5957 2759
imp 5958 89
all 5959
imp 5960 89
+ 2764 958
= 690 5962
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 5961 5967
imp 5968 89
imp 5969 3186
imp 5970 89
imp 5971 89
imp 379 5972
imp 5973 89
imp 5974 89
imp 5652 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 5969 3691
imp 6002 89
imp 6003 89
imp 379 6004
imp 6005 89
imp 6006 89
imp 5652 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
imp 6033 104
imp 6001 6034
all 6035
all 6036
spec 6037 5 3885
spec 5955 112 6038
spec 5885 17 6039
mp 5802 6040 3885
imp 2787 5767
imp 6042 89
imp 6043 89
imp 4391 6044
imp 6045 89
imp 6046 89
imp 379 6047
imp 6048 89
imp 6049 89
imp 4331 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
= 1 17
imp 5437 4021
imp 6078 89
imp 6079 89
imp 4346 6080
imp 6081 89
imp 6082 89
imp 379 6083
imp 6084 89
imp 6085 89
imp 4331 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 5472 4685
imp 6112 6113
= 4379 2774
imp 6115 89
all 6116
imp 6117 89
+ 2779 995
= 512 6119
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
imp 6118 6124
imp 6125 89
imp 6126 3183
imp 6127 89
imp 6128 89
imp 5525 6129
imp 6130 89
imp 6131 89
imp 379 6132
imp 6133 89
imp 6134 89
imp 4474 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 6126 3025
imp 6162 89
imp 6163 89
imp 5525 6164
imp 6165 89
imp 6166 89
imp 379 6167
imp 6168 89
imp 6169 89
imp 4474 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6196 104
imp 6161 6197
all 6198
spec 6199 5 3885
spec 6114 1 6200
mp 4218 6201 3885
mp 5118 6202 3885
refl 5
law 6204
subst 6077 5 1 6203 6205
subst 6076 1 5 6206 3885
mp 5754 6041 6207
intro 6208
mp 5385 3885 3885
intro 6210
intro 6211
mp 5387 3885 6212
intro 6213
dne 6214
mp 5385 6209 6215
intro 6216
mp 5118 3885 3885
intro 6218
intro 6219
mp 5387 3885 6220
intro 6221
dne 6222
mp 5118 6217 6223
intro 6224
mp 5388 6225 3885
mp 5719 3885 6226
intro 6227
gen 6228
mp 5390 5718 6229
intro 6230
dne 6231
intro 6232
mp 5078 3885 3885
intro 6234
intro 6235
mp 5080 3885 6236
intro 6237
dne 6238
mp 5078 6233 6239
intro 6240
mp 5043 3885 3885
intro 6242
intro 6243
mp 5080 3885 6244
intro 6245
dne 6246
mp 5043 6241 6247
intro 6248
mp 5081 6249 3885
mp 37 3885 6250
intro 6251
gen 6252
mp 5083 5353 6253
intro 6254
dne 6255
intro 6256
intro 6257
gen 6258
gen 6259
intro 6260
gen 6261
mp 4807 5011 6262
intro 6263
gen 6264
mp 4614 4766 6265
gen 6266
mp 3840 4607 6267
intro 6268
imp 5083 89
imp 4231 6044
imp 6271 89
imp 6272 89
imp 379 6273
imp 6274 89
imp 6275 89
imp 4157 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
imp 5118 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 2787 5815
imp 6309 89
imp 6310 89
imp 4391 6311
imp 6312 89
imp 6313 89
imp 379 6314
imp 6315 89
imp 6316 89
imp 4331 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
imp 5472 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
= 4219 2791
imp 6350 89
all 6351
imp 6352 89
+ 2796 944
= 127 6354
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
imp 6353 6359
imp 6360 89
imp 6361 89
imp 2787 6362
imp 6363 89
imp 6364 89
imp 5570 6365
imp 6366 89
imp 6367 89
imp 379 6368
imp 6369 89
imp 6370 89
imp 4474 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
imp 6196 6398
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
s 5956
+ 6404 1
= 6405 2759
imp 6406 89
all 6407
imp 6408 89
+ 2764 5956
= 690 6410
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
imp 6409 6415
imp 6416 89
= 5558 2774
imp 6418 89
all 6419
imp 6420 89
+ 2779 1002
= 512 6422
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 6421 6427
imp 6428 89
imp 6429 3025
imp 6430 89
imp 6431 89
imp 6417 6432
imp 6433 89
imp 6434 89
imp 379 6435
imp 6436 89
imp 6437 89
imp 5652 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
= 4379 2791
imp 6465 89
all 6466
imp 6467 89
+ 2796 995
= 127 6469
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 6468 6474
imp 6475 89
imp 6476 89
imp 2787 6477
imp 6478 89
imp 6479 89
imp 5969 6480
imp 6481 89
imp 6482 89
imp 379 6483
imp 6484 89
imp 6485 89
imp 5652 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
imp 6464 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
= 1 768
imp 737 6519
imp 736 6520
imp 6521 2532
imp 6522 89
imp 6523 89
imp 735 6524
imp 6525 89
imp 2507 6526
imp 2495 6527
imp 2483 6528
imp 2121 6529
all 6530
all 6531
all 6532
all 6533
s 738
s 6535
+ 6536 1
= 6537 2759
imp 6538 89
all 6539
imp 6540 89
+ 2764 6535
= 690 6542
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
imp 6541 6547
imp 6548 89
= 5957 2774
imp 6550 89
all 6551
imp 6552 89
+ 2779 958
= 512 6554
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
imp 6553 6559
imp 6560 89
imp 6561 3025
imp 6562 89
imp 6563 89
imp 6549 6564
imp 6565 89
imp 6566 89
imp 379 6567
imp 6568 89
imp 6569 89
imp 6534 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
+ 6535 1
= 6597 2759
imp 6598 89
all 6599
imp 6600 89
+ 2764 738
= 690 6602
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
imp 6601 6607
imp 6608 89
= 5558 2791
imp 6610 89
all 6611
imp 6612 89
+ 2796 1002
= 127 6614
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
imp 6613 6619
imp 6620 89
imp 6621 89
imp 2787 6622
imp 6623 89
imp 6624 89
imp 6609 6625
imp 6626 89
imp 6627 89
imp 379 6628
imp 6629 89
imp 6630 89
imp 6534 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 6596 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
= 1 775
imp 737 6664
imp 736 6665
imp 6666 2532
imp 6667 89
imp 6668 89
imp 735 6669
imp 6670 89
imp 2507 6671
imp 2495 6672
imp 2483 6673
imp 2121 6674
all 6675
all 6676
all 6677
all 6678
s 808
s 6680
+ 6681 1
= 6682 2759
imp 6683 89
all 6684
imp 6685 89
+ 2764 6680
= 690 6687
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
imp 6686 6692
imp 6693 89
= 6597 2774
imp 6695 89
all 6696
imp 6697 89
+ 2779 738
= 512 6699
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
imp 6698 6704
imp 6705 89
imp 6706 3025
imp 6707 89
imp 6708 89
imp 6694 6709
imp 6710 89
imp 6711 89
imp 379 6712
imp 6713 89
imp 6714 89
imp 6679 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
+ 6680 1
= 6742 2759
imp 6743 89
all 6744
imp 6745 89
+ 2764 808
= 690 6747
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
imp 6746 6752
imp 6753 89
= 5957 2791
imp 6755 89
all 6756
imp 6757 89
+ 2796 958
= 127 6759
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
imp 6758 6764
imp 6765 89
imp 6766 89
imp 2787 6767
imp 6768 89
imp 6769 89
imp 6754 6770
imp 6771 89
imp 6772 89
imp 379 6773
imp 6774 89
imp 6775 89
imp 6679 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
imp 6741 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
imp 2121 2540
all 6809
all 6810
all 6811
all 6812
s 785
s 6814
+ 6815 1
= 6816 2759
imp 6817 89
all 6818
imp 6819 89
+ 2764 6814
= 690 6821
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
imp 6820 6826
imp 6827 89
= 6742 2774
imp 6829 89
all 6830
imp 6831 89
+ 2779 808
= 512 6833
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
imp 6832 6838
imp 6839 89
imp 6840 3025
imp 6841 89
imp 6842 89
imp 6828 6843
imp 6844 89
imp 6845 89
imp 379 6846
imp 6847 89
imp 6848 89
imp 6813 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
+ 6814 1
= 6876 2759
imp 6877 89
all 6878
imp 6879 89
+ 2764 785
= 690 6881
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
imp 6880 6886
imp 6887 89
= 6597 2791
imp 6889 89
all 6890
imp 6891 89
+ 2796 738
= 127 6893
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 6892 6898
imp 6899 89
imp 6900 89
imp 2787 6901
imp 6902 89
imp 6903 89
imp 6888 6904
imp 6905 89
imp 6906 89
imp 379 6907
imp 6908 89
imp 6909 89
imp 6813 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
imp 6875 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
= 1970 0
= 690 2788
imp 6943 6944
= 1970 51
= 1968 0
= 690 974
imp 6947 6948
imp 6946 6949
= 1970 742
= 690 0
imp 6947 6952
imp 6951 6953
= 747 3156
imp 6955 89
all 6956
imp 6957 89
= 690 51
imp 6947 6959
imp 6958 6960
= 3141 6
= 3156 193
= 7 512
imp 6964 89
all 6965
imp 6966 89
= 5513 1072
imp 6968 89
all 6969
imp 6970 89
+ 1077 5511
= 937 6972
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
imp 6971 6977
imp 6978 89
= 562 1851
imp 6980 89
all 6981
imp 6982 89
+ 1856 127
= 974 6984
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
imp 6983 6989
imp 6990 89
* 168 690
s 6992
= 665 6993
imp 6994 89
all 6995
imp 6996 89
* 1 6993
+ 6998 112
= 757 6999
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
imp 6997 7004
imp 7005 89
= 818 1117
imp 7007 89
all 7008
imp 7009 89
+ 1122 364
= 937 7011
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
imp 7010 7016
imp 7017 89
= 665 1890
imp 7019 89
all 7020
imp 7021 89
+ 1895 112
= 974 7023
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
imp 7022 7028
imp 7029 89
* 6 690
s 7031
= 4219 7032
imp 7033 89
all 7034
imp 7035 89
* 1 7032
+ 7037 944
= 757 7038
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 7036 7043
imp 7044 89
imp 7045 89
imp 7030 7046
imp 7047 89
imp 7048 89
imp 7018 7049
imp 7050 89
imp 7051 89
imp 7006 7052
imp 7053 89
imp 7054 89
imp 6991 7055
imp 7056 89
imp 7057 89
imp 6979 7058
imp 7059 89
imp 7060 89
imp 6967 7061
imp 7062 89
imp 7063 89
imp 683 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 6963 7075
imp 6962 7076
all 7077
all 7078
imp 7079 89
imp 6961 7080
imp 7081 89
imp 7082 89
imp 6954 7083
imp 7084 89
imp 7085 89
imp 6950 7086
imp 7087 89
imp 7088 89
imp 6945 7089
imp 7090 89
= 1970 1970
= 1968 1968
= 7 127
imp 7094 89
all 7095
imp 7096 89
= 4159 1851
imp 7098 89
all 7099
imp 7100 89
+ 1856 1950
= 974 7102
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
imp 7101 7107
imp 7108 89
= 4057 6993
imp 7110 89
all 7111
imp 7112 89
+ 6998 937
= 757 7114
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
imp 7113 7119
imp 7120 89
= 665 514
imp 7122 89
all 7123
imp 7124 89
+ 520 112
= 519 7126
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
imp 7125 7131
imp 7132 89
= 4219 1890
imp 7134 89
all 7135
imp 7136 89
+ 1895 944
= 974 7138
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 7137 7143
imp 7144 89
= 665 7032
imp 7146 89
all 7147
imp 7148 89
+ 7037 112
= 757 7150
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
imp 7149 7155
imp 7156 89
* 6 512
s 7158
= 3219 7159
imp 7160 89
all 7161
imp 7162 89
* 1 7159
+ 7164 981
= 519 7165
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
imp 7163 7170
imp 7171 89
imp 7172 89
imp 7157 7173
imp 7174 89
imp 7175 89
imp 7145 7176
imp 7177 89
imp 7178 89
imp 7133 7179
imp 7180 89
imp 7181 89
imp 7121 7182
imp 7183 89
imp 7184 89
imp 7109 7185
imp 7186 89
imp 7187 89
imp 7097 7188
imp 7189 89
imp 7190 89
imp 2365 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
all 7200
= 3156 3156
= 1970 193
= 7 364
imp 7204 89
all 7205
imp 7206 89
= 4334 1509
imp 7208 89
all 7209
imp 7210 89
+ 1514 4332
= 981 7212
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
imp 7211 7217
imp 7218 89
= 562 1528
imp 7220 89
all 7221
imp 7222 89
+ 1533 127
= 1018 7224
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
imp 7223 7229
imp 7230 89
= 665 685
imp 7232 89
all 7233
imp 7234 89
+ 691 112
= 690 7236
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 7235 7241
imp 7242 89
* 6 974
s 7244
= 4379 7245
imp 7246 89
all 7247
imp 7248 89
* 1 7245
+ 7250 995
= 981 7251
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
imp 7249 7256
imp 7257 89
* 6 757
s 7259
= 665 7260
imp 7261 89
all 7262
imp 7263 89
* 1 7260
+ 7265 112
= 1018 7266
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
imp 7264 7271
imp 7272 89
imp 4069 89
imp 7273 7274
imp 7275 89
imp 7276 89
imp 7258 7277
imp 7278 89
imp 7279 89
imp 7243 7280
imp 7281 89
imp 7282 89
imp 7231 7283
imp 7284 89
imp 7285 89
imp 7219 7286
imp 7287 89
imp 7288 89
imp 7207 7289
imp 7290 89
imp 7291 89
imp 511 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7203 7303
imp 7202 7304
spec 7078 1018 3885
spec 7305 757 7306
mp 7092 7307 3885
mp 7093 7308 3885
= 1 1260
imp 737 7310
imp 736 7311
imp 7312 2532
imp 7313 89
imp 7314 89
imp 735 7315
imp 7316 89
imp 2507 7317
imp 2495 7318
imp 2483 7319
imp 2121 7320
all 7321
all 7322
all 7323
all 7324
s 792
s 7326
+ 7327 1
= 7328 2759
imp 7329 89
all 7330
imp 7331 89
+ 2764 7326
= 690 7333
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
imp 7332 7338
imp 7339 89
= 6876 2774
imp 7341 89
all 7342
imp 7343 89
+ 2779 785
= 512 7345
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
imp 7344 7350
imp 7351 89
imp 7352 3025
imp 7353 89
imp 7354 89
imp 7340 7355
imp 7356 89
imp 7357 89
imp 379 7358
imp 7359 89
imp 7360 89
imp 7325 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
+ 7326 1
= 7388 2759
imp 7389 89
all 7390
imp 7391 89
+ 2764 792
= 690 7393
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
imp 7392 7398
imp 7399 89
= 6742 2791
imp 7401 89
all 7402
imp 7403 89
+ 2796 808
= 127 7405
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
imp 7404 7410
imp 7411 89
imp 7412 89
imp 2787 7413
imp 7414 89
imp 7415 89
imp 7400 7416
imp 7417 89
imp 7418 89
imp 379 7419
imp 7420 89
imp 7421 89
imp 7325 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
imp 7387 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
= 1 2184
imp 737 7455
imp 736 7456
imp 7457 2532
imp 7458 89
imp 7459 89
imp 735 7460
imp 7461 89
imp 2507 7462
imp 2495 7463
imp 2483 7464
imp 2121 7465
all 7466
all 7467
all 7468
all 7469
s 768
s 7471
+ 7472 1
= 7473 2759
imp 7474 89
all 7475
imp 7476 89
+ 2764 7471
= 690 7478
imp 7479 89
all 7480
imp 7481 89
imp 7482 89
imp 7477 7483
imp 7484 89
= 7388 2774
imp 7486 89
all 7487
imp 7488 89
+ 2779 792
= 512 7490
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 7489 7495
imp 7496 89
imp 7497 3025
imp 7498 89
imp 7499 89
imp 7485 7500
imp 7501 89
imp 7502 89
imp 379 7503
imp 7504 89
imp 7505 89
imp 7470 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
+ 7471 1
= 7533 2759
imp 7534 89
all 7535
imp 7536 89
+ 2764 768
= 690 7538
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
imp 7537 7543
imp 7544 89
= 6876 2791
imp 7546 89
all 7547
imp 7548 89
+ 2796 785
= 127 7550
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
imp 7549 7555
imp 7556 89
imp 7557 89
imp 2787 7558
imp 7559 89
imp 7560 89
imp 7545 7561
imp 7562 89
imp 7563 89
imp 379 7564
imp 7565 89
imp 7566 89
imp 7470 7567
imp 7568 89
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 7532 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
= 1 2191
imp 737 7600
imp 736 7601
imp 7602 2532
imp 7603 89
imp 7604 89
imp 735 7605
imp 7606 89
imp 2507 7607
imp 2495 7608
imp 2483 7609
imp 2121 7610
all 7611
all 7612
all 7613
all 7614
s 775
s 7616
+ 7617 1
= 7618 2759
imp 7619 89
all 7620
imp 7621 89
+ 2764 7616
= 690 7623
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
imp 7622 7628
imp 7629 89
= 7533 2774
imp 7631 89
all 7632
imp 7633 89
+ 2779 768
= 512 7635
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
imp 7634 7640
imp 7641 89
imp 7642 3025
imp 7643 89
imp 7644 89
imp 7630 7645
imp 7646 89
imp 7647 89
imp 379 7648
imp 7649 89
imp 7650 89
imp 7615 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
+ 7616 1
= 7678 2759
imp 7679 89
all 7680
imp 7681 89
+ 2764 775
= 690 7683
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
imp 7682 7688
imp 7689 89
= 7388 2791
imp 7691 89
all 7692
imp 7693 89
+ 2796 792
= 127 7695
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
imp 7694 7700
imp 7701 89
imp 7702 89
imp 2787 7703
imp 7704 89
imp 7705 89
imp 7690 7706
imp 7707 89
imp 7708 89
imp 379 7709
imp 7710 89
imp 7711 89
imp 7615 7712
imp 7713 89
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
imp 7677 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
imp 7497 4021
imp 7745 89
imp 7746 89
imp 7485 7747
imp 7748 89
imp 7749 89
imp 379 7750
imp 7751 89
imp 7752 89
imp 7470 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
imp 3169 7558
imp 7780 89
imp 7781 89
imp 7545 7782
imp 7783 89
imp 7784 89
imp 379 7785
imp 7786 89
imp 7787 89
imp 7470 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
imp 7779 7815
imp 7816 89
spec 7742 17 3885
= 768 2476
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
imp 2475 7823
imp 7824 89
= 2191 1048
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
imp 1046 7830
imp 7831 89
= 2191 1093
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
imp 1091 7837
imp 7838 89
imp 7839 1134
imp 7840 89
imp 7841 89
imp 1085 7842
imp 7843 89
imp 7844 89
imp 1070 7845
imp 7846 89
imp 7847 89
imp 7832 7848
imp 7849 89
imp 7850 89
imp 765 7851
imp 7852 89
imp 7853 89
imp 761 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
imp 756 7865
imp 755 7866
all 7867
all 7868
imp 7869 89
imp 754 7870
imp 7871 89
imp 7872 89
imp 745 7873
imp 7874 89
imp 7875 89
imp 7312 7876
imp 7877 89
imp 7878 89
imp 735 7879
imp 7880 89
imp 2507 7881
imp 2495 7882
imp 7825 7883
imp 2121 7884
all 7885
all 7886
all 7887
all 7888
= 738 7333
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
imp 7332 7894
imp 7895 89
imp 7352 3183
imp 7897 89
imp 7898 89
imp 7896 7899
imp 7900 89
imp 7901 89
imp 379 7902
imp 7903 89
imp 7904 89
imp 7889 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
spec 7777 1018 3885
* 561 785
s 7930
= 665 7931
imp 7932 89
all 7933
imp 7934 89
* 1 7931
+ 7936 112
= 792 7937
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
imp 7935 7942
imp 7943 89
* 168 1260
s 7945
= 767 7946
imp 7947 89
all 7948
imp 7949 89
* 1 7946
+ 7951 690
= 2184 7952
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
imp 7950 7957
imp 7958 89
* 6 1260
s 7960
= 818 7961
imp 7962 89
all 7963
imp 7964 89
* 1 7961
+ 7966 364
= 2184 7967
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
imp 7965 7972
imp 7973 89
imp 7974 1134
imp 7975 89
imp 7976 89
imp 1085 7977
imp 7978 89
imp 7979 89
imp 1070 7980
imp 7981 89
imp 7982 89
imp 7959 7983
imp 7984 89
imp 7985 89
imp 765 7986
imp 7987 89
imp 7988 89
imp 761 7989
imp 7990 89
imp 7991 89
all 7992
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
imp 756 8000
imp 755 8001
all 8002
all 8003
imp 8004 89
imp 754 8005
imp 8006 89
imp 8007 89
imp 745 8008
imp 8009 89
imp 8010 89
imp 2166 8011
imp 8012 89
imp 8013 89
imp 735 8014
imp 8015 89
imp 2507 8016
imp 2495 8017
imp 7944 8018
imp 2121 8019
all 8020
all 8021
all 8022
all 8023
= 6816 1087
imp 8025 89
all 8026
imp 8027 89
+ 1092 6814
= 958 8029
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
imp 8028 8034
imp 8035 89
imp 8036 6843
imp 8037 89
imp 8038 89
imp 379 8039
imp 8040 89
imp 8041 89
imp 8024 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
all 8060
imp 8061 89
spec 7926 757 3885
= 738 2488
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
imp 2487 8068
imp 8069 89
= 775 1063
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
imp 1061 8075
imp 8076 89
= 775 1108
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
imp 1106 8082
imp 8083 89
imp 8084 1131
imp 8085 89
imp 8086 89
imp 1308 8087
imp 8088 89
imp 8089 89
imp 1085 8090
imp 8091 89
imp 8092 89
imp 8077 8093
imp 8094 89
imp 8095 89
imp 1269 8096
imp 8097 89
imp 8098 89
imp 765 8099
imp 8100 89
imp 8101 89
imp 761 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 756 8113
imp 755 8114
all 8115
all 8116
imp 8117 89
imp 754 8118
imp 8119 89
imp 8120 89
imp 745 8121
imp 8122 89
imp 8123 89
imp 6666 8124
imp 8125 89
imp 8126 89
imp 735 8127
imp 8128 89
imp 2507 8129
imp 8070 8130
imp 1219 8131
imp 2121 8132
all 8133
all 8134
all 8135
all 8136
* 6 995
s 8138
= 6682 8139
imp 8140 89
all 8141
imp 8142 89
* 1 8139
+ 8144 6680
= 1002 8145
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
imp 8143 8150
imp 8151 89
= 944 6699
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
imp 6698 8157
imp 8158 89
= 767 2791
imp 8160 89
all 8161
imp 8162 89
+ 2796 690
= 127 8164
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
imp 8163 8169
imp 8170 89
imp 8171 89
imp 8159 8172
imp 8173 89
imp 8174 89
imp 8152 8175
imp 8176 89
imp 8177 89
imp 379 8178
imp 8179 89
imp 8180 89
imp 8137 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
spec 8060 690 3885
* 561 738
s 8200
= 665 8201
imp 8202 89
all 8203
imp 8204 89
* 1 8201
+ 8206 112
= 808 8207
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
imp 8205 8212
imp 8213 89
* 561 1002
s 8215
= 169 8216
imp 8217 89
all 8218
imp 8219 89
* 1 8216
+ 8221 17
= 958 8222
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 8220 8227
imp 8228 89
* 168 775
s 8230
= 767 8231
imp 8232 89
all 8233
imp 8234 89
* 1 8231
+ 8236 690
= 1253 8237
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
imp 8235 8242
imp 8243 89
= 562 2367
imp 8245 89
all 8246
imp 8247 89
+ 2372 127
= 768 8249
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
imp 8248 8254
imp 8255 89
* 6 775
s 8257
= 818 8258
imp 8259 89
all 8260
imp 8261 89
* 1 8258
+ 8263 364
= 1253 8264
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
imp 8262 8269
imp 8270 89
* 6 792
s 8272
= 665 8273
imp 8274 89
all 8275
imp 8276 89
* 1 8273
+ 8278 112
= 768 8279
imp 8280 89
all 8281
imp 8282 89
imp 8283 89
imp 8277 8284
imp 8285 89
imp 8286 1131
imp 8287 89
imp 8288 89
imp 8271 8289
imp 8290 89
imp 8291 89
imp 1085 8292
imp 8293 89
imp 8294 89
imp 8256 8295
imp 8296 89
imp 8297 89
imp 8244 8298
imp 8299 89
imp 8300 89
imp 765 8301
imp 8302 89
imp 8303 89
imp 761 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
imp 756 8315
imp 755 8316
all 8317
all 8318
imp 8319 89
imp 754 8320
imp 8321 89
imp 8322 89
imp 745 8323
imp 8324 89
imp 8325 89
imp 6521 8326
imp 8327 89
imp 8328 89
imp 735 8329
imp 8330 89
imp 2507 8331
imp 8229 8332
imp 8214 8333
imp 2121 8334
all 8335
all 8336
all 8337
all 8338
= 6537 1102
imp 8340 89
all 8341
imp 8342 89
+ 1107 6535
= 995 8344
imp 8345 89
all 8346
imp 8347 89
imp 8348 89
imp 8343 8349
imp 8350 89
= 5957 1117
imp 8352 89
all 8353
imp 8354 89
+ 1122 958
= 937 8356
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
imp 8355 8361
imp 8362 89
= 2002 2791
imp 8364 89
all 8365
imp 8366 89
+ 2796 519
= 127 8368
imp 8369 89
all 8370
imp 8371 89
imp 8372 89
imp 8367 8373
imp 8374 89
imp 8375 89
imp 8363 8376
imp 8377 89
imp 8378 89
imp 8351 8379
imp 8380 89
imp 8381 89
imp 379 8382
imp 8383 89
imp 8384 89
imp 8339 8385
imp 8386 89
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
spec 8196 519 3885
= 944 2500
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
imp 2499 8405
imp 8406 89
= 808 1078
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
imp 1076 8412
imp 8413 89
= 808 1123
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
imp 1121 8419
imp 8420 89
imp 8421 89
imp 848 8422
imp 8423 89
imp 8424 89
imp 833 8425
imp 8426 89
imp 8427 89
imp 8414 8428
imp 8429 89
imp 8430 89
imp 801 8431
imp 8432 89
imp 8433 89
imp 784 8434
imp 8435 89
imp 8436 89
imp 765 8437
imp 8438 89
imp 8439 89
imp 761 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 756 8451
imp 755 8452
all 8453
all 8454
imp 8455 89
imp 754 8456
imp 8457 89
imp 8458 89
imp 745 8459
imp 8460 89
imp 8461 89
imp 5639 8462
imp 8463 89
imp 8464 89
imp 735 8465
imp 8466 89
imp 8407 8467
imp 2336 8468
imp 2324 8469
imp 2121 8470
all 8471
all 8472
all 8473
all 8474
* 6 937
s 8476
= 6405 8477
imp 8478 89
all 8479
imp 8480 89
* 1 8477
+ 8482 5956
= 944 8483
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
imp 8481 8488
imp 8489 89
= 5558 7245
imp 8491 89
all 8492
imp 8493 89
+ 7250 1002
= 981 8495
imp 8496 89
all 8497
imp 8498 89
imp 8499 89
imp 8494 8500
imp 8501 89
= 850 2791
imp 8503 89
all 8504
imp 8505 89
+ 2796 512
= 1018 8507
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
imp 8506 8512
imp 8513 89
imp 8514 89
imp 8502 8515
imp 8516 89
imp 8517 89
imp 8490 8518
imp 8519 89
imp 8520 89
imp 379 8521
imp 8522 89
imp 8523 89
imp 8475 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
spec 8397 512 3885
= 665 8216
imp 8537 89
all 8538
imp 8539 89
+ 8221 112
= 958 8541
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
imp 8540 8546
imp 8547 89
* 561 944
s 8549
= 169 8550
imp 8551 89
all 8552
imp 8553 89
* 1 8550
+ 8555 17
= 995 8556
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
imp 8554 8561
imp 8562 89
* 561 981
s 8564
= 7 8565
imp 8566 89
all 8567
imp 8568 89
* 1 8565
+ 8570 5
= 937 8571
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
imp 8569 8576
imp 8577 89
= 767 2367
imp 8579 89
all 8580
imp 8581 89
+ 2372 690
= 768 8583
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
imp 8582 8588
imp 8589 89
= 562 921
imp 8591 89
all 8592
imp 8593 89
+ 926 127
= 785 8595
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
imp 8594 8600
imp 8601 89
= 665 960
imp 8603 89
all 8604
imp 8605 89
+ 965 112
= 738 8607
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
imp 8606 8612
imp 8613 89
= 818 8273
imp 8615 89
all 8616
imp 8617 89
+ 8278 364
= 768 8619
imp 8620 89
all 8621
imp 8622 89
imp 8623 89
imp 8618 8624
imp 8625 89
* 6 808
s 8627
= 665 8628
imp 8629 89
all 8630
imp 8631 89
* 1 8628
+ 8633 112
= 785 8634
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
imp 8632 8639
imp 8640 89
* 6 958
s 8642
= 850 8643
imp 8644 89
all 8645
imp 8646 89
* 1 8643
+ 8648 512
= 738 8649
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
imp 8647 8654
imp 8655 89
imp 8656 89
imp 8641 8657
imp 8658 89
imp 8659 89
imp 8626 8660
imp 8661 89
imp 8662 89
imp 8614 8663
imp 8664 89
imp 8665 89
imp 8602 8666
imp 8667 89
imp 8668 89
imp 8590 8669
imp 8670 89
imp 8671 89
imp 765 8672
imp 8673 89
imp 8674 89
imp 761 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
all 8684
imp 8685 89
imp 756 8686
imp 755 8687
all 8688
all 8689
imp 8690 89
imp 754 8691
imp 8692 89
imp 8693 89
imp 745 8694
imp 8695 89
imp 8696 89
imp 1252 8697
imp 8698 89
imp 8699 89
imp 735 8700
imp 8701 89
imp 8578 8702
imp 8563 8703
imp 8548 8704
imp 2121 8705
all 8706
all 8707
all 8708
all 8709
= 5513 1117
imp 8711 89
all 8712
imp 8713 89
+ 1122 5511
= 937 8715
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
imp 8714 8720
imp 8721 89
= 4379 1890
imp 8723 89
all 8724
imp 8725 89
+ 1895 995
= 974 8727
imp 8728 89
all 8729
imp 8730 89
imp 8731 89
imp 8726 8732
imp 8733 89
= 818 7032
imp 8735 89
all 8736
imp 8737 89
+ 7037 364
= 757 8739
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
imp 8738 8744
imp 8745 89
imp 8746 89
imp 8734 8747
imp 8748 89
imp 8749 89
imp 8722 8750
imp 8751 89
imp 8752 89
imp 379 8753
imp 8754 89
imp 8755 89
imp 8710 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
spec 8533 364 3885
= 562 1018
imp 8766 89
all 8767
imp 8768 89
= 665 1236
imp 8770 89
all 8771
imp 8772 89
+ 1241 112
= 1002 8774
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
imp 8773 8779
imp 8780 89
= 169 1615
imp 8782 89
all 8783
imp 8784 89
+ 1620 17
= 944 8786
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
imp 8785 8791
imp 8792 89
= 7 1630
imp 8794 89
all 8795
imp 8796 89
+ 1635 5
= 981 8798
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
imp 8797 8803
imp 8804 89
imp 4318 1502
imp 8806 89
imp 8807 89
imp 735 8808
imp 8809 89
imp 8805 8810
imp 8793 8811
imp 8781 8812
imp 8769 8813
all 8814
all 8815
all 8816
all 8817
= 4334 7245
imp 8819 89
all 8820
imp 8821 89
+ 7250 4332
= 981 8823
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
imp 8822 8828
imp 8829 89
= 4219 7260
imp 8831 89
all 8832
imp 8833 89
+ 7265 944
= 1018 8835
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
imp 8834 8840
imp 8841 89
= 562 2759
imp 8843 89
all 8844
imp 8845 89
+ 2764 127
= 690 8847
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
imp 8846 8852
imp 8853 89
imp 8854 89
imp 8842 8855
imp 8856 89
imp 8857 89
imp 8830 8858
imp 8859 89
imp 8860 89
imp 6967 8861
imp 8862 89
imp 8863 89
imp 8818 8864
imp 8865 89
imp 8866 89
all 8867
imp 8868 89
spec 8762 127 3885
= 562 757
imp 8871 89
all 8872
imp 8873 89
= 665 8550
imp 8875 89
all 8876
imp 8877 89
+ 8555 112
= 995 8879
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
imp 8878 8884
imp 8885 89
= 169 8565
imp 8887 89
all 8888
imp 8889 89
+ 8570 17
= 937 8891
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
imp 8890 8896
imp 8897 89
* 561 1018
s 8899
= 7 8900
imp 8901 89
all 8902
imp 8903 89
* 1 8900
+ 8905 5
= 974 8906
imp 8907 89
all 8908
imp 8909 89
imp 8910 89
imp 8904 8911
imp 8912 89
= 767 921
imp 8914 89
all 8915
imp 8916 89
+ 926 690
= 785 8918
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
imp 8917 8923
imp 8924 89
= 562 960
imp 8926 89
all 8927
imp 8928 89
+ 965 127
= 738 8930
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
imp 8929 8935
imp 8936 89
= 665 997
imp 8938 89
all 8939
imp 8940 89
+ 1003 112
= 1002 8942
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
imp 8941 8947
imp 8948 89
= 818 8628
imp 8950 89
all 8951
imp 8952 89
+ 8633 364
= 785 8954
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
imp 8953 8959
imp 8960 89
= 665 8643
imp 8962 89
all 8963
imp 8964 89
+ 8648 112
= 738 8966
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
imp 8965 8971
imp 8972 89
= 850 8139
imp 8974 89
all 8975
imp 8976 89
+ 8144 512
= 1002 8978
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
imp 8977 8983
imp 8984 89
imp 8985 89
imp 8973 8986
imp 8987 89
imp 8988 89
imp 8961 8989
imp 8990 89
imp 8991 89
imp 8949 8992
imp 8993 89
imp 8994 89
imp 8937 8995
imp 8996 89
imp 8997 89
imp 8925 8998
imp 8999 89
imp 9000 89
imp 765 9001
imp 9002 89
imp 9003 89
imp 761 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
imp 756 9015
imp 755 9016
all 9017
all 9018
imp 9019 89
imp 754 9020
imp 9021 89
imp 9022 89
imp 745 9023
imp 9024 89
imp 9025 89
imp 741 9026
imp 9027 89
imp 9028 89
imp 735 9029
imp 9030 89
imp 8913 9031
imp 8898 9032
imp 8886 9033
imp 8874 9034
all 9035
all 9036
all 9037
all 9038
imp 7133 89
imp 7121 9040
imp 9041 89
imp 9042 89
imp 7109 9043
imp 9044 89
imp 9045 89
imp 511 9046
imp 9047 89
imp 9048 89
imp 9039 9049
imp 9050 89
spec 8867 5 3885
mp 9039 3885 3885
= 665 364
imp 9054 89
all 9055
imp 9056 89
+ 364 1
= 9058 5
imp 9059 89
all 9060
imp 9061 89
= 665 5
imp 9063 89
all 9064
imp 9065 89
imp 9062 9066
imp 9057 9067
= 562 17
imp 9069 89
all 9070
imp 9071 89
= 562 5
imp 9073 89
all 9074
imp 9075 89
imp 108 9076
imp 9072 9077
all 9078
spec 125 6 3885
spec 9079 112 9080
spec 9068 127 9081
mp 2365 9082 3885
= 128 561
imp 9084 89
all 9085
imp 9086 89
= 9058 563
imp 9088 89
all 9089
imp 9090 89
= 818 5
imp 9092 89
all 9093
imp 9094 89
imp 9095 9062
imp 9091 9096
+ 512 1
= 9098 17
imp 9099 89
all 9100
imp 9101 89
= 9098 5
imp 9103 89
all 9104
imp 9105 89
imp 108 9106
imp 9102 9107
all 9108
spec 125 112 3885
spec 9109 283 9110
spec 9097 127 9111
spec 102 112 3885
mp 9087 9112 9113
mp 2312 9114 3885
mp 915 9083 9115
mp 511 3885 9116
mp 7109 3885 3885
mp 7121 3885 3885
mp 7133 9119 3885
intro 9120
mp 9042 9118 9121
intro 9122
mp 9045 9117 9123
intro 9124
mp 9048 9053 9125
intro 9126
mp 9051 9052 9127
intro 9128
mp 8869 8870 9129
intro 9130
mp 8764 8765 9131
intro 9132
mp 8535 8536 9133
intro 9134
mp 8399 8400 9135
intro 9136
mp 8198 8199 9137
intro 9138
mp 8062 8063 9139
intro 9140
mp 7928 7929 9141
intro 9142
mp 7779 3885 9143
= 738 7393
imp 9145 89
all 9146
imp 9147 89
imp 9148 89
imp 7392 9149
imp 9150 89
imp 3243 7413
imp 9152 89
imp 9153 89
imp 9151 9154
imp 9155 89
imp 9156 89
imp 379 9157
imp 9158 89
imp 9159 89
imp 7889 9160
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
imp 9165 89
all 9166
imp 9167 89
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
imp 9177 89
all 9178
imp 9179 89
imp 9180 89
all 9181
imp 9182 89
spec 7812 1018 3885
= 6876 1087
imp 9185 89
all 9186
imp 9187 89
+ 1092 785
= 958 9189
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
imp 9188 9194
imp 9195 89
imp 9196 6904
imp 9197 89
imp 9198 89
imp 379 9199
imp 9200 89
imp 9201 89
imp 8024 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
all 9220
imp 9221 89
spec 9181 757 3885
= 6742 8139
imp 9224 89
all 9225
imp 9226 89
+ 8144 808
= 1002 9228
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
imp 9227 9233
imp 9234 89
= 767 2774
imp 9236 89
all 9237
imp 9238 89
+ 2779 690
= 944 9240
imp 9241 89
all 9242
imp 9243 89
imp 9244 89
imp 9239 9245
imp 9246 89
imp 9247 6767
imp 9248 89
imp 9249 89
imp 9235 9250
imp 9251 89
imp 9252 89
imp 379 9253
imp 9254 89
imp 9255 89
imp 8137 9256
imp 9257 89
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
all 9271
imp 9272 89
spec 9220 690 3885
= 6597 1102
imp 9275 89
all 9276
imp 9277 89
+ 1107 738
= 995 9279
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
imp 9278 9284
imp 9285 89
= 2002 1117
imp 9287 89
all 9288
imp 9289 89
+ 1122 519
= 937 9291
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
imp 9290 9296
imp 9297 89
imp 9298 6622
imp 9299 89
imp 9300 89
imp 9286 9301
imp 9302 89
imp 9303 89
imp 379 9304
imp 9305 89
imp 9306 89
imp 8339 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
spec 9271 519 3885
= 5957 8477
imp 9323 89
all 9324
imp 9325 89
+ 8482 958
= 944 9327
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
imp 9326 9332
imp 9333 89
= 850 7245
imp 9335 89
all 9336
imp 9337 89
+ 7250 512
= 981 9339
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
imp 9338 9344
imp 9345 89
= 1018 6469
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
imp 6468 9351
imp 9352 89
imp 9353 89
imp 9346 9354
imp 9355 89
imp 9356 89
imp 9334 9357
imp 9358 89
imp 9359 89
imp 379 9360
imp 9361 89
imp 9362 89
imp 8475 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
spec 9319 512 3885
= 5558 1117
imp 9376 89
all 9377
imp 9378 89
+ 1122 1002
= 937 9380
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
imp 9379 9385
imp 9386 89
= 818 1890
imp 9388 89
all 9389
imp 9390 89
+ 1895 364
= 974 9392
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
imp 9391 9397
imp 9398 89
imp 9399 7046
imp 9400 89
imp 9401 89
imp 9387 9402
imp 9403 89
imp 9404 89
imp 379 9405
imp 9406 89
imp 9407 89
imp 8710 9408
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
all 9414
imp 9415 89
spec 9372 364 3885
= 562 7260
imp 9418 89
all 9419
imp 9420 89
+ 7265 127
= 1018 9422
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
imp 9421 9427
imp 9428 89
imp 9429 7274
imp 9430 89
imp 9431 89
imp 7258 9432
imp 9433 89
imp 9434 89
imp 6967 9435
imp 9436 89
imp 9437 89
imp 8818 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
spec 9414 127 3885
imp 7207 7179
imp 9445 89
imp 9446 89
imp 9039 9447
imp 9448 89
spec 9441 1 3885
imp 9062 186
imp 511 9451
imp 108 9066
imp 2113 9453
all 9454
spec 125 193 3885
spec 9455 112 9456
spec 9452 127 9457
mp 7097 9458 3885
mp 915 9459 9115
mp 7207 3885 9460
mp 7145 3885 3885
mp 7157 3885 3885
mp 7172 9463 3885
intro 9464
mp 7175 9462 9465
intro 9466
mp 7178 9461 9467
intro 9468
mp 9446 9053 9469
intro 9470
mp 9449 9450 9471
intro 9472
mp 9443 9444 9473
intro 9474
mp 9416 9417 9475
intro 9476
mp 9374 9375 9477
intro 9478
mp 9321 9322 9479
intro 9480
mp 9273 9274 9481
intro 9482
mp 9222 9223 9483
intro 9484
mp 9183 9184 9485
intro 9486
mp 7814 9144 9487
intro 9488
mp 7817 7818 9489
intro 9490
intro 9491
mp 7172 3885 3885
intro 9493
intro 9494
mp 7174 3885 9495
intro 9496
dne 9497
mp 7172 9492 9498
intro 9499
intro 9463
intro 9501
mp 7174 3885 9502
intro 9503
dne 9504
mp 7157 9500 9505
intro 9506
mp 7175 3885 3885
intro 9508
intro 9509
mp 7177 3885 9510
intro 9511
dne 9512
mp 7175 9507 9513
intro 9514
intro 9462
intro 9516
mp 7177 3885 9517
intro 9518
dne 9519
mp 7145 9515 9520
intro 9521
mp 7178 3885 3885
intro 9523
intro 9524
mp 7180 3885 9525
intro 9526
dne 9527
mp 7178 9522 9528
intro 9529
mp 7133 3885 3885
intro 9531
intro 9532
mp 7180 3885 9533
intro 9534
dne 9535
mp 7133 9530 9536
intro 9537
mp 7181 3885 3885
intro 9539
intro 9540
mp 7183 3885 9541
intro 9542
dne 9543
mp 7181 9538 9544
intro 9545
intro 9119
intro 9547
mp 7183 3885 9548
intro 9549
dne 9550
mp 7121 9546 9551
intro 9552
mp 7184 3885 3885
intro 9554
intro 9555
mp 7186 3885 9556
intro 9557
dne 9558
mp 7184 9553 9559
intro 9560
intro 9118
intro 9562
mp 7186 3885 9563
intro 9564
dne 9565
mp 7109 9561 9566
intro 9567
mp 7187 3885 3885
intro 9569
intro 9570
mp 7189 3885 9571
intro 9572
dne 9573
mp 7187 9568 9574
intro 9575
mp 7097 3885 3885
intro 9577
intro 9578
mp 7189 3885 9579
intro 9580
dne 9581
mp 7097 9576 9582
intro 9583
mp 7190 3885 3885
intro 9585
intro 9586
mp 7192 3885 9587
intro 9588
dne 9589
mp 7190 9584 9590
intro 9591
mp 2365 3885 3885
intro 9593
intro 9594
mp 7192 3885 9595
intro 9596
dne 9597
mp 2365 9592 9598
intro 9599
mp 7193 9600 3885
mp 7744 3885 9601
intro 9602
gen 9603
mp 7195 3885 9604
intro 9605
dne 9606
mp 7599 3885 9607
intro 9608
gen 9609
mp 7198 3885 9610
intro 9611
dne 9612
mp 7454 3885 9613
intro 9614
gen 9615
mp 7201 7309 9616
intro 9617
dne 9618
intro 9619
refl 1968
law 9621
mp 7093 9620 9622
intro 9623
refl 1970
law 9625
mp 7092 9624 9626
intro 9627
mp 7079 3885 3885
intro 9629
intro 9630
mp 7081 3885 9631
intro 9632
dne 9633
mp 7079 9628 9634
intro 9635
mp 6961 3885 3885
intro 9637
intro 9638
mp 7081 3885 9639
intro 9640
dne 9641
mp 6961 9636 9642
intro 9643
mp 7082 3885 3885
intro 9645
intro 9646
mp 7084 3885 9647
intro 9648
dne 9649
mp 7082 9644 9650
intro 9651
mp 6954 3885 3885
intro 9653
intro 9654
mp 7084 3885 9655
intro 9656
dne 9657
mp 6954 9652 9658
intro 9659
mp 7085 3885 3885
intro 9661
intro 9662
mp 7087 3885 9663
intro 9664
dne 9665
mp 7085 9660 9666
intro 9667
mp 6950 3885 3885
intro 9669
intro 9670
mp 7087 3885 9671
intro 9672
dne 9673
mp 6950 9668 9674
intro 9675
mp 7088 3885 3885
intro 9677
intro 9678
mp 7090 3885 9679
intro 9680
dne 9681
mp 7088 9676 9682
intro 9683
mp 6945 3885 3885
intro 9685
intro 9686
mp 7090 3885 9687
intro 9688
dne 9689
mp 6945 9684 9690
intro 9691
= 3143 6993
imp 9693 89
all 9694
imp 9695 89
+ 6998 3141
= 757 9697
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
imp 9696 9702
imp 9703 89
= 3280 514
imp 9705 89
all 9706
imp 9707 89
+ 520 3156
= 519 9709
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
imp 9708 9714
imp 9715 89
= 364 643
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
imp 641 9721
imp 9722 89
= 3156 0
= 1 3076
imp 9724 9725
= 3156 51
imp 6943 2923
imp 9727 9728
= 3156 742
imp 6943 191
imp 9730 9731
= 747 3141
imp 9733 89
all 9734
imp 9735 89
imp 6943 752
imp 9736 9737
= 3982 6
= 3141 193
= 7 519
imp 9741 89
all 9742
imp 9743 89
= 6405 1547
imp 9745 89
all 9746
imp 9747 89
+ 1552 5956
= 944 9749
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
imp 9748 9754
imp 9755 89
= 562 1509
imp 9757 89
all 9758
imp 9759 89
+ 1514 127
= 981 9761
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
imp 9760 9766
imp 9767 89
= 665 1528
imp 9769 89
all 9770
imp 9771 89
+ 1533 112
= 1018 9773
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
imp 9772 9778
imp 9779 89
= 818 8477
imp 9781 89
all 9782
imp 9783 89
+ 8482 364
= 944 9785
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
imp 9784 9790
imp 9791 89
= 665 7245
imp 9793 89
all 9794
imp 9795 89
+ 7250 112
= 981 9797
imp 9798 89
all 9799
imp 9800 89
imp 9801 89
imp 9796 9802
imp 9803 89
= 850 7260
imp 9805 89
all 9806
imp 9807 89
+ 7265 512
= 1018 9809
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
imp 9808 9814
imp 9815 89
imp 9816 89
imp 9804 9817
imp 9818 89
imp 9819 89
imp 9792 9820
imp 9821 89
imp 9822 89
imp 9780 9823
imp 9824 89
imp 9825 89
imp 9768 9826
imp 9827 89
imp 9828 89
imp 9756 9829
imp 9830 89
imp 9831 89
imp 9744 9832
imp 9833 89
imp 9834 89
imp 919 9835
imp 9836 89
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
all 9844
imp 9845 89
imp 9740 9846
imp 9739 9847
all 9848
all 9849
imp 9850 89
imp 9738 9851
imp 9852 89
imp 9853 89
imp 9732 9854
imp 9855 89
imp 9856 89
imp 9729 9857
imp 9858 89
imp 9859 89
imp 9726 9860
imp 9861 89
imp 9723 9862
imp 9716 9863
imp 9704 9864
imp 2409 9865
= 665 127
imp 9867 89
all 9868
imp 9869 89
* 283 757
s 9871
= 3984 9872
imp 9873 89
all 9874
imp 9875 89
* 1 9872
+ 9877 3982
= 1018 9878
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
imp 9876 9883
imp 9884 89
* 283 519
s 9886
= 169 9887
imp 9888 89
all 9889
imp 9890 89
* 1 9887
+ 9892 17
= 690 9893
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
imp 9891 9898
imp 9899 89
= 7 384
imp 9901 89
all 9902
imp 9903 89
* 1 384
+ 9905 5
= 512 9906
imp 9907 89
all 9908
imp 9909 89
imp 9910 89
imp 9904 9911
imp 9912 89
= 3141 0
imp 9914 734
= 3141 51
imp 9916 2743
= 3141 742
imp 9918 744
= 747 3982
imp 9920 89
all 9921
imp 9922 89
imp 9923 753
= 1950 6
= 7 690
imp 9926 89
all 9927
imp 9928 89
= 6537 1057
imp 9930 89
all 9931
imp 9932 89
+ 1062 6535
= 995 9934
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
imp 9933 9939
imp 9940 89
imp 9941 1916
imp 9942 89
imp 9943 89
imp 9929 9944
imp 9945 89
imp 9946 89
imp 2061 9947
imp 9948 89
imp 9949 89
all 9950
imp 9951 89
imp 9952 89
all 9953
imp 9954 89
imp 9955 89
all 9956
imp 9957 89
imp 756 9958
imp 9925 9959
all 9960
all 9961
imp 9962 89
imp 9924 9963
imp 9964 89
imp 9965 89
imp 9919 9966
imp 9967 89
imp 9968 89
imp 9917 9969
imp 9970 89
imp 9971 89
imp 9915 9972
imp 9973 89
imp 9913 9974
imp 9900 9975
imp 9885 9976
imp 9870 9977
all 9978
= 665 8900
imp 9980 89
all 9981
imp 9982 89
+ 8905 112
= 974 9984
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
imp 9983 9989
imp 9990 89
* 561 690
s 9992
= 169 9993
imp 9994 89
all 9995
imp 9996 89
* 1 9993
+ 9998 17
= 757 9999
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
imp 9997 10004
imp 10005 89
* 561 512
s 10007
= 7 10008
imp 10009 89
all 10010
imp 10011 89
* 1 10008
+ 10013 5
= 519 10014
imp 10015 89
all 10016
imp 10017 89
imp 10018 89
imp 10012 10019
imp 10020 89
= 767 997
imp 10022 89
all 10023
imp 10024 89
+ 1003 690
= 1002 10026
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
imp 10025 10031
imp 10032 89
= 562 1547
imp 10034 89
all 10035
imp 10036 89
+ 1552 127
= 944 10038
imp 10039 89
all 10040
imp 10041 89
imp 10042 89
imp 10037 10043
imp 10044 89
= 665 1509
imp 10046 89
all 10047
imp 10048 89
+ 1514 112
= 981 10050
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
imp 10049 10055
imp 10056 89
= 818 8139
imp 10058 89
all 10059
imp 10060 89
+ 8144 364
= 1002 10062
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
imp 10061 10067
imp 10068 89
= 665 8477
imp 10070 89
all 10071
imp 10072 89
+ 8482 112
= 944 10074
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
imp 10073 10079
imp 10080 89
imp 9346 89
imp 10081 10082
imp 10083 89
imp 10084 89
imp 10069 10085
imp 10086 89
imp 10087 89
imp 10057 10088
imp 10089 89
imp 10090 89
imp 10045 10091
imp 10092 89
imp 10093 89
imp 10033 10094
imp 10095 89
imp 10096 89
imp 765 10097
imp 10098 89
imp 10099 89
imp 761 10100
imp 10101 89
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
all 10109
imp 10110 89
imp 756 10111
imp 755 10112
all 10113
all 10114
imp 10115 89
imp 754 10116
imp 10117 89
imp 10118 89
imp 745 10119
imp 10120 89
imp 10121 89
imp 1809 10122
imp 10123 89
imp 10124 89
imp 735 10125
imp 10126 89
imp 10021 10127
imp 10006 10128
imp 9991 10129
imp 2312 10130
all 10131
all 10132
spec 3351 1 3885
spec 10133 1970 10134
spec 9979 1968 10135
spec 9866 690 10136
mp 379 10137 3885
mp 3568 10138 3885
mp 3653 10139 3885
mp 3024 10140 3885
mp 7091 9692 10141
intro 10142
mp 3024 3885 3885
intro 10144
intro 10145
mp 3654 3885 10146
intro 10147
dne 10148
mp 3024 10143 10149
intro 10150
mp 3653 3885 3885
intro 10152
intro 10153
mp 3654 3885 10154
intro 10155
dne 10156
mp 3653 10151 10157
intro 10158
mp 3655 3885 3885
intro 10160
intro 10161
mp 3657 3885 10162
intro 10163
dne 10164
mp 3655 10159 10165
intro 10166
mp 3568 3885 3885
intro 10168
intro 10169
mp 3657 3885 10170
intro 10171
dne 10172
mp 3568 10167 10173
intro 10174
mp 3658 3885 3885
intro 10176
intro 10177
mp 3660 3885 10178
intro 10179
dne 10180
mp 3658 10175 10181
intro 10182
mp 379 3885 3885
intro 10184
intro 10185
mp 3660 3885 10186
intro 10187
dne 10188
mp 379 10183 10189
intro 10190
mp 3661 3885 3885
intro 10192
intro 10193
mp 3663 3885 10194
intro 10195
dne 10196
mp 3661 10191 10197
intro 10198
mp 3352 3885 3885
intro 10200
intro 10201
mp 3663 3885 10202
intro 10203
dne 10204
mp 3352 10199 10205
intro 10206
mp 3664 10207 3885
mp 6942 3885 10208
intro 10209
gen 10210
mp 3666 3885 10211
intro 10212
dne 10213
mp 6808 3885 10214
intro 10215
gen 10216
mp 3669 3885 10217
intro 10218
dne 10219
mp 6663 3885 10220
intro 10221
gen 10222
mp 3672 3885 10223
intro 10224
dne 10225
mp 6518 3885 10226
intro 10227
gen 10228
mp 3675 3885 10229
intro 10230
dne 10231
mp 6403 3885 10232
intro 10233
gen 10234
mp 3678 3885 10235
intro 10236
dne 10237
mp 6349 3885 10238
intro 10239
gen 10240
mp 3681 3885 10241
intro 10242
dne 10243
mp 6308 3885 10244
intro 10245
gen 10246
mp 3684 3885 10247
intro 10248
dne 10249
mp 6270 3885 10250
intro 10251
gen 10252
mp 3687 3885 10253
intro 10254
dne 10255
intro 10256
gen 10257
gen 10258
gen 10259
gen 10260
mp 3769 6269 10261
intro 10262
imp 733 89
imp 736 89
= 2871 112
imp 10266 89
all 10267
= 51 17
imp 10269 89
= 51 1
imp 10271 89
= 2871 5
imp 10273 89
all 10274
imp 10275 89
imp 10272 10276
imp 229 10277
spec 210 51 3885
spec 10278 17 10279
= 0 17
imp 10281 89
= 2 112
imp 10283 89
all 10284
imp 10285 89
= 0 1
imp 10287 89
imp 10288 229
imp 97 10289
spec 210 0 3885
spec 10290 17 10291
spec 97 17 3885
mp 10286 10292 10293
refl 0
law 10295
subst 191 0 17 3885 10296
mp 733 3885 10297
intro 10298
mp 10282 10294 10299
mp 493 10280 10300
refl 51
law 10302
subst 752 51 17 3885 10303
mp 736 3885 10304
intro 10305
mp 10270 10301 10306
= 112 1
imp 2858 3571
imp 10309 89
imp 10310 89
imp 379 10311
imp 10312 89
imp 10313 89
imp 3140 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
all 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
imp 10328 89
all 10329
imp 10330 89
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
all 10338
imp 10339 89
imp 3981 3461
imp 10341 89
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
all 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
imp 10354 89
all 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 10366 752
imp 4157 3461
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
imp 10372 89
all 10373
imp 10374 89
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
all 10388
imp 10389 89
imp 10390 89
all 10391
imp 10392 89
imp 10393 752
all 10394
spec 3490 127 3885
spec 10395 1 10396
spec 10367 5 10397
= 1969 2759
imp 10399 89
all 10400
imp 10401 89
+ 2764 757
= 690 10403
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
imp 10402 10408
imp 10409 89
imp 10410 4811
imp 10411 89
imp 10412 89
imp 379 10413
imp 10414 89
imp 10415 89
imp 3981 10416
imp 10417 89
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
all 10428
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
all 10440
imp 10441 89
s 193
s 10443
s 6
s 10445
= 1 10446
= 10446 193
= 10445 1
+ 51 216
+ 742 5
= 1 10451
= 10451 1
+ 51 51
+ 10454 1
= 10455 10450
+ 51 5
+ 10457 1
+ 51 8
= 10458 10459
all 10460
spec 23 51 3885
spec 10461 51 10462
spec 10456 1 10463
= 10451 13
= 1 10454
= 10454 1
+ 51 0
s 10468
= 10469 193
add0 51
law 10471
refl 10469
law 10473
subst 10470 10468 51 10472 10474
addS 51 0
law 10476
subst 10467 10469 742 10475 10477
refl 10454
law 10479
subst 10466 10454 742 10478 10480
refl 2871
law 10482
subst 10465 742 10454 10481 10483
subst 10453 10455 10450 10464 10484
subst 10452 2871 10450 10485 10483
+ 216 51
+ 10457 51
= 10488 1
+ 1 51
+ 51 10490
+ 5 51
+ 51 10492
= 10493 216
spec 15 1 3885
spec 14 51 10495
refl 10491
law 10497
subst 10494 10490 216 10496 10498
spec 10461 1 10462
spec 10460 51 10500
subst 10489 10491 10450 10499 10501
s 216
= 1 10488
+ 216 0
s 10505
+ 10457 0
s 10507
= 10508 193
add0 216
law 10510
refl 10506
law 10512
subst 10509 10505 216 10511 10513
addS 216 0
law 10515
subst 10489 10506 10503 10514 10516
refl 10487
law 10518
subst 10504 10487 10503 10517 10519
= 10445 193
= 6 1
= 1 10492
= 10492 1
+ 1 0
s 10525
+ 5 0
s 10527
= 10528 193
add0 1
law 10530
refl 10526
law 10532
subst 10529 10525 1 10531 10533
addS 1 0
law 10535
subst 10524 10526 193 10534 10536
refl 10490
law 10538
subst 10523 10490 193 10537 10539
subst 10522 10490 216 10496 10540
refl 10443
law 10542
subst 10521 193 216 10541 10543
subst 10449 10503 10487 10520 10544
subst 10449 10487 10450 10502 10545
subst 10449 10450 2871 10486 10546
subst 10449 2871 112 3885 10547
refl 10444
law 10549
subst 10448 10443 112 10548 10550
subst 10447 10444 283 10551 10550
subst 10442 283 10444 10552 3885
mp 10340 10398 10553
subst 6077 5 51 10554 6205
imp 2858 4811
imp 10556 89
imp 10557 89
imp 379 10558
imp 10559 89
imp 10560 89
imp 3140 10561
imp 10562 89
imp 10563 89
all 10564
imp 10565 89
imp 10566 89
all 10567
imp 10568 89
imp 10569 89
all 10570
imp 10571 89
imp 10572 89
all 10573
imp 10574 89
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
all 10585
imp 10586 89
spec 10367 17 10397
imp 2870 5767
imp 10589 89
imp 10590 89
imp 10410 10591
imp 10592 89
imp 10593 89
imp 379 10594
imp 10595 89
imp 10596 89
imp 3981 10597
imp 10598 89
imp 10599 89
all 10600
imp 10601 89
imp 10602 89
all 10603
imp 10604 89
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
all 10621
imp 10622 89
subst 10623 283 10444 10552 3885
mp 10587 10588 10624
subst 10308 51 5 10555 10625
mp 37 3885 10626
intro 10627
gen 10628
mp 10268 10307 10629
intro 10630
dne 10631
mp 104 3885 10632
intro 10633
imp 3352 3497
imp 10635 89
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
all 10649
imp 10650 89
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
all 10658
imp 10659 89
imp 3140 3497
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
all 10669
imp 10670 89
imp 10671 89
all 10672
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
all 10684
imp 10685 89
imp 10686 191
spec 3525 112 3885
spec 10687 1 10688
imp 10410 3571
imp 10690 89
imp 10691 89
imp 379 10692
imp 10693 89
imp 10694 89
imp 3140 10695
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
all 10701
imp 10702 89
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
= 1 742
= 742 193
= 1 112
refl 17
law 10725
subst 10724 17 51 3885 10726
refl 742
law 10728
subst 10723 51 17 10727 10729
subst 10722 742 168 10730 10729
subst 10721 168 742 10731 3885
mp 10660 10689 10732
subst 3553 1 0 10733 4756
imp 2950 3571
imp 10735 89
imp 10736 89
imp 379 10737
imp 10738 89
imp 10739 89
imp 3352 10740
imp 10741 89
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
all 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
imp 10760 89
all 10761
imp 10762 89
imp 10763 89
all 10764
imp 10765 89
spec 10687 5 10688
imp 3140 10416
imp 10768 89
imp 10769 89
all 10770
imp 10771 89
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
all 10779
imp 10780 89
imp 10781 89
all 10782
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
all 10791
imp 10792 89
subst 10793 168 742 10731 3885
mp 10766 10767 10794
subst 4685 0 1 10734 10795
mp 104 3885 10796
intro 10797
mp 10265 10634 10798
intro 10799
dne 10800
mp 104 3885 10801
intro 10802
imp 3352 3034
imp 10804 89
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
all 10809
imp 10810 89
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
all 10818
imp 10819 89
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
imp 3140 3034
imp 10830 89
imp 10831 89
all 10832
imp 10833 89
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
all 10838
imp 10839 89
imp 10840 89
all 10841
imp 10842 89
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
= 1 127
imp 10855 10856
spec 3555 112 3885
spec 10857 1 10858
= 51 193
subst 10724 17 0 3885 10726
subst 10860 0 17 10861 10303
subst 752 51 168 10862 10303
subst 10721 168 51 10863 3885
mp 10829 10859 10864
subst 3553 1 112 10865 4756
imp 3012 3571
imp 10867 89
imp 10868 89
imp 379 10869
imp 10870 89
imp 10871 89
imp 3352 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
all 10887
imp 10888 89
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
imp 10895 89
all 10896
imp 10897 89
spec 10857 5 10858
subst 10793 168 51 10863 3885
mp 10898 10899 10900
subst 4685 112 1 10866 10901
mp 104 3885 10902
intro 10903
mp 10264 10803 10904
intro 10905
dne 10906
intro 10907
intro 10908
gen 10909
gen 10910
gen 10911
gen 10912
mp 3641 10263 10913
intro 10914
= 5 17
= 17 112
= 112 127
= 127 364
= 364 512
= 512 519
= 519 690
= 690 757
= 51 0
imp 10924 6959
= 51 51
= 0 0
imp 10927 10923
imp 10926 10928
= 51 742
imp 10927 6952
imp 10930 10931
= 747 51
imp 10933 89
all 10934
imp 10935 89
imp 10927 6959
imp 10936 10937
= 51 6
= 0 193
= 2871 1072
imp 10941 89
all 10942
imp 10943 89
+ 1077 51
= 937 10945
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
imp 10944 10950
imp 10951 89
imp 10952 7058
imp 10953 89
imp 10954 89
imp 6967 10955
imp 10956 89
imp 10957 89
imp 683 10958
imp 10959 89
imp 10960 89
all 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
imp 10940 10969
imp 10939 10970
all 10971
all 10972
imp 10973 89
imp 10938 10974
imp 10975 89
imp 10976 89
imp 10932 10977
imp 10978 89
imp 10979 89
imp 10929 10980
imp 10981 89
imp 10982 89
imp 10925 10983
imp 10984 89
mp 10926 3885 10303
mp 10927 10986 10296
intro 10987
mp 10973 3885 3885
intro 10989
intro 10990
mp 10975 3885 10991
intro 10992
dne 10993
mp 10973 10988 10994
intro 10995
mp 10938 3885 3885
intro 10997
intro 10998
mp 10975 3885 10999
intro 11000
dne 11001
mp 10938 10996 11002
intro 11003
mp 10976 3885 3885
intro 11005
intro 11006
mp 10978 3885 11007
intro 11008
dne 11009
mp 10976 11004 11010
intro 11011
mp 10932 3885 3885
intro 11013
intro 11014
mp 10978 3885 11015
intro 11016
dne 11017
mp 10932 11012 11018
intro 11019
mp 10979 3885 3885
intro 11021
intro 11022
mp 10981 3885 11023
intro 11024
dne 11025
mp 10979 11020 11026
intro 11027
mp 10929 3885 3885
intro 11029
intro 11030
mp 10981 3885 11031
intro 11032
dne 11033
mp 10929 11028 11034
intro 11035
mp 10982 3885 3885
intro 11037
intro 11038
mp 10984 3885 11039
intro 11040
dne 11041
mp 10982 11036 11042
intro 11043
mp 10925 3885 3885
intro 11045
intro 11046
mp 10984 3885 11047
intro 11048
dne 11049
mp 10925 11044 11050
intro 11051
= 2871 6993
imp 11053 89
all 11054
imp 11055 89
+ 6998 51
= 757 11057
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
imp 11056 11062
imp 11063 89
= 216 514
imp 11065 89
all 11066
imp 11067 89
+ 520 0
= 519 11069
imp 11070 89
all 11071
imp 11072 89
imp 11073 89
imp 11068 11074
imp 11075 89
imp 10924 752
imp 10927 1823
imp 10926 11078
imp 10927 191
imp 10930 11080
imp 10927 752
imp 10936 11082
= 2871 1547
imp 11084 89
all 11085
imp 11086 89
+ 1552 51
= 944 11088
imp 11089 89
all 11090
imp 11091 89
imp 11092 89
imp 11087 11093
imp 11094 89
imp 11095 9829
imp 11096 89
imp 11097 89
imp 9744 11098
imp 11099 89
imp 11100 89
imp 919 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
imp 10940 11112
imp 10939 11113
all 11114
all 11115
imp 11116 89
imp 11083 11117
imp 11118 89
imp 11119 89
imp 11081 11120
imp 11121 89
imp 11122 89
imp 11079 11123
imp 11124 89
imp 11125 89
imp 11077 11126
imp 11127 89
imp 9723 11128
imp 11076 11129
imp 11064 11130
imp 2409 11131
= 2871 9872
imp 11133 89
all 11134
imp 11135 89
+ 9877 51
= 1018 11137
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
imp 11136 11142
imp 11143 89
imp 10924 734
= 1 974
imp 737 11146
imp 10926 11147
imp 10930 744
imp 10936 753
= 2871 1057
imp 11151 89
all 11152
imp 11153 89
+ 1062 51
= 995 11155
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
imp 11154 11160
imp 11161 89
imp 11162 1916
imp 11163 89
imp 11164 89
imp 9929 11165
imp 11166 89
imp 11167 89
imp 2061 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 756 11179
imp 10939 11180
all 11181
all 11182
imp 11183 89
imp 11150 11184
imp 11185 89
imp 11186 89
imp 11149 11187
imp 11188 89
imp 11189 89
imp 11148 11190
imp 11191 89
imp 11192 89
imp 11145 11193
imp 11194 89
imp 9913 11195
imp 9900 11196
imp 11144 11197
imp 9870 11198
all 11199
imp 2925 10122
imp 11201 89
imp 11202 89
imp 735 11203
imp 11204 89
imp 10021 11205
imp 10006 11206
imp 9991 11207
imp 2312 11208
all 11209
all 11210
spec 2756 1 3885
spec 11211 51 11212
spec 11200 0 11213
spec 11132 690 11214
mp 379 11215 3885
mp 3012 11216 3885
mp 2870 11217 3885
mp 3024 11218 3885
mp 10985 11052 11219
intro 11220
mp 3026 3885 10146
intro 11222
dne 11223
mp 3024 11221 11224
intro 11225
mp 2870 3885 3885
intro 11227
intro 11228
mp 3026 3885 11229
intro 11230
dne 11231
mp 2870 11226 11232
intro 11233
mp 3027 3885 3885
intro 11235
intro 11236
mp 3029 3885 11237
intro 11238
dne 11239
mp 3027 11234 11240
intro 11241
mp 3012 3885 3885
intro 11243
intro 11244
mp 3029 3885 11245
intro 11246
dne 11247
mp 3012 11242 11248
intro 11249
mp 3030 3885 3885
intro 11251
intro 11252
mp 3032 3885 11253
intro 11254
dne 11255
mp 3030 11250 11256
intro 11257
mp 3032 3885 10186
intro 11259
dne 11260
mp 379 11258 11261
intro 11262
mp 3033 3885 3885
intro 11264
intro 11265
mp 3527 3885 11266
intro 11267
dne 11268
mp 3033 11263 11269
intro 11270
mp 2757 3885 3885
intro 11272
intro 11273
mp 3527 3885 11274
intro 11275
dne 11276
mp 2757 11271 11277
intro 11278
mp 3528 11279 3885
mp 10923 3885 11280
intro 11281
gen 11282
mp 3530 3885 11283
intro 11284
dne 11285
mp 10922 3885 11286
intro 11287
gen 11288
mp 3533 3885 11289
intro 11290
dne 11291
mp 10921 3885 11292
intro 11293
gen 11294
mp 3536 3885 11295
intro 11296
dne 11297
mp 10920 3885 11298
intro 11299
gen 11300
mp 3539 3885 11301
intro 11302
dne 11303
mp 10919 3885 11304
intro 11305
gen 11306
mp 3542 3885 11307
intro 11308
dne 11309
mp 10918 3885 11310
intro 11311
gen 11312
mp 3545 3885 11313
intro 11314
dne 11315
mp 10917 3885 11316
intro 11317
gen 11318
mp 3548 3885 11319
intro 11320
dne 11321
mp 10916 3885 11322
intro 11323
gen 11324
mp 3551 3885 11325
intro 11326
dne 11327
intro 11328
gen 11329
gen 11330
mp 3556 10915 11331
intro 11332
= 112 0
= 127 0
= 364 0
= 512 0
= 519 0
= 742 0
imp 11339 6959
= 742 51
imp 11341 10928
= 742 742
imp 11343 10931
= 747 742
imp 11345 89
all 11346
imp 11347 89
imp 11348 10937
= 742 6
= 747 1072
imp 11351 89
all 11352
imp 11353 89
+ 1077 742
= 937 11355
imp 11356 89
all 11357
imp 11358 89
imp 11359 89
imp 11354 11360
imp 11361 89
imp 11362 7058
imp 11363 89
imp 11364 89
imp 6967 11365
imp 11366 89
imp 11367 89
imp 683 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
imp 10940 11379
imp 11350 11380
all 11381
all 11382
imp 11383 89
imp 11349 11384
imp 11385 89
imp 11386 89
imp 11344 11387
imp 11388 89
imp 11389 89
imp 11342 11390
imp 11391 89
imp 11392 89
imp 11340 11393
imp 11394 89
mp 11343 3885 10729
mp 10927 11396 10296
intro 11397
mp 11383 3885 3885
intro 11399
intro 11400
mp 11385 3885 11401
intro 11402
dne 11403
mp 11383 11398 11404
intro 11405
mp 11349 3885 3885
intro 11407
intro 11408
mp 11385 3885 11409
intro 11410
dne 11411
mp 11349 11406 11412
intro 11413
mp 11386 3885 3885
intro 11415
intro 11416
mp 11388 3885 11417
intro 11418
dne 11419
mp 11386 11414 11420
intro 11421
mp 11344 3885 3885
intro 11423
intro 11424
mp 11388 3885 11425
intro 11426
dne 11427
mp 11344 11422 11428
intro 11429
mp 11389 3885 3885
intro 11431
intro 11432
mp 11391 3885 11433
intro 11434
dne 11435
mp 11389 11430 11436
intro 11437
mp 11342 3885 3885
intro 11439
intro 11440
mp 11391 3885 11441
intro 11442
dne 11443
mp 11342 11438 11444
intro 11445
mp 11392 3885 3885
intro 11447
intro 11448
mp 11394 3885 11449
intro 11450
dne 11451
mp 11392 11446 11452
intro 11453
mp 11340 3885 3885
intro 11455
intro 11456
mp 11394 3885 11457
intro 11458
dne 11459
mp 11340 11454 11460
intro 11461
= 747 6993
imp 11463 89
all 11464
imp 11465 89
+ 6998 742
= 757 11467
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
imp 11466 11472
imp 11473 89
imp 11339 752
imp 11341 11078
imp 11343 11080
imp 11348 11082
= 747 1547
imp 11479 89
all 11480
imp 11481 89
+ 1552 742
= 944 11483
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
imp 11482 11488
imp 11489 89
imp 11490 9829
imp 11491 89
imp 11492 89
imp 9744 11493
imp 11494 89
imp 11495 89
imp 919 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
imp 11504 89
all 11505
imp 11506 89
imp 10940 11507
imp 11350 11508
all 11509
all 11510
imp 11511 89
imp 11478 11512
imp 11513 89
imp 11514 89
imp 11477 11515
imp 11516 89
imp 11517 89
imp 11476 11518
imp 11519 89
imp 11520 89
imp 11475 11521
imp 11522 89
imp 9723 11523
imp 11076 11524
imp 11474 11525
imp 2409 11526
= 747 9872
imp 11528 89
all 11529
imp 11530 89
+ 9877 742
= 1018 11532
imp 11533 89
all 11534
imp 11535 89
imp 11536 89
imp 11531 11537
imp 11538 89
imp 11339 734
imp 11341 11147
imp 11343 744
imp 11348 753
= 747 1057
imp 11544 89
all 11545
imp 11546 89
+ 1062 742
= 995 11548
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
imp 11547 11553
imp 11554 89
imp 11555 1916
imp 11556 89
imp 11557 89
imp 9929 11558
imp 11559 89
imp 11560 89
imp 2061 11561
imp 11562 89
imp 11563 89
all 11564
imp 11565 89
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
all 11570
imp 11571 89
imp 756 11572
imp 11350 11573
all 11574
all 11575
imp 11576 89
imp 11543 11577
imp 11578 89
imp 11579 89
imp 11542 11580
imp 11581 89
imp 11582 89
imp 11541 11583
imp 11584 89
imp 11585 89
imp 11540 11586
imp 11587 89
imp 9913 11588
imp 9900 11589
imp 11539 11590
imp 9870 11591
all 11592
spec 11211 742 11212
spec 11593 0 11594
spec 11527 690 11595
mp 379 11596 3885
mp 2950 11597 3885
mp 2870 11598 3885
mp 3024 11599 3885
mp 11395 11462 11600
intro 11601
mp 3024 11602 11224
intro 11603
mp 2870 11604 11232
intro 11605
mp 3492 3885 11237
intro 11607
dne 11608
mp 3027 11606 11609
intro 11610
mp 2950 3885 3885
intro 11612
intro 11613
mp 3492 3885 11614
intro 11615
dne 11616
mp 2950 11611 11617
intro 11618
mp 3493 3885 3885
intro 11620
intro 11621
mp 3495 3885 11622
intro 11623
dne 11624
mp 3493 11619 11625
intro 11626
mp 3495 3885 10186
intro 11628
dne 11629
mp 379 11627 11630
intro 11631
mp 3496 3885 3885
intro 11633
intro 11634
mp 3498 3885 11635
intro 11636
dne 11637
mp 3496 11632 11638
intro 11639
mp 3498 3885 11274
intro 11641
dne 11642
mp 2757 11640 11643
intro 11644
mp 3499 11645 3885
mp 6952 3885 11646
intro 11647
gen 11648
mp 3501 3885 11649
intro 11650
dne 11651
mp 11338 3885 11652
intro 11653
gen 11654
mp 3504 3885 11655
intro 11656
dne 11657
mp 11337 3885 11658
intro 11659
gen 11660
mp 3507 3885 11661
intro 11662
dne 11663
mp 11336 3885 11664
intro 11665
gen 11666
mp 3510 3885 11667
intro 11668
dne 11669
mp 11335 3885 11670
intro 11671
gen 11672
mp 3513 3885 11673
intro 11674
dne 11675
mp 11334 3885 11676
intro 11677
gen 11678
mp 3516 3885 11679
intro 11680
dne 11681
mp 733 3885 11682
intro 11683
gen 11684
mp 3519 3885 11685
intro 11686
dne 11687
mp 737 3885 11688
intro 11689
gen 11690
mp 3522 3885 11691
intro 11692
dne 11693
intro 11694
gen 11695
gen 11696
mp 3526 11333 11697
intro 11698
= 5 51
= 112 51
= 127 51
= 364 51
= 512 51
= 519 51
= 2844 0
imp 11706 6959
= 2844 51
= 690 1018
imp 10927 11709
imp 11708 11710
= 2844 742
imp 11712 10931
= 747 3441
imp 11714 89
all 11715
imp 11716 89
imp 11717 10937
s 3279
= 11719 6
s 4333
s 11721
+ 11722 1
= 11723 1072
imp 11724 89
all 11725
imp 11726 89
+ 1077 11721
= 937 11728
imp 11729 89
all 11730
imp 11731 89
imp 11732 89
imp 11727 11733
imp 11734 89
imp 11735 7058
imp 11736 89
imp 11737 89
imp 6967 11738
imp 11739 89
imp 11740 89
imp 683 11741
imp 11742 89
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
all 11750
imp 11751 89
imp 10940 11752
imp 11720 11753
all 11754
all 11755
imp 11756 89
imp 11718 11757
imp 11758 89
imp 11759 89
imp 11713 11760
imp 11761 89
imp 11762 89
imp 11711 11763
imp 11764 89
imp 11765 89
imp 11707 11766
imp 11767 89
+ 746 757
= 11769 2844
spec 11715 757 3885
+ 746 1018
= 11772 1
+ 51 757
+ 51 11774
+ 51 11775
= 1 3441
= 3441 1
+ 11775 51
+ 51 1018
+ 51 11780
+ 11781 51
= 11782 1
+ 11774 51
+ 51 11784
+ 11780 51
+ 51 11786
= 11787 216
= 11786 1
+ 757 51
+ 51 11790
+ 1018 51
+ 51 11792
= 11793 216
+ 1018 1
+ 1 1018
= 11795 11796
spec 15 757 3885
spec 11797 51 11798
refl 11791
law 11800
subst 11794 11790 11774 11799 11801
+ 11780 1
+ 51 11795
= 11803 11804
spec 10461 757 10462
spec 11805 51 11806
subst 11789 11791 11775 11802 11807
refl 11785
law 11809
subst 11788 11784 11775 11808 11810
+ 11781 1
+ 51 11803
= 11812 11813
spec 10461 11774 10462
spec 11814 51 11815
subst 11783 11785 11776 11811 11816
s 11775
= 1 11782
+ 11775 0
s 11820
+ 11781 0
s 11822
= 11823 193
add0 11775
law 11825
refl 11821
law 11827
subst 11824 11820 11775 11826 11828
addS 11775 0
law 11830
subst 11783 11821 11818 11829 11831
refl 11779
law 11833
subst 11819 11779 11818 11832 11834
= 3441 193
= 3076 1
s 11774
= 1 11786
+ 11774 0
s 11840
+ 11780 0
s 11842
= 11843 193
add0 11774
law 11845
refl 11841
law 11847
subst 11844 11840 11774 11846 11848
addS 11774 0
law 11850
subst 11789 11841 11838 11849 11851
refl 11784
law 11853
subst 11839 11784 11838 11852 11854
= 3076 193
= 1970 1
= 1 11792
= 11792 1
+ 757 0
s 11860
+ 1018 0
s 11862
= 11863 193
add0 757
law 11865
refl 11861
law 11867
subst 11864 11860 757 11866 11868
addS 757 0
law 11870
subst 11859 11861 1968 11869 11871
refl 11790
law 11873
subst 11858 11790 1968 11872 11874
subst 11857 11790 11774 11799 11875
refl 2788
law 11877
subst 11856 1968 11774 11876 11878
subst 11837 11838 11784 11855 11879
subst 11837 11784 11775 11808 11880
refl 2844
law 11882
subst 11836 2788 11775 11881 11883
subst 11778 11818 11779 11835 11884
subst 11778 11779 11776 11817 11885
subst 11777 2844 11776 11886 11883
+ 51 10454
+ 11888 757
+ 11888 1018
= 11890 1
+ 10454 757
+ 51 11892
+ 10454 1018
+ 51 11894
= 11895 216
spec 10456 757 10463
refl 11893
law 11898
subst 11896 11892 11775 11897 11899
+ 11888 1
+ 51 10455
= 11901 11902
spec 10461 10454 10462
spec 11903 757 11904
subst 11891 11893 11776 11900 11905
= 11772 11796
= 746 1
+ 10454 51
spec 10456 51 10463
s 10454
= 1 11909
= 11909 1
+ 10454 0
s 11914
= 11915 193
add0 10454
law 11917
refl 11915
law 11919
subst 11916 11914 10454 11918 11920
addS 10454 0
law 11922
subst 11913 11915 11911 11921 11923
refl 11909
law 11925
subst 11912 11909 11911 11924 11926
= 746 193
refl 746
law 11929
subst 11928 742 10454 10481 11930
subst 11908 11911 11909 11927 11931
subst 11908 11909 11888 11910 11932
refl 11769
law 11934
subst 11907 746 11888 11933 11935
subst 11773 11889 11776 11906 11936
subst 11773 11776 2844 11887 11937
mp 11770 11771 11938
intro 11939
mp 11717 3885 11940
mp 10927 11941 10296
intro 11942
mp 11756 3885 3885
intro 11944
intro 11945
mp 11758 3885 11946
intro 11947
dne 11948
mp 11756 11943 11949
intro 11950
mp 11718 3885 3885
intro 11952
intro 11953
mp 11758 3885 11954
intro 11955
dne 11956
mp 11718 11951 11957
intro 11958
mp 11759 3885 3885
intro 11960
intro 11961
mp 11761 3885 11962
intro 11963
dne 11964
mp 11759 11959 11965
intro 11966
mp 11713 3885 3885
intro 11968
intro 11969
mp 11761 3885 11970
intro 11971
dne 11972
mp 11713 11967 11973
intro 11974
mp 11762 3885 3885
intro 11976
intro 11977
mp 11764 3885 11978
intro 11979
dne 11980
mp 11762 11975 11981
intro 11982
mp 11711 3885 3885
intro 11984
intro 11985
mp 11764 3885 11986
intro 11987
dne 11988
mp 11711 11983 11989
intro 11990
mp 11765 3885 3885
intro 11992
intro 11993
mp 11767 3885 11994
intro 11995
dne 11996
mp 11765 11991 11997
intro 11998
mp 11707 3885 3885
intro 12000
intro 12001
mp 11767 3885 12002
intro 12003
dne 12004
mp 11707 11999 12005
intro 12006
s 11719
+ 12008 1
= 12009 6993
imp 12010 89
all 12011
imp 12012 89
+ 6998 11719
= 757 12014
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
imp 12013 12019
imp 12020 89
= 3441 0
imp 12022 752
= 3441 51
imp 10927 11146
imp 12024 12025
= 3441 742
imp 12027 11080
= 747 11719
imp 12029 89
all 12030
imp 12031 89
imp 12032 11082
s 3142
= 12034 6
s 5512
s 12036
+ 12037 1
= 12038 1547
imp 12039 89
all 12040
imp 12041 89
+ 1552 12036
= 944 12043
imp 12044 89
all 12045
imp 12046 89
imp 12047 89
imp 12042 12048
imp 12049 89
imp 12050 9829
imp 12051 89
imp 12052 89
imp 9744 12053
imp 12054 89
imp 12055 89
imp 919 12056
imp 12057 89
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
imp 12064 89
all 12065
imp 12066 89
imp 10940 12067
imp 12035 12068
all 12069
all 12070
imp 12071 89
imp 12033 12072
imp 12073 89
imp 12074 89
imp 12028 12075
imp 12076 89
imp 12077 89
imp 12026 12078
imp 12079 89
imp 12080 89
imp 12023 12081
imp 12082 89
imp 9723 12083
imp 11076 12084
imp 12021 12085
imp 2409 12086
s 12034
+ 12088 1
= 12089 9872
imp 12090 89
all 12091
imp 12092 89
+ 9877 12034
= 1018 12094
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
imp 12093 12099
imp 12100 89
= 11719 0
imp 12102 734
= 11719 51
imp 12104 2924
= 11719 742
imp 12106 744
= 747 12034
imp 12108 89
all 12109
imp 12110 89
imp 12111 753
s 3983
= 12113 6
s 6404
s 12115
+ 12116 1
= 12117 1057
imp 12118 89
all 12119
imp 12120 89
+ 1062 12115
= 995 12122
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
imp 12121 12127
imp 12128 89
imp 12129 1916
imp 12130 89
imp 12131 89
imp 9929 12132
imp 12133 89
imp 12134 89
imp 2061 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
all 12144
imp 12145 89
imp 756 12146
imp 12114 12147
all 12148
all 12149
imp 12150 89
imp 12112 12151
imp 12152 89
imp 12153 89
imp 12107 12154
imp 12155 89
imp 12156 89
imp 12105 12157
imp 12158 89
imp 12159 89
imp 12103 12160
imp 12161 89
imp 9913 12162
imp 9900 12163
imp 12101 12164
imp 9870 12165
all 12166
imp 2744 10122
imp 12168 89
imp 12169 89
imp 735 12170
imp 12171 89
imp 10021 12172
imp 10006 12173
imp 9991 12174
imp 2312 12175
all 12176
all 12177
spec 3074 1 3885
spec 12178 2844 12179
spec 12167 0 12180
spec 12087 690 12181
mp 379 12182 3885
mp 3455 12183 3885
mp 2870 12184 3885
mp 3024 12185 3885
mp 11768 12007 12186
intro 12187
mp 3024 12188 11224
intro 12189
mp 2870 12190 11232
intro 12191
mp 3456 3885 11237
intro 12193
dne 12194
mp 3027 12192 12195
intro 12196
mp 3455 3885 3885
intro 12198
intro 12199
mp 3456 3885 12200
intro 12201
dne 12202
mp 3455 12197 12203
intro 12204
mp 3457 3885 3885
intro 12206
intro 12207
mp 3459 3885 12208
intro 12209
dne 12210
mp 3457 12205 12211
intro 12212
mp 3459 3885 10186
intro 12214
dne 12215
mp 379 12213 12216
intro 12217
mp 3460 3885 3885
intro 12219
intro 12220
mp 3462 3885 12221
intro 12222
dne 12223
mp 3460 12218 12224
intro 12225
mp 3075 3885 3885
intro 12227
intro 12228
mp 3462 3885 12229
intro 12230
dne 12231
mp 3075 12226 12232
intro 12233
mp 3463 12234 3885
mp 6959 3885 12235
intro 12236
gen 12237
mp 3465 3885 12238
intro 12239
dne 12240
mp 11705 3885 12241
intro 12242
gen 12243
mp 3468 3885 12244
intro 12245
dne 12246
mp 11704 3885 12247
intro 12248
gen 12249
mp 3471 3885 12250
intro 12251
dne 12252
mp 11703 3885 12253
intro 12254
gen 12255
mp 3474 3885 12256
intro 12257
dne 12258
mp 11702 3885 12259
intro 12260
gen 12261
mp 3477 3885 12262
intro 12263
dne 12264
mp 11701 3885 12265
intro 12266
gen 12267
mp 3480 3885 12268
intro 12269
dne 12270
mp 736 3885 12271
intro 12272
gen 12273
mp 3483 3885 12274
intro 12275
dne 12276
mp 11700 3885 12277
intro 12278
gen 12279
mp 3486 3885 12280
intro 12281
dne 12282
intro 12283
gen 12284
gen 12285
gen 12286
mp 3491 11699 12287
intro 12288
= 5 168
= 17 283
= 112 561
= 127 563
= 364 849
= 512 2001
= 519 766
= 690 1968
imp 10927 12297
= 0 51
= 757 0
imp 12300 11709
imp 12299 12301
= 0 742
imp 12300 6952
imp 12303 12304
= 747 0
imp 12306 89
all 12307
imp 12308 89
imp 12300 6959
imp 12309 12310
= 0 6
= 974 193
= 216 1072
imp 12314 89
all 12315
imp 12316 89
+ 1077 0
= 937 12318
imp 12319 89
all 12320
imp 12321 89
imp 12322 89
imp 12317 12323
imp 12324 89
imp 12325 7058
imp 12326 89
imp 12327 89
imp 6967 12328
imp 12329 89
imp 12330 89
imp 683 12331
imp 12332 89
imp 12333 89
all 12334
imp 12335 89
imp 12336 89
all 12337
imp 12338 89
imp 12339 89
all 12340
imp 12341 89
imp 12313 12342
imp 12312 12343
all 12344
all 12345
imp 12346 89
imp 12311 12347
imp 12348 89
imp 12349 89
imp 12305 12350
imp 12351 89
imp 12352 89
imp 12302 12353
imp 12354 89
imp 12355 89
imp 12298 12356
imp 12357 89
mp 10927 3885 10296
intro 12359
mp 12346 3885 3885
intro 12361
intro 12362
mp 12348 3885 12363
intro 12364
dne 12365
mp 12346 12360 12366
intro 12367
mp 12311 3885 3885
intro 12369
intro 12370
mp 12348 3885 12371
intro 12372
dne 12373
mp 12311 12368 12374
intro 12375
mp 12349 3885 3885
intro 12377
intro 12378
mp 12351 3885 12379
intro 12380
dne 12381
mp 12349 12376 12382
intro 12383
mp 12305 3885 3885
intro 12385
intro 12386
mp 12351 3885 12387
intro 12388
dne 12389
mp 12305 12384 12390
intro 12391
mp 12352 3885 3885
intro 12393
intro 12394
mp 12354 3885 12395
intro 12396
dne 12397
mp 12352 12392 12398
intro 12399
mp 12302 3885 3885
intro 12401
intro 12402
mp 12354 3885 12403
intro 12404
dne 12405
mp 12302 12400 12406
intro 12407
mp 12355 3885 3885
intro 12409
intro 12410
mp 12357 3885 12411
intro 12412
dne 12413
mp 12355 12408 12414
intro 12415
mp 12298 3885 3885
intro 12417
intro 12418
mp 12357 3885 12419
intro 12420
dne 12421
mp 12298 12416 12422
intro 12423
= 216 6993
imp 12425 89
all 12426
imp 12427 89
+ 6998 0
= 757 12429
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
imp 12428 12434
imp 12435 89
= 3157 514
imp 12437 89
all 12438
imp 12439 89
+ 520 974
= 519 12441
imp 12442 89
all 12443
imp 12444 89
imp 12445 89
imp 12440 12446
imp 12447 89
= 1 1970
imp 10927 12449
= 1018 0
imp 12451 11146
imp 12299 12452
imp 12451 191
imp 12303 12454
imp 12451 752
imp 12309 12456
= 981 193
= 216 1547
imp 12459 89
all 12460
imp 12461 89
+ 1552 0
= 944 12463
imp 12464 89
all 12465
imp 12466 89
imp 12467 89
imp 12462 12468
imp 12469 89
imp 12470 9829
imp 12471 89
imp 12472 89
imp 9744 12473
imp 12474 89
imp 12475 89
imp 919 12476
imp 12477 89
imp 12478 89
all 12479
imp 12480 89
imp 12481 89
all 12482
imp 12483 89
imp 12484 89
all 12485
imp 12486 89
imp 12458 12487
imp 12312 12488
all 12489
all 12490
imp 12491 89
imp 12457 12492
imp 12493 89
imp 12494 89
imp 12455 12495
imp 12496 89
imp 12497 89
imp 12453 12498
imp 12499 89
imp 12500 89
imp 12450 12501
imp 12502 89
imp 9723 12503
imp 12448 12504
imp 12436 12505
imp 2409 12506
= 216 9872
imp 12508 89
all 12509
imp 12510 89
+ 9877 0
= 1018 12512
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
imp 12511 12517
imp 12518 89
imp 10927 734
imp 12299 2924
imp 12303 744
imp 12309 753
= 216 1057
imp 12524 89
all 12525
imp 12526 89
+ 1062 0
= 995 12528
imp 12529 89
all 12530
imp 12531 89
imp 12532 89
imp 12527 12533
imp 12534 89
imp 12535 1916
imp 12536 89
imp 12537 89
imp 9929 12538
imp 12539 89
imp 12540 89
imp 2061 12541
imp 12542 89
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
all 12550
imp 12551 89
imp 756 12552
imp 12312 12553
all 12554
all 12555
imp 12556 89
imp 12523 12557
imp 12558 89
imp 12559 89
imp 12522 12560
imp 12561 89
imp 12562 89
imp 12521 12563
imp 12564 89
imp 12565 89
imp 12520 12566
imp 12567 89
imp 9913 12568
imp 9900 12569
imp 12519 12570
imp 9870 12571
all 12572
spec 12178 0 12179
spec 12573 757 12574
spec 12507 690 12575
mp 379 12576 3885
mp 2772 12577 3885
mp 3243 12578 3885
mp 3024 12579 3885
mp 12358 12424 12580
intro 12581
mp 3244 3885 10146
intro 12583
dne 12584
mp 3024 12582 12585
intro 12586
mp 3243 3885 3885
intro 12588
intro 12589
mp 3244 3885 12590
intro 12591
dne 12592
mp 3243 12587 12593
intro 12594
mp 3245 3885 3885
intro 12596
intro 12597
mp 3405 3885 12598
intro 12599
dne 12600
mp 3245 12595 12601
intro 12602
mp 2772 3885 3885
intro 12604
intro 12605
mp 3405 3885 12606
intro 12607
dne 12608
mp 2772 12603 12609
intro 12610
mp 3406 3885 3885
intro 12612
intro 12613
mp 3408 3885 12614
intro 12615
dne 12616
mp 3406 12611 12617
intro 12618
mp 3408 3885 10186
intro 12620
dne 12621
mp 379 12619 12622
intro 12623
mp 3409 3885 3885
intro 12625
intro 12626
mp 3411 3885 12627
intro 12628
dne 12629
mp 3409 12624 12630
intro 12631
mp 3411 3885 12229
intro 12633
dne 12634
mp 3075 12632 12635
intro 12636
mp 3412 12637 3885
mp 12297 3885 12638
intro 12639
gen 12640
mp 3414 3885 12641
intro 12642
dne 12643
mp 12296 3885 12644
intro 12645
gen 12646
mp 3417 3885 12647
intro 12648
dne 12649
mp 12295 3885 12650
intro 12651
gen 12652
mp 3420 3885 12653
intro 12654
dne 12655
mp 12294 3885 12656
intro 12657
gen 12658
mp 3423 3885 12659
intro 12660
dne 12661
mp 12293 3885 12662
intro 12663
gen 12664
mp 3426 3885 12665
intro 12666
dne 12667
mp 12292 3885 12668
intro 12669
gen 12670
mp 3429 3885 12671
intro 12672
dne 12673
mp 12291 3885 12674
intro 12675
gen 12676
mp 3432 3885 12677
intro 12678
dne 12679
mp 12290 3885 12680
intro 12681
gen 12682
mp 3435 3885 12683
intro 12684
dne 12685
intro 12686
gen 12687
gen 12688
gen 12689
mp 3440 12289 12690
intro 12691
imp 3568 3246
imp 12693 89
imp 12694 89
imp 379 12695
imp 12696 89
imp 12697 89
imp 3352 12698
imp 12699 89
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
all 12704
imp 12705 89
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
all 12710
imp 12711 89
imp 12712 89
all 12713
imp 12714 89
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
all 12725
imp 12726 89
all 12727
imp 3400 12728
all 12729
imp 3436 89
all 12731
imp 12732 89
all 12733
ind 3400
spec 12731 193 3885
mp 2840 12736 3921
intro 12737
gen 12738
mp 12734 12735 12739
imp 3688 89
all 12741
imp 12742 89
imp 12727 12743
all 12744
ind 12727
imp 3352 3095
imp 12747 89
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
all 12752
imp 12753 89
imp 12754 89
all 12755
imp 12756 89
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
all 12761
imp 12762 89
imp 12763 89
all 12764
imp 12765 89
imp 12766 89
all 12767
imp 12768 89
imp 12769 89
all 12770
imp 12771 89
imp 12772 89
all 12773
imp 12774 89
imp 2057 12775
spec 3126 5 3885
spec 12776 1 12777
mp 2057 12778 3885
mp 3124 12746 12779
imp 3327 89
all 12781
imp 12782 89
imp 3278 89
all 12784
imp 4069 3246
imp 12786 89
imp 12787 89
imp 379 12788
imp 12789 89
imp 12790 89
imp 3981 12791
imp 12792 89
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
all 12803
imp 12804 89
imp 12805 89
all 12806
imp 12807 89
imp 12808 89
all 12809
imp 12810 89
imp 12811 89
all 12812
imp 12813 89
imp 12814 89
all 12815
imp 12816 89
imp 12817 89
all 12818
imp 12819 89
spec 12820 1 3885
imp 4148 89
all 12822
imp 12823 89
spec 12822 1 3885
mp 3327 12825 4568
intro 12826
mp 12824 3885 12827
intro 12828
gen 12829
mp 12785 12821 12830
intro 12831
dne 12832
mp 12783 3885 12833
intro 12834
gen 12835
mp 12726 3885 12836
intro 12837
dne 12838
intro 12839
gen 12840
mp 12745 12780 12841
intro 12842
gen 12843
mp 12730 12740 12844
intro 12845
intro 12846
gen 12847
mp 3404 12692 12848
intro 12849
imp 4275 4021
imp 12851 89
imp 12852 89
imp 4171 12853
imp 12854 89
imp 12855 89
imp 379 12856
imp 12857 89
imp 12858 89
imp 4157 12859
imp 12860 89
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
all 12865
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
imp 12870 89
all 12871
imp 12872 89
imp 12873 89
all 12874
imp 12875 89
imp 12876 89
all 12877
imp 12878 89
imp 12879 89
all 12880
imp 12881 89
imp 12882 89
all 12883
imp 12884 89
= 4159 2774
imp 12886 89
all 12887
imp 12888 89
+ 2779 1950
= 512 12890
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
imp 12889 12895
imp 12896 89
imp 12897 5767
imp 12898 89
imp 12899 89
imp 4346 12900
imp 12901 89
imp 12902 89
imp 379 12903
imp 12904 89
imp 12905 89
imp 4331 12906
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
all 12915
imp 12916 89
imp 12917 89
all 12918
imp 12919 89
imp 12920 89
all 12921
imp 12922 89
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
all 12927
imp 12928 89
imp 12929 89
all 12930
imp 12931 89
= 4334 2774
imp 12933 89
all 12934
imp 12935 89
+ 2779 4332
= 512 12937
imp 12938 89
all 12939
imp 12940 89
imp 12941 89
imp 12936 12942
imp 12943 89
imp 12944 5815
imp 12945 89
imp 12946 89
imp 5525 12947
imp 12948 89
imp 12949 89
imp 379 12950
imp 12951 89
imp 12952 89
imp 4474 12953
imp 12954 89
imp 12955 89
all 12956
imp 12957 89
imp 12958 89
all 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
all 12974
imp 12975 89
imp 12976 89
all 12977
imp 12978 89
= 5513 2774
imp 12980 89
all 12981
imp 12982 89
+ 2779 5511
= 512 12984
imp 12985 89
all 12986
imp 12987 89
imp 12988 89
imp 12983 12989
imp 12990 89
imp 12991 6362
imp 12992 89
imp 12993 89
imp 6417 12994
imp 12995 89
imp 12996 89
imp 379 12997
imp 12998 89
imp 12999 89
imp 5652 13000
imp 13001 89
imp 13002 89
all 13003
imp 13004 89
imp 13005 89
all 13006
imp 13007 89
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
all 13012
imp 13013 89
imp 13014 89
all 13015
imp 13016 89
imp 13017 89
all 13018
imp 13019 89
imp 13020 89
all 13021
imp 13022 89
imp 13023 89
all 13024
imp 13025 89
= 6405 2774
imp 13027 89
all 13028
imp 13029 89
+ 2779 5956
= 512 13031
imp 13032 89
all 13033
imp 13034 89
imp 13035 89
imp 13030 13036
imp 13037 89
imp 13038 6477
imp 13039 89
imp 13040 89
imp 6549 13041
imp 13042 89
imp 13043 89
imp 379 13044
imp 13045 89
imp 13046 89
imp 6534 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
all 13062
imp 13063 89
imp 13064 89
all 13065
imp 13066 89
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
all 13071
imp 13072 89
= 6537 2774
imp 13074 89
all 13075
imp 13076 89
+ 2779 6535
= 512 13078
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
imp 13077 13083
imp 13084 89
imp 13085 6622
imp 13086 89
imp 13087 89
imp 6694 13088
imp 13089 89
imp 13090 89
imp 379 13091
imp 13092 89
imp 13093 89
imp 6679 13094
imp 13095 89
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
all 13100
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
all 13106
imp 13107 89
imp 13108 89
all 13109
imp 13110 89
imp 13111 89
all 13112
imp 13113 89
imp 13114 89
all 13115
imp 13116 89
imp 13117 89
all 13118
imp 13119 89
= 6682 2774
imp 13121 89
all 13122
imp 13123 89
+ 2779 6680
= 512 13125
imp 13126 89
all 13127
imp 13128 89
imp 13129 89
imp 13124 13130
imp 13131 89
imp 13132 6767
imp 13133 89
imp 13134 89
imp 6828 13135
imp 13136 89
imp 13137 89
imp 379 13138
imp 13139 89
imp 13140 89
imp 6813 13141
imp 13142 89
imp 13143 89
all 13144
imp 13145 89
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
all 13150
imp 13151 89
imp 13152 89
all 13153
imp 13154 89
imp 13155 89
all 13156
imp 13157 89
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
imp 13164 89
all 13165
imp 13166 89
imp 6706 6767
imp 13168 89
imp 13169 89
imp 6888 13170
imp 13171 89
imp 13172 89
imp 379 13173
imp 13174 89
imp 13175 89
imp 6813 13176
imp 13177 89
imp 13178 89
all 13179
imp 13180 89
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
all 13188
imp 13189 89
imp 13190 89
all 13191
imp 13192 89
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
imp 13199 89
all 13200
= 6816 2774
imp 13202 89
all 13203
imp 13204 89
+ 2779 6814
= 512 13206
imp 13207 89
all 13208
imp 13209 89
imp 13210 89
imp 13205 13211
imp 13212 89
imp 13213 6901
imp 13214 89
imp 13215 89
imp 7340 13216
imp 13217 89
imp 13218 89
imp 379 13219
imp 13220 89
imp 13221 89
imp 7325 13222
imp 13223 89
imp 13224 89
all 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
all 13231
imp 13232 89
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
all 13237
imp 13238 89
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
all 13246
imp 13247 89
= 7328 2774
imp 13249 89
all 13250
imp 13251 89
+ 2779 7326
= 512 13253
imp 13254 89
all 13255
imp 13256 89
imp 13257 89
imp 13252 13258
imp 13259 89
imp 13260 7413
imp 13261 89
imp 13262 89
imp 7485 13263
imp 13264 89
imp 13265 89
imp 379 13266
imp 13267 89
imp 13268 89
imp 7470 13269
imp 13270 89
imp 13271 89
all 13272
imp 13273 89
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
all 13278
imp 13279 89
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
imp 13286 89
all 13287
imp 13288 89
imp 13289 89
all 13290
imp 13291 89
imp 13292 89
all 13293
imp 13294 89
= 7473 2774
imp 13296 89
all 13297
imp 13298 89
+ 2779 7471
= 512 13300
imp 13301 89
all 13302
imp 13303 89
imp 13304 89
imp 13299 13305
imp 13306 89
imp 13307 7558
imp 13308 89
imp 13309 89
imp 7630 13310
imp 13311 89
imp 13312 89
imp 379 13313
imp 13314 89
imp 13315 89
imp 7615 13316
imp 13317 89
imp 13318 89
all 13319
imp 13320 89
imp 13321 89
all 13322
imp 13323 89
imp 13324 89
all 13325
imp 13326 89
imp 13327 89
all 13328
imp 13329 89
imp 13330 89
all 13331
imp 13332 89
imp 13333 89
all 13334
imp 13335 89
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
all 13340
imp 13341 89
= 1 2167
imp 737 13343
imp 736 13344
imp 13345 2532
imp 13346 89
imp 13347 89
imp 735 13348
imp 13349 89
imp 2507 13350
imp 2495 13351
imp 2483 13352
imp 2121 13353
all 13354
all 13355
all 13356
all 13357
s 1253
s 13359
+ 13360 1
= 13361 2759
imp 13362 89
all 13363
imp 13364 89
+ 2764 13359
= 690 13366
imp 13367 89
all 13368
imp 13369 89
imp 13370 89
imp 13365 13371
imp 13372 89
= 7618 2774
imp 13374 89
all 13375
imp 13376 89
+ 2779 7616
= 512 13378
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
imp 13377 13383
imp 13384 89
imp 13385 7703
imp 13386 89
imp 13387 89
imp 13373 13388
imp 13389 89
imp 13390 89
imp 379 13391
imp 13392 89
imp 13393 89
imp 13358 13394
imp 13395 89
imp 13396 89
all 13397
imp 13398 89
imp 13399 89
all 13400
imp 13401 89
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
all 13418
imp 13419 89
= 1 2174
imp 737 13421
imp 736 13422
imp 13423 2532
imp 13424 89
imp 13425 89
imp 735 13426
imp 13427 89
imp 2507 13428
imp 2495 13429
imp 2483 13430
imp 2121 13431
all 13432
all 13433
all 13434
all 13435
s 1260
s 13437
+ 13438 1
= 13439 2759
imp 13440 89
all 13441
imp 13442 89
+ 2764 13437
= 690 13444
imp 13445 89
all 13446
imp 13447 89
imp 13448 89
imp 13443 13449
imp 13450 89
= 13361 2774
imp 13452 89
all 13453
imp 13454 89
+ 2779 13359
= 512 13456
imp 13457 89
all 13458
imp 13459 89
imp 13460 89
imp 13455 13461
imp 13462 89
= 7533 2791
imp 13464 89
all 13465
imp 13466 89
+ 2796 768
= 127 13468
imp 13469 89
all 13470
imp 13471 89
imp 13472 89
imp 13467 13473
imp 13474 89
imp 13475 89
imp 13463 13476
imp 13477 89
imp 13478 89
imp 13451 13479
imp 13480 89
imp 13481 89
imp 379 13482
imp 13483 89
imp 13484 89
imp 13436 13485
imp 13486 89
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
all 13491
imp 13492 89
imp 13493 89
all 13494
imp 13495 89
imp 13496 89
all 13497
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
all 13506
imp 13507 89
imp 13508 89
all 13509
imp 13510 89
v n30
= 1 13512
imp 737 13513
imp 736 13514
imp 13515 2532
imp 13516 89
imp 13517 89
imp 735 13518
imp 13519 89
imp 2507 13520
imp 2495 13521
imp 2483 13522
imp 2121 13523
all 13524
all 13525
all 13526
all 13527
s 2184
s 13529
+ 13530 1
= 13531 2759
imp 13532 89
all 13533
imp 13534 89
+ 2764 13529
= 690 13536
imp 13537 89
all 13538
imp 13539 89
imp 13540 89
imp 13535 13541
imp 13542 89
= 13439 2774
imp 13544 89
all 13545
imp 13546 89
+ 2779 13437
= 512 13548
imp 13549 89
all 13550
imp 13551 89
imp 13552 89
imp 13547 13553
imp 13554 89
= 7678 2791
imp 13556 89
all 13557
imp 13558 89
+ 2796 775
= 127 13560
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
imp 13559 13565
imp 13566 89
imp 13567 89
imp 13555 13568
imp 13569 89
imp 13570 89
imp 13543 13571
imp 13572 89
imp 13573 89
imp 379 13574
imp 13575 89
imp 13576 89
imp 13528 13577
imp 13578 89
imp 13579 89
all 13580
imp 13581 89
imp 13582 89
all 13583
imp 13584 89
imp 13585 89
all 13586
imp 13587 89
imp 13588 89
all 13589
imp 13590 89
imp 13591 89
all 13592
imp 13593 89
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
all 13598
imp 13599 89
imp 13600 89
all 13601
imp 13602 89
v n31
= 1 13604
imp 737 13605
imp 736 13606
imp 13607 2532
imp 13608 89
imp 13609 89
imp 735 13610
imp 13611 89
imp 2507 13612
imp 2495 13613
imp 2483 13614
imp 2121 13615
all 13616
all 13617
all 13618
all 13619
s 2191
s 13621
+ 13622 1
= 13623 2759
imp 13624 89
all 13625
imp 13626 89
+ 2764 13621
= 690 13628
imp 13629 89
all 13630
imp 13631 89
imp 13632 89
imp 13627 13633
imp 13634 89
= 13531 2774
imp 13636 89
all 13637
imp 13638 89
+ 2779 13529
= 512 13640
imp 13641 89
all 13642
imp 13643 89
imp 13644 89
imp 13639 13645
imp 13646 89
+ 13359 1
= 13648 2791
imp 13649 89
all 13650
imp 13651 89
+ 2796 1253
= 127 13653
imp 13654 89
all 13655
imp 13656 89
imp 13657 89
imp 13652 13658
imp 13659 89
imp 13660 89
imp 13647 13661
imp 13662 89
imp 13663 89
imp 13635 13664
imp 13665 89
imp 13666 89
imp 379 13667
imp 13668 89
imp 13669 89
imp 13620 13670
imp 13671 89
imp 13672 89
all 13673
imp 13674 89
imp 13675 89
all 13676
imp 13677 89
imp 13678 89
all 13679
imp 13680 89
imp 13681 89
all 13682
imp 13683 89
imp 13684 89
all 13685
imp 13686 89
imp 13687 89
all 13688
imp 13689 89
imp 13690 89
all 13691
imp 13692 89
imp 13693 89
all 13694
imp 13695 89
v n32
= 1 13697
imp 737 13698
imp 736 13699
imp 13700 2532
imp 13701 89
imp 13702 89
imp 735 13703
imp 13704 89
imp 2507 13705
imp 2495 13706
imp 2483 13707
imp 2121 13708
all 13709
all 13710
all 13711
all 13712
s 2167
s 13714
+ 13715 1
= 13716 2759
imp 13717 89
all 13718
imp 13719 89
+ 2764 13714
= 690 13721
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
imp 13720 13726
imp 13727 89
= 13623 2774
imp 13729 89
all 13730
imp 13731 89
+ 2779 13621
= 512 13733
imp 13734 89
all 13735
imp 13736 89
imp 13737 89
imp 13732 13738
imp 13739 89
+ 13437 1
= 13741 2791
imp 13742 89
all 13743
imp 13744 89
+ 2796 1260
= 127 13746
imp 13747 89
all 13748
imp 13749 89
imp 13750 89
imp 13745 13751
imp 13752 89
imp 13753 89
imp 13740 13754
imp 13755 89
imp 13756 89
imp 13728 13757
imp 13758 89
imp 13759 89
imp 379 13760
imp 13761 89
imp 13762 89
imp 13713 13763
imp 13764 89
imp 13765 89
all 13766
imp 13767 89
imp 13768 89
all 13769
imp 13770 89
imp 13771 89
all 13772
imp 13773 89
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
all 13778
imp 13779 89
imp 13780 89
all 13781
imp 13782 89
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
all 13787
imp 13788 89
+ 785 981
= 562 13790
imp 13791 89
all 13792
imp 13793 89
imp 13515 1944
imp 13795 89
imp 13796 89
imp 735 13797
imp 13798 89
imp 1609 13799
imp 1594 13800
imp 1579 13801
imp 13794 13802
all 13803
all 13804
all 13805
all 13806
= 169 738
imp 13808 89
all 13809
imp 13810 89
= 7 8231
imp 13812 89
all 13813
imp 13814 89
+ 8236 5
= 1253 13816
imp 13817 89
all 13818
imp 13819 89
imp 13820 89
imp 13815 13821
imp 13822 89
imp 13823 699
imp 13811 13824
all 13825
all 13826
imp 2380 2401
imp 13811 13828
all 13829
all 13830
imp 934 325
imp 13811 13832
all 13833
all 13834
+ 738 17
s 13836
* 13837 519
s 13838
= 7 13839
imp 13840 89
all 13841
imp 13842 89
* 1 13839
+ 13844 5
= 690 13845
imp 13846 89
all 13847
imp 13848 89
imp 13849 89
imp 13843 13850
imp 13851 89
imp 1011 13852
imp 2617 13853
all 13854
all 13855
* 13837 364
s 13857
= 7 13858
imp 13859 89
all 13860
imp 13861 89
* 1 13858
+ 13863 5
= 512 13864
imp 13865 89
all 13866
imp 13867 89
imp 13868 89
imp 13862 13869
imp 13870 89
imp 1560 13871
imp 2617 13872
all 13873
all 13874
* 13837 112
s 13876
= 7 13877
imp 13878 89
all 13879
imp 13880 89
* 1 13877
+ 13882 5
= 127 13883
imp 13884 89
all 13885
imp 13886 89
imp 13887 89
imp 13881 13888
imp 13889 89
imp 1522 13890
imp 2617 13891
all 13892
all 13893
imp 13894 89
imp 13875 13895
imp 13896 89
imp 13897 89
imp 13856 13898
imp 13899 89
imp 13900 89
imp 13835 13901
imp 13902 89
imp 13903 89
imp 13831 13904
imp 13905 89
imp 13906 89
imp 13827 13907
imp 13908 89
imp 13909 89
imp 13807 13910
imp 13911 89
imp 13912 89
all 13913
imp 13914 89
imp 13915 89
all 13916
imp 13917 89
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
all 13928
= 562 944
imp 13930 89
all 13931
imp 13932 89
imp 2166 1373
imp 13934 89
imp 13935 89
imp 735 13936
imp 13937 89
imp 1249 13938
imp 1234 13939
imp 1219 13940
imp 13933 13941
all 13942
all 13943
all 13944
all 13945
= 562 995
imp 13947 89
all 13948
imp 13949 89
= 169 8201
imp 13951 89
all 13952
imp 13953 89
+ 8206 17
= 808 13955
imp 13956 89
all 13957
imp 13958 89
imp 13959 89
imp 13954 13960
imp 13961 89
= 7 8216
imp 13963 89
all 13964
imp 13965 89
+ 8221 5
= 958 13967
imp 13968 89
all 13969
imp 13970 89
imp 13971 89
imp 13966 13972
imp 13973 89
= 562 8231
imp 13975 89
all 13976
imp 13977 89
+ 8236 127
= 1253 13979
imp 13980 89
all 13981
imp 13982 89
imp 13983 89
imp 13978 13984
imp 13985 89
= 665 2367
imp 13987 89
all 13988
imp 13989 89
+ 2372 112
= 768 13991
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
imp 13990 13996
imp 13997 89
= 665 8258
imp 13999 89
all 14000
imp 14001 89
+ 8263 112
= 1253 14003
imp 14004 89
all 14005
imp 14006 89
imp 14007 89
imp 14002 14008
imp 14009 89
= 850 8273
imp 14011 89
all 14012
imp 14013 89
+ 8278 512
= 768 14015
imp 14016 89
all 14017
imp 14018 89
imp 14019 89
imp 14014 14020
imp 14021 89
imp 14022 89
imp 14010 14023
imp 14024 89
imp 14025 89
imp 7974 14026
imp 14027 89
imp 14028 89
imp 13998 14029
imp 14030 89
imp 14031 89
imp 13986 14032
imp 14033 89
imp 14034 89
imp 7959 14035
imp 14036 89
imp 14037 89
imp 765 14038
imp 14039 89
imp 14040 89
imp 761 14041
imp 14042 89
imp 14043 89
all 14044
imp 14045 89
imp 14046 89
all 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
imp 756 14052
imp 755 14053
all 14054
all 14055
imp 14056 89
imp 754 14057
imp 14058 89
imp 14059 89
imp 745 14060
imp 14061 89
imp 14062 89
imp 7312 14063
imp 14064 89
imp 14065 89
imp 735 14066
imp 14067 89
imp 13974 14068
imp 13962 14069
imp 7944 14070
imp 13950 14071
all 14072
all 14073
all 14074
all 14075
= 665 8565
imp 14077 89
all 14078
imp 14079 89
+ 8570 112
= 937 14081
imp 14082 89
all 14083
imp 14084 89
imp 14085 89
imp 14080 14086
imp 14087 89
= 169 8900
imp 14089 89
all 14090
imp 14091 89
+ 8905 17
= 974 14093
imp 14094 89
all 14095
imp 14096 89
imp 14097 89
imp 14092 14098
imp 14099 89
= 7 9993
imp 14101 89
all 14102
imp 14103 89
+ 9998 5
= 757 14105
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
imp 14104 14110
imp 14111 89
= 767 960
imp 14113 89
all 14114
imp 14115 89
+ 965 690
= 738 14117
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
imp 14116 14122
imp 14123 89
= 562 997
imp 14125 89
all 14126
imp 14127 89
+ 1003 127
= 1002 14129
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
imp 14128 14134
imp 14135 89
= 665 1547
imp 14137 89
all 14138
imp 14139 89
+ 1552 112
= 944 14141
imp 14142 89
all 14143
imp 14144 89
imp 14145 89
imp 14140 14146
imp 14147 89
= 818 8643
imp 14149 89
all 14150
imp 14151 89
+ 8648 364
= 738 14153
imp 14154 89
all 14155
imp 14156 89
imp 14157 89
imp 14152 14158
imp 14159 89
= 665 8139
imp 14161 89
all 14162
imp 14163 89
+ 8144 112
= 1002 14165
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
imp 14164 14170
imp 14171 89
= 850 8477
imp 14173 89
all 14174
imp 14175 89
+ 8482 512
= 944 14177
imp 14178 89
all 14179
imp 14180 89
imp 14181 89
imp 14176 14182
imp 14183 89
imp 14184 89
imp 14172 14185
imp 14186 89
imp 14187 89
imp 14160 14188
imp 14189 89
imp 14190 89
imp 14148 14191
imp 14192 89
imp 14193 89
imp 14136 14194
imp 14195 89
imp 14196 89
imp 14124 14197
imp 14198 89
imp 14199 89
imp 765 14200
imp 14201 89
imp 14202 89
imp 761 14203
imp 14204 89
imp 14205 89
all 14206
imp 14207 89
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
all 14212
imp 14213 89
imp 756 14214
imp 755 14215
all 14216
all 14217
imp 14218 89
imp 754 14219
imp 14220 89
imp 14221 89
imp 745 14222
imp 14223 89
imp 14224 89
imp 7312 14225
imp 14226 89
imp 14227 89
imp 735 14228
imp 14229 89
imp 14112 14230
imp 14100 14231
imp 14088 14232
imp 2312 14233
all 14234
all 14235
all 14236
all 14237
+ 792 974
= 562 14239
imp 14240 89
all 14241
imp 14242 89
imp 13607 1944
imp 14244 89
imp 14245 89
imp 735 14246
imp 14247 89
imp 1609 14248
imp 1594 14249
imp 1579 14250
imp 14243 14251
all 14252
all 14253
all 14254
all 14255
= 169 808
imp 14257 89
all 14258
imp 14259 89
= 7 1255
imp 14261 89
all 14262
imp 14263 89
+ 1261 5
= 1260 14265
imp 14266 89
all 14267
imp 14268 89
imp 14269 89
imp 14264 14270
imp 14271 89
imp 14272 699
imp 14260 14273
all 14274
all 14275
= 7 770
imp 14277 89
all 14278
imp 14279 89
+ 776 5
= 775 14281
imp 14282 89
all 14283
imp 14284 89
imp 14285 89
imp 14280 14286
imp 14287 89
imp 14288 2401
imp 14260 14289
all 14290
all 14291
= 7 787
imp 14293 89
all 14294
imp 14295 89
+ 793 5
= 792 14297
imp 14298 89
all 14299
imp 14300 89
imp 14301 89
imp 14296 14302
imp 14303 89
imp 14304 325
imp 14260 14305
all 14306
all 14307
= 7 1042
imp 14309 89
all 14310
imp 14311 89
+ 1047 5
= 958 14313
imp 14314 89
all 14315
imp 14316 89
imp 14317 89
imp 14312 14318
imp 14319 89
+ 808 17
s 14321
* 14322 519
s 14323
= 7 14324
imp 14325 89
all 14326
imp 14327 89
* 1 14324
+ 14329 5
= 690 14330
imp 14331 89
all 14332
imp 14333 89
imp 14334 89
imp 14328 14335
imp 14336 89
imp 14320 14337
imp 761 14338
all 14339
all 14340
= 7 1057
imp 14342 89
all 14343
imp 14344 89
+ 1062 5
= 995 14346
imp 14347 89
all 14348
imp 14349 89
imp 14350 89
imp 14345 14351
imp 14352 89
* 14322 364
s 14354
= 7 14355
imp 14356 89
all 14357
imp 14358 89
* 1 14355
+ 14360 5
= 512 14361
imp 14362 89
all 14363
imp 14364 89
imp 14365 89
imp 14359 14366
imp 14367 89
imp 14353 14368
imp 761 14369
all 14370
all 14371
= 7 1072
imp 14373 89
all 14374
imp 14375 89
+ 1077 5
= 937 14377
imp 14378 89
all 14379
imp 14380 89
imp 14381 89
imp 14376 14382
imp 14383 89
* 14322 112
s 14385
= 7 14386
imp 14387 89
all 14388
imp 14389 89
* 1 14386
+ 14391 5
= 127 14392
imp 14393 89
all 14394
imp 14395 89
imp 14396 89
imp 14390 14397
imp 14398 89
imp 14384 14399
imp 761 14400
all 14401
all 14402
imp 14403 89
imp 14372 14404
imp 14405 89
imp 14406 89
imp 14341 14407
imp 14408 89
imp 14409 89
imp 14308 14410
imp 14411 89
imp 14412 89
imp 14292 14413
imp 14414 89
imp 14415 89
imp 14276 14416
imp 14417 89
imp 14418 89
imp 14256 14419
imp 14420 89
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
all 14425
imp 14426 89
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
all 14431
imp 14432 89
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
all 14437
imp 14438 89
imp 14238 14439
imp 14076 14440
= 665 2138
imp 14442 89
all 14443
imp 14444 89
+ 2143 112
= 768 14446
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
imp 14445 14451
imp 14452 89
= 169 1206
imp 14454 89
all 14455
imp 14456 89
+ 1211 17
= 785 14458
imp 14459 89
all 14460
imp 14461 89
imp 14462 89
imp 14457 14463
imp 14464 89
= 7 1221
imp 14466 89
all 14467
imp 14468 89
+ 1226 5
= 738 14470
imp 14471 89
all 14472
imp 14473 89
imp 14474 89
imp 14469 14475
imp 14476 89
= 767 2186
imp 14478 89
all 14479
imp 14480 89
+ 2192 690
= 2191 14482
imp 14483 89
all 14484
imp 14485 89
imp 14486 89
imp 14481 14487
imp 14488 89
= 562 1255
imp 14490 89
all 14491
imp 14492 89
+ 1261 127
= 1260 14494
imp 14495 89
all 14496
imp 14497 89
imp 14498 89
imp 14493 14499
imp 14500 89
= 665 770
imp 14502 89
all 14503
imp 14504 89
+ 776 112
= 775 14506
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
imp 14505 14511
imp 14512 89
= 818 2229
imp 14514 89
all 14515
imp 14516 89
+ 2234 364
= 2191 14518
imp 14519 89
all 14520
imp 14521 89
imp 14522 89
imp 14517 14523
imp 14524 89
= 665 1295
imp 14526 89
all 14527
imp 14528 89
+ 1300 112
= 1260 14530
imp 14531 89
all 14532
imp 14533 89
imp 14534 89
imp 14529 14535
imp 14536 89
= 850 820
imp 14538 89
all 14539
imp 14540 89
+ 825 512
= 775 14542
imp 14543 89
all 14544
imp 14545 89
imp 14546 89
imp 14541 14547
imp 14548 89
imp 14549 89
imp 14537 14550
imp 14551 89
imp 14552 89
imp 14525 14553
imp 14554 89
imp 14555 89
imp 14513 14556
imp 14557 89
imp 14558 89
imp 14501 14559
imp 14560 89
imp 14561 89
imp 14489 14562
imp 14563 89
imp 14564 89
imp 765 14565
imp 14566 89
imp 14567 89
imp 761 14568
imp 14569 89
imp 14570 89
all 14571
imp 14572 89
imp 14573 89
all 14574
imp 14575 89
imp 14576 89
all 14577
imp 14578 89
imp 756 14579
imp 755 14580
all 14581
all 14582
imp 14583 89
imp 754 14584
imp 14585 89
imp 14586 89
imp 745 14587
imp 14588 89
imp 14589 89
imp 7457 14590
imp 14591 89
imp 14592 89
imp 735 14593
imp 14594 89
imp 14477 14595
imp 14465 14596
imp 14453 14597
imp 2121 14598
all 14599
all 14600
all 14601
all 14602
imp 7457 1768
imp 14604 89
imp 14605 89
imp 735 14606
imp 14607 89
imp 1655 14608
imp 1643 14609
imp 1628 14610
imp 2312 14611
all 14612
all 14613
all 14614
all 14615
imp 13700 1944
imp 14617 89
imp 14618 89
imp 735 14619
imp 14620 89
imp 1609 14621
imp 1594 14622
imp 1579 14623
imp 2600 14624
all 14625
all 14626
all 14627
all 14628
= 7 7946
imp 14630 89
all 14631
imp 14632 89
+ 7951 5
= 2184 14634
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
imp 14633 14639
imp 14640 89
imp 14641 699
imp 2617 14642
all 14643
all 14644
imp 13823 2401
imp 2617 14646
all 14647
all 14648
imp 2380 325
imp 2617 14650
all 14651
all 14652
imp 973 2646
imp 761 14654
all 14655
all 14656
imp 1011 2665
imp 761 14658
all 14659
all 14660
imp 1560 2684
imp 761 14662
all 14663
all 14664
imp 14665 89
imp 14661 14666
imp 14667 89
imp 14668 89
imp 14657 14669
imp 14670 89
imp 14671 89
imp 14653 14672
imp 14673 89
imp 14674 89
imp 14649 14675
imp 14676 89
imp 14677 89
imp 14645 14678
imp 14679 89
imp 14680 89
imp 14629 14681
imp 14682 89
imp 14683 89
all 14684
imp 14685 89
imp 14686 89
all 14687
imp 14688 89
imp 14689 89
all 14690
imp 14691 89
imp 14692 89
all 14693
imp 14694 89
imp 14695 89
all 14696
imp 14697 89
imp 14698 89
all 14699
imp 14700 89
imp 14616 14701
imp 14603 14702
all 14703
* 561 768
s 14705
= 665 14706
imp 14707 89
all 14708
imp 14709 89
* 1 14706
+ 14711 112
= 775 14712
imp 14713 89
all 14714
imp 14715 89
imp 14716 89
imp 14710 14717
imp 14718 89
= 169 7931
imp 14720 89
all 14721
imp 14722 89
+ 7936 17
= 792 14724
imp 14725 89
all 14726
imp 14727 89
imp 14728 89
imp 14723 14729
imp 14730 89
= 7 8201
imp 14732 89
all 14733
imp 14734 89
+ 8206 5
= 808 14736
imp 14737 89
all 14738
imp 14739 89
imp 14740 89
imp 14735 14741
imp 14742 89
* 168 2191
s 14744
= 767 14745
imp 14746 89
all 14747
imp 14748 89
* 1 14745
+ 14750 690
= 2167 14751
imp 14752 89
all 14753
imp 14754 89
imp 14755 89
imp 14749 14756
imp 14757 89
= 562 7946
imp 14759 89
all 14760
imp 14761 89
+ 7951 127
= 2184 14763
imp 14764 89
all 14765
imp 14766 89
imp 14767 89
imp 14762 14768
imp 14769 89
= 665 8231
imp 14771 89
all 14772
imp 14773 89
+ 8236 112
= 1253 14775
imp 14776 89
all 14777
imp 14778 89
imp 14779 89
imp 14774 14780
imp 14781 89
* 6 2191
s 14783
= 818 14784
imp 14785 89
all 14786
imp 14787 89
* 1 14784
+ 14789 364
= 2167 14790
imp 14791 89
all 14792
imp 14793 89
imp 14794 89
imp 14788 14795
imp 14796 89
= 665 7961
imp 14798 89
all 14799
imp 14800 89
+ 7966 112
= 2184 14802
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
imp 14801 14807
imp 14808 89
= 850 8258
imp 14810 89
all 14811
imp 14812 89
+ 8263 512
= 1253 14814
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
imp 14813 14819
imp 14820 89
imp 14821 89
imp 14809 14822
imp 14823 89
imp 14824 89
imp 14797 14825
imp 14826 89
imp 14827 89
imp 14782 14828
imp 14829 89
imp 14830 89
imp 14770 14831
imp 14832 89
imp 14833 89
imp 14758 14834
imp 14835 89
imp 14836 89
imp 765 14837
imp 14838 89
imp 14839 89
imp 761 14840
imp 14841 89
imp 14842 89
all 14843
imp 14844 89
imp 14845 89
all 14846
imp 14847 89
imp 14848 89
all 14849
imp 14850 89
imp 756 14851
imp 755 14852
all 14853
all 14854
imp 14855 89
imp 754 14856
imp 14857 89
imp 14858 89
imp 745 14859
imp 14860 89
imp 14861 89
imp 7602 14862
imp 14863 89
imp 14864 89
imp 735 14865
imp 14866 89
imp 14743 14867
imp 14731 14868
imp 14719 14869
imp 2121 14870
all 14871
all 14872
all 14873
all 14874
= 974 2500
imp 14876 89
all 14877
imp 14878 89
imp 14879 89
imp 2499 14880
imp 14881 89
= 1002 1078
imp 14883 89
all 14884
imp 14885 89
imp 14886 89
imp 1076 14887
imp 14888 89
= 1002 1123
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
imp 1121 14894
imp 14895 89
imp 14896 89
imp 8973 14897
imp 14898 89
imp 14899 89
imp 8961 14900
imp 14901 89
imp 14902 89
imp 14889 14903
imp 14904 89
imp 14905 89
imp 8937 14906
imp 14907 89
imp 14908 89
imp 8925 14909
imp 14910 89
imp 14911 89
imp 765 14912
imp 14913 89
imp 14914 89
imp 761 14915
imp 14916 89
imp 14917 89
all 14918
imp 14919 89
imp 14920 89
all 14921
imp 14922 89
imp 14923 89
all 14924
imp 14925 89
imp 756 14926
imp 755 14927
all 14928
all 14929
imp 14930 89
imp 754 14931
imp 14932 89
imp 14933 89
imp 745 14934
imp 14935 89
imp 14936 89
imp 7602 14937
imp 14938 89
imp 14939 89
imp 735 14940
imp 14941 89
imp 14882 14942
imp 8898 14943
imp 8886 14944
imp 2312 14945
all 14946
all 14947
all 14948
all 14949
v n33
= 1 14951
imp 737 14952
imp 736 14953
imp 14954 1944
imp 14955 89
imp 14956 89
imp 735 14957
imp 14958 89
imp 1609 14959
imp 1594 14960
imp 1579 14961
imp 2600 14962
all 14963
all 14964
all 14965
all 14966
= 7 2186
imp 14968 89
all 14969
imp 14970 89
+ 2192 5
= 2191 14972
imp 14973 89
all 14974
imp 14975 89
imp 14976 89
imp 14971 14977
imp 14978 89
imp 14979 699
imp 2617 14980
all 14981
all 14982
imp 14272 2401
imp 2617 14984
all 14985
all 14986
imp 14288 325
imp 2617 14988
all 14989
all 14990
= 7 803
imp 14992 89
all 14993
imp 14994 89
+ 809 5
= 808 14996
imp 14997 89
all 14998
imp 14999 89
imp 15000 89
imp 14995 15001
imp 15002 89
imp 15003 2646
imp 761 15004
all 15005
all 15006
imp 14320 2665
imp 761 15008
all 15009
all 15010
= 995 1515
imp 15012 89
all 15013
imp 15014 89
imp 15015 89
imp 1513 15016
imp 15017 89
imp 15018 2684
imp 761 15019
all 15020
all 15021
imp 15022 89
imp 15011 15023
imp 15024 89
imp 15025 89
imp 15007 15026
imp 15027 89
imp 15028 89
imp 14991 15029
imp 15030 89
imp 15031 89
imp 14987 15032
imp 15033 89
imp 15034 89
imp 14983 15035
imp 15036 89
imp 15037 89
imp 14967 15038
imp 15039 89
imp 15040 89
all 15041
imp 15042 89
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
all 15047
imp 15048 89
imp 15049 89
all 15050
imp 15051 89
imp 15052 89
all 15053
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
imp 14950 15058
imp 14875 15059
all 15060
all 15061
imp 13345 2295
imp 15063 89
imp 15064 89
imp 735 15065
imp 15066 89
imp 2163 15067
imp 2151 15068
imp 2136 15069
imp 2121 15070
all 15071
all 15072
all 15073
all 15074
imp 1449 1131
imp 15076 89
imp 15077 89
imp 1437 15078
imp 15079 89
imp 15080 89
imp 1085 15081
imp 15082 89
imp 15083 89
imp 1413 15084
imp 15085 89
imp 15086 89
imp 1401 15087
imp 15088 89
imp 15089 89
imp 765 15090
imp 15091 89
imp 15092 89
imp 761 15093
imp 15094 89
imp 15095 89
all 15096
imp 15097 89
imp 15098 89
all 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
imp 756 15104
imp 755 15105
all 15106
all 15107
imp 15108 89
imp 754 15109
imp 15110 89
imp 15111 89
imp 745 15112
imp 15113 89
imp 15114 89
imp 13345 15115
imp 15116 89
imp 15117 89
imp 735 15118
imp 15119 89
imp 2507 15120
imp 8793 15121
imp 8781 15122
imp 2312 15123
all 15124
all 15125
all 15126
all 15127
v n34
= 1 15129
imp 737 15130
imp 736 15131
imp 15132 1944
imp 15133 89
imp 15134 89
imp 735 15135
imp 15136 89
imp 1609 15137
imp 1594 15138
imp 1579 15139
imp 2600 15140
all 15141
all 15142
all 15143
all 15144
= 7 14745
imp 15146 89
all 15147
imp 15148 89
+ 14750 5
= 2167 15150
imp 15151 89
all 15152
imp 15153 89
imp 15154 89
imp 15149 15155
imp 15156 89
imp 15157 699
imp 2617 15158
all 15159
all 15160
imp 14641 2401
imp 2617 15162
all 15163
all 15164
imp 13823 325
imp 2617 15166
all 15167
all 15168
imp 934 2646
imp 761 15170
all 15171
all 15172
imp 973 2665
imp 761 15174
all 15175
all 15176
imp 15177 2689
imp 15178 89
imp 15179 89
imp 15173 15180
imp 15181 89
imp 15182 89
imp 15169 15183
imp 15184 89
imp 15185 89
imp 15165 15186
imp 15187 89
imp 15188 89
imp 15161 15189
imp 15190 89
imp 15191 89
imp 15145 15192
imp 15193 89
imp 15194 89
all 15195
imp 15196 89
imp 15197 89
all 15198
imp 15199 89
imp 15200 89
all 15201
imp 15202 89
imp 15203 89
all 15204
imp 15205 89
imp 15206 89
all 15207
imp 15208 89
imp 15209 89
all 15210
imp 15211 89
imp 15128 15212
imp 15075 15213
all 15214
all 15215
all 15216
* 561 1253
s 15218
= 665 15219
imp 15220 89
all 15221
imp 15222 89
* 1 15219
+ 15224 112
= 1260 15225
imp 15226 89
all 15227
imp 15228 89
imp 15229 89
imp 15223 15230
imp 15231 89
= 169 14706
imp 15233 89
all 15234
imp 15235 89
+ 14711 17
= 775 15237
imp 15238 89
all 15239
imp 15240 89
imp 15241 89
imp 15236 15242
imp 15243 89
= 7 7931
imp 15245 89
all 15246
imp 15247 89
+ 7936 5
= 792 15249
imp 15250 89
all 15251
imp 15252 89
imp 15253 89
imp 15248 15254
imp 15255 89
* 168 2174
s 15257
= 767 15258
imp 15259 89
all 15260
imp 15261 89
* 1 15258
+ 15263 690
= 13512 15264
imp 15265 89
all 15266
imp 15267 89
imp 15268 89
imp 15262 15269
imp 15270 89
= 562 14745
imp 15272 89
all 15273
imp 15274 89
+ 14750 127
= 2167 15276
imp 15277 89
all 15278
imp 15279 89
imp 15280 89
imp 15275 15281
imp 15282 89
= 665 7946
imp 15284 89
all 15285
imp 15286 89
+ 7951 112
= 2184 15288
imp 15289 89
all 15290
imp 15291 89
imp 15292 89
imp 15287 15293
imp 15294 89
* 6 2174
s 15296
= 818 15297
imp 15298 89
all 15299
imp 15300 89
* 1 15297
+ 15302 364
= 13512 15303
imp 15304 89
all 15305
imp 15306 89
imp 15307 89
imp 15301 15308
imp 15309 89
= 665 14784
imp 15311 89
all 15312
imp 15313 89
+ 14789 112
= 2167 15315
imp 15316 89
all 15317
imp 15318 89
imp 15319 89
imp 15314 15320
imp 15321 89
= 850 7961
imp 15323 89
all 15324
imp 15325 89
+ 7966 512
= 2184 15327
imp 15328 89
all 15329
imp 15330 89
imp 15331 89
imp 15326 15332
imp 15333 89
imp 15334 89
imp 15322 15335
imp 15336 89
imp 15337 89
imp 15310 15338
imp 15339 89
imp 15340 89
imp 15295 15341
imp 15342 89
imp 15343 89
imp 15283 15344
imp 15345 89
imp 15346 89
imp 15271 15347
imp 15348 89
imp 15349 89
imp 765 15350
imp 15351 89
imp 15352 89
imp 761 15353
imp 15354 89
imp 15355 89
all 15356
imp 15357 89
imp 15358 89
all 15359
imp 15360 89
imp 15361 89
all 15362
imp 15363 89
imp 756 15364
imp 755 15365
all 15366
all 15367
imp 15368 89
imp 754 15369
imp 15370 89
imp 15371 89
imp 745 15372
imp 15373 89
imp 15374 89
imp 13423 15375
imp 15376 89
imp 15377 89
imp 735 15378
imp 15379 89
imp 15256 15380
imp 15244 15381
imp 15232 15382
imp 2121 15383
all 15384
all 15385
all 15386
all 15387
= 995 2488
imp 15389 89
all 15390
imp 15391 89
imp 15392 89
imp 2487 15393
imp 15394 89
= 785 1063
imp 15396 89
all 15397
imp 15398 89
imp 15399 89
imp 1061 15400
imp 15401 89
= 785 1108
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
imp 1106 15407
imp 15408 89
imp 15409 1131
imp 15410 89
imp 15411 89
imp 8626 15412
imp 15413 89
imp 15414 89
imp 1085 15415
imp 15416 89
imp 15417 89
imp 15402 15418
imp 15419 89
imp 15420 89
imp 8590 15421
imp 15422 89
imp 15423 89
imp 765 15424
imp 15425 89
imp 15426 89
imp 761 15427
imp 15428 89
imp 15429 89
all 15430
imp 15431 89
imp 15432 89
all 15433
imp 15434 89
imp 15435 89
all 15436
imp 15437 89
imp 756 15438
imp 755 15439
all 15440
all 15441
imp 15442 89
imp 754 15443
imp 15444 89
imp 15445 89
imp 745 15446
imp 15447 89
imp 15448 89
imp 13423 15449
imp 15450 89
imp 15451 89
imp 735 15452
imp 15453 89
imp 2507 15454
imp 15395 15455
imp 8548 15456
imp 2312 15457
all 15458
all 15459
all 15460
all 15461
v n35
= 1 15463
imp 737 15464
imp 736 15465
imp 15466 1944
imp 15467 89
imp 15468 89
imp 735 15469
imp 15470 89
imp 1609 15471
imp 1594 15472
imp 1579 15473
imp 2600 15474
all 15475
all 15476
all 15477
all 15478
= 7 2169
imp 15480 89
all 15481
imp 15482 89
+ 2175 5
= 2174 15484
imp 15485 89
all 15486
imp 15487 89
imp 15488 89
imp 15483 15489
imp 15490 89
imp 15491 699
imp 2617 15492
all 15493
all 15494
imp 14979 2401
imp 2617 15496
all 15497
all 15498
imp 14272 325
imp 2617 15500
all 15501
all 15502
imp 14304 2646
imp 761 15504
all 15505
all 15506
= 808 1553
imp 15508 89
all 15509
imp 15510 89
imp 15511 89
imp 1551 15512
imp 15513 89
imp 15514 2665
imp 761 15515
all 15516
all 15517
imp 15518 2689
imp 15519 89
imp 15520 89
imp 15507 15521
imp 15522 89
imp 15523 89
imp 15503 15524
imp 15525 89
imp 15526 89
imp 15499 15527
imp 15528 89
imp 15529 89
imp 15495 15530
imp 15531 89
imp 15532 89
imp 15479 15533
imp 15534 89
imp 15535 89
all 15536
imp 15537 89
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
all 15542
imp 15543 89
imp 15544 89
all 15545
imp 15546 89
imp 15547 89
all 15548
imp 15549 89
imp 15550 89
all 15551
imp 15552 89
imp 15462 15553
imp 15388 15554
all 15555
all 15556
all 15557
all 15558
* 561 1260
s 15560
= 665 15561
imp 15562 89
all 15563
imp 15564 89
* 1 15561
+ 15566 112
= 2184 15567
imp 15568 89
all 15569
imp 15570 89
imp 15571 89
imp 15565 15572
imp 15573 89
= 169 2123
imp 15575 89
all 15576
imp 15577 89
+ 2128 17
= 1253 15579
imp 15580 89
all 15581
imp 15582 89
imp 15583 89
imp 15578 15584
imp 15585 89
= 7 2138
imp 15587 89
all 15588
imp 15589 89
+ 2143 5
= 768 15591
imp 15592 89
all 15593
imp 15594 89
imp 15595 89
imp 15590 15596
imp 15597 89
* 168 13512
s 15599
= 767 15600
imp 15601 89
all 15602
imp 15603 89
* 1 15600
+ 15605 690
= 13604 15606
imp 15607 89
all 15608
imp 15609 89
imp 15610 89
imp 15604 15611
imp 15612 89
= 562 2169
imp 15614 89
all 15615
imp 15616 89
+ 2175 127
= 2174 15618
imp 15619 89
all 15620
imp 15621 89
imp 15622 89
imp 15617 15623
imp 15624 89
= 665 2186
imp 15626 89
all 15627
imp 15628 89
+ 2192 112
= 2191 15630
imp 15631 89
all 15632
imp 15633 89
imp 15634 89
imp 15629 15635
imp 15636 89
* 6 13512
s 15638
= 818 15639
imp 15640 89
all 15641
imp 15642 89
* 1 15639
+ 15644 364
= 13604 15645
imp 15646 89
all 15647
imp 15648 89
imp 15649 89
imp 15643 15650
imp 15651 89
= 665 2214
imp 15653 89
all 15654
imp 15655 89
+ 2219 112
= 2174 15657
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
imp 15656 15662
imp 15663 89
= 850 2229
imp 15665 89
all 15666
imp 15667 89
+ 2234 512
= 2191 15669
imp 15670 89
all 15671
imp 15672 89
imp 15673 89
imp 15668 15674
imp 15675 89
imp 15676 89
imp 15664 15677
imp 15678 89
imp 15679 89
imp 15652 15680
imp 15681 89
imp 15682 89
imp 15637 15683
imp 15684 89
imp 15685 89
imp 15625 15686
imp 15687 89
imp 15688 89
imp 15613 15689
imp 15690 89
imp 15691 89
imp 765 15692
imp 15693 89
imp 15694 89
imp 761 15695
imp 15696 89
imp 15697 89
all 15698
imp 15699 89
imp 15700 89
all 15701
imp 15702 89
imp 15703 89
all 15704
imp 15705 89
imp 756 15706
imp 755 15707
all 15708
all 15709
imp 15710 89
imp 754 15711
imp 15712 89
imp 15713 89
imp 745 15714
imp 15715 89
imp 15716 89
imp 13515 15717
imp 15718 89
imp 15719 89
imp 735 15720
imp 15721 89
imp 15598 15722
imp 15586 15723
imp 15574 15724
imp 2121 15725
all 15726
all 15727
all 15728
all 15729
imp 833 1134
imp 15731 89
imp 15732 89
imp 1085 15733
imp 15734 89
imp 15735 89
imp 1070 15736
imp 15737 89
imp 15738 89
imp 784 15739
imp 15740 89
imp 15741 89
imp 765 15742
imp 15743 89
imp 15744 89
imp 761 15745
imp 15746 89
imp 15747 89
all 15748
imp 15749 89
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
all 15754
imp 15755 89
imp 756 15756
imp 755 15757
all 15758
all 15759
imp 15760 89
imp 754 15761
imp 15762 89
imp 15763 89
imp 745 15764
imp 15765 89
imp 15766 89
imp 13515 15767
imp 15768 89
imp 15769 89
imp 735 15770
imp 15771 89
imp 2507 15772
imp 2495 15773
imp 2324 15774
imp 2312 15775
all 15776
all 15777
all 15778
all 15779
v n36
= 1 15781
imp 737 15782
imp 736 15783
imp 15784 1944
imp 15785 89
imp 15786 89
imp 735 15787
imp 15788 89
imp 1609 15789
imp 1594 15790
imp 1579 15791
imp 2600 15792
all 15793
all 15794
all 15795
all 15796
= 7 15258
imp 15798 89
all 15799
imp 15800 89
+ 15263 5
= 13512 15802
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
imp 15801 15807
imp 15808 89
imp 15809 699
imp 2617 15810
all 15811
all 15812
imp 15157 2401
imp 2617 15814
all 15815
all 15816
imp 14641 325
imp 2617 15818
all 15819
all 15820
imp 2380 2646
imp 761 15822
all 15823
all 15824
imp 15825 2692
imp 15826 89
imp 15827 89
imp 15821 15828
imp 15829 89
imp 15830 89
imp 15817 15831
imp 15832 89
imp 15833 89
imp 15813 15834
imp 15835 89
imp 15836 89
imp 15797 15837
imp 15838 89
imp 15839 89
all 15840
imp 15841 89
imp 15842 89
all 15843
imp 15844 89
imp 15845 89
all 15846
imp 15847 89
imp 15848 89
all 15849
imp 15850 89
imp 15851 89
all 15852
imp 15853 89
imp 15854 89
all 15855
imp 15856 89
imp 15780 15857
imp 15730 15858
all 15859
all 15860
all 15861
all 15862
all 15863
* 561 2184
s 15865
= 665 15866
imp 15867 89
all 15868
imp 15869 89
* 1 15866
+ 15871 112
= 2191 15872
imp 15873 89
all 15874
imp 15875 89
imp 15876 89
imp 15870 15877
imp 15878 89
= 169 15219
imp 15880 89
all 15881
imp 15882 89
+ 15224 17
= 1260 15884
imp 15885 89
all 15886
imp 15887 89
imp 15888 89
imp 15883 15889
imp 15890 89
= 7 14706
imp 15892 89
all 15893
imp 15894 89
+ 14711 5
= 775 15896
imp 15897 89
all 15898
imp 15899 89
imp 15900 89
imp 15895 15901
imp 15902 89
* 168 13604
s 15904
= 767 15905
imp 15906 89
all 15907
imp 15908 89
* 1 15905
+ 15910 690
= 13697 15911
imp 15912 89
all 15913
imp 15914 89
imp 15915 89
imp 15909 15916
imp 15917 89
= 562 15258
imp 15919 89
all 15920
imp 15921 89
+ 15263 127
= 13512 15923
imp 15924 89
all 15925
imp 15926 89
imp 15927 89
imp 15922 15928
imp 15929 89
= 665 14745
imp 15931 89
all 15932
imp 15933 89
+ 14750 112
= 2167 15935
imp 15936 89
all 15937
imp 15938 89
imp 15939 89
imp 15934 15940
imp 15941 89
* 6 13604
s 15943
= 818 15944
imp 15945 89
all 15946
imp 15947 89
* 1 15944
+ 15949 364
= 13697 15950
imp 15951 89
all 15952
imp 15953 89
imp 15954 89
imp 15948 15955
imp 15956 89
= 665 15297
imp 15958 89
all 15959
imp 15960 89
+ 15302 112
= 13512 15962
imp 15963 89
all 15964
imp 15965 89
imp 15966 89
imp 15961 15967
imp 15968 89
= 850 14784
imp 15970 89
all 15971
imp 15972 89
+ 14789 512
= 2167 15974
imp 15975 89
all 15976
imp 15977 89
imp 15978 89
imp 15973 15979
imp 15980 89
imp 15981 89
imp 15969 15982
imp 15983 89
imp 15984 89
imp 15957 15985
imp 15986 89
imp 15987 89
imp 15942 15988
imp 15989 89
imp 15990 89
imp 15930 15991
imp 15992 89
imp 15993 89
imp 15918 15994
imp 15995 89
imp 15996 89
imp 765 15997
imp 15998 89
imp 15999 89
imp 761 16000
imp 16001 89
imp 16002 89
all 16003
imp 16004 89
imp 16005 89
all 16006
imp 16007 89
imp 16008 89
all 16009
imp 16010 89
imp 756 16011
imp 755 16012
all 16013
all 16014
imp 16015 89
imp 754 16016
imp 16017 89
imp 16018 89
imp 745 16019
imp 16020 89
imp 16021 89
imp 13607 16022
imp 16023 89
imp 16024 89
imp 735 16025
imp 16026 89
imp 15903 16027
imp 15891 16028
imp 15879 16029
imp 2121 16030
all 16031
all 16032
all 16033
all 16034
= 808 2476
imp 16036 89
all 16037
imp 16038 89
imp 16039 89
imp 2475 16040
imp 16041 89
= 1253 1048
imp 16043 89
all 16044
imp 16045 89
imp 16046 89
imp 1046 16047
imp 16048 89
= 1253 1093
imp 16050 89
all 16051
imp 16052 89
imp 16053 89
imp 1091 16054
imp 16055 89
imp 16056 1134
imp 16057 89
imp 16058 89
imp 1085 16059
imp 16060 89
imp 16061 89
imp 1070 16062
imp 16063 89
imp 16064 89
imp 16049 16065
imp 16066 89
imp 16067 89
imp 765 16068
imp 16069 89
imp 16070 89
imp 761 16071
imp 16072 89
imp 16073 89
all 16074
imp 16075 89
imp 16076 89
all 16077
imp 16078 89
imp 16079 89
all 16080
imp 16081 89
imp 756 16082
imp 755 16083
all 16084
all 16085
imp 16086 89
imp 754 16087
imp 16088 89
imp 16089 89
imp 745 16090
imp 16091 89
imp 16092 89
imp 13607 16093
imp 16094 89
imp 16095 89
imp 735 16096
imp 16097 89
imp 2507 16098
imp 2495 16099
imp 16042 16100
imp 2312 16101
all 16102
all 16103
all 16104
all 16105
v n37
= 1 16107
imp 737 16108
imp 736 16109
imp 16110 1944
imp 16111 89
imp 16112 89
imp 735 16113
imp 16114 89
imp 1609 16115
imp 1594 16116
imp 1579 16117
imp 2600 16118
all 16119
all 16120
all 16121
all 16122
= 7 15600
imp 16124 89
all 16125
imp 16126 89
+ 15605 5
= 13604 16128
imp 16129 89
all 16130
imp 16131 89
imp 16132 89
imp 16127 16133
imp 16134 89
imp 16135 699
imp 2617 16136
all 16137
all 16138
imp 15491 2401
imp 2617 16140
all 16141
all 16142
imp 14979 325
imp 2617 16144
all 16145
all 16146
= 775 1004
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
imp 1001 16152
imp 16153 89
imp 16154 2646
imp 761 16155
all 16156
all 16157
imp 16158 2692
imp 16159 89
imp 16160 89
imp 16147 16161
imp 16162 89
imp 16163 89
imp 16143 16164
imp 16165 89
imp 16166 89
imp 16139 16167
imp 16168 89
imp 16169 89
imp 16123 16170
imp 16171 89
imp 16172 89
all 16173
imp 16174 89
imp 16175 89
all 16176
imp 16177 89
imp 16178 89
all 16179
imp 16180 89
imp 16181 89
all 16182
imp 16183 89
imp 16184 89
all 16185
imp 16186 89
imp 16187 89
all 16188
imp 16189 89
imp 16106 16190
imp 16035 16191
all 16192
all 16193
all 16194
all 16195
all 16196
all 16197
* 561 2191
s 16199
= 665 16200
imp 16201 89
all 16202
imp 16203 89
* 1 16200
+ 16205 112
= 2167 16206
imp 16207 89
all 16208
imp 16209 89
imp 16210 89
imp 16204 16211
imp 16212 89
= 169 15561
imp 16214 89
all 16215
imp 16216 89
+ 15566 17
= 2184 16218
imp 16219 89
all 16220
imp 16221 89
imp 16222 89
imp 16217 16223
imp 16224 89
= 7 2123
imp 16226 89
all 16227
imp 16228 89
+ 2128 5
= 1253 16230
imp 16231 89
all 16232
imp 16233 89
imp 16234 89
imp 16229 16235
imp 16236 89
* 168 13697
s 16238
= 767 16239
imp 16240 89
all 16241
imp 16242 89
* 1 16239
+ 16244 690
= 14951 16245
imp 16246 89
all 16247
imp 16248 89
imp 16249 89
imp 16243 16250
imp 16251 89
= 562 15600
imp 16253 89
all 16254
imp 16255 89
+ 15605 127
= 13604 16257
imp 16258 89
all 16259
imp 16260 89
imp 16261 89
imp 16256 16262
imp 16263 89
= 665 2169
imp 16265 89
all 16266
imp 16267 89
+ 2175 112
= 2174 16269
imp 16270 89
all 16271
imp 16272 89
imp 16273 89
imp 16268 16274
imp 16275 89
* 6 13697
s 16277
= 818 16278
imp 16279 89
all 16280
imp 16281 89
* 1 16278
+ 16283 364
= 14951 16284
imp 16285 89
all 16286
imp 16287 89
imp 16288 89
imp 16282 16289
imp 16290 89
= 665 15639
imp 16292 89
all 16293
imp 16294 89
+ 15644 112
= 13604 16296
imp 16297 89
all 16298
imp 16299 89
imp 16300 89
imp 16295 16301
imp 16302 89
= 850 2214
imp 16304 89
all 16305
imp 16306 89
+ 2219 512
= 2174 16308
imp 16309 89
all 16310
imp 16311 89
imp 16312 89
imp 16307 16313
imp 16314 89
imp 16315 89
imp 16303 16316
imp 16317 89
imp 16318 89
imp 16291 16319
imp 16320 89
imp 16321 89
imp 16276 16322
imp 16323 89
imp 16324 89
imp 16264 16325
imp 16326 89
imp 16327 89
imp 16252 16328
imp 16329 89
imp 16330 89
imp 765 16331
imp 16332 89
imp 16333 89
imp 761 16334
imp 16335 89
imp 16336 89
all 16337
imp 16338 89
imp 16339 89
all 16340
imp 16341 89
imp 16342 89
all 16343
imp 16344 89
imp 756 16345
imp 755 16346
all 16347
all 16348
imp 16349 89
imp 754 16350
imp 16351 89
imp 16352 89
imp 745 16353
imp 16354 89
imp 16355 89
imp 13700 16356
imp 16357 89
imp 16358 89
imp 735 16359
imp 16360 89
imp 16237 16361
imp 16225 16362
imp 16213 16363
imp 2121 16364
all 16365
all 16366
all 16367
all 16368
imp 2312 13708
all 16370
all 16371
all 16372
all 16373
v n38
= 1 16375
imp 737 16376
imp 736 16377
imp 16378 1944
imp 16379 89
imp 16380 89
imp 735 16381
imp 16382 89
imp 1609 16383
imp 1594 16384
imp 1579 16385
imp 2600 16386
all 16387
all 16388
all 16389
all 16390
= 7 15905
imp 16392 89
all 16393
imp 16394 89
+ 15910 5
= 13697 16396
imp 16397 89
all 16398
imp 16399 89
imp 16400 89
imp 16395 16401
imp 16402 89
imp 16403 699
imp 2617 16404
all 16405
all 16406
imp 15809 2401
imp 2617 16408
all 16409
all 16410
imp 15157 325
imp 2617 16412
all 16413
all 16414
imp 16415 2695
imp 16416 89
imp 16417 89
imp 16411 16418
imp 16419 89
imp 16420 89
imp 16407 16421
imp 16422 89
imp 16423 89
imp 16391 16424
imp 16425 89
imp 16426 89
all 16427
imp 16428 89
imp 16429 89
all 16430
imp 16431 89
imp 16432 89
all 16433
imp 16434 89
imp 16435 89
all 16436
imp 16437 89
imp 16438 89
all 16439
imp 16440 89
imp 16441 89
all 16442
imp 16443 89
imp 16374 16444
imp 16369 16445
all 16446
all 16447
all 16448
all 16449
all 16450
all 16451
all 16452
* 561 2167
s 16454
= 665 16455
imp 16456 89
all 16457
imp 16458 89
* 1 16455
+ 16460 112
= 2174 16461
imp 16462 89
all 16463
imp 16464 89
imp 16465 89
imp 16459 16466
imp 16467 89
= 169 15866
imp 16469 89
all 16470
imp 16471 89
+ 15871 17
= 2191 16473
imp 16474 89
all 16475
imp 16476 89
imp 16477 89
imp 16472 16478
imp 16479 89
= 1260 2341
imp 16481 89
all 16482
imp 16483 89
imp 16484 89
imp 2340 16485
imp 16486 89
* 168 14951
s 16488
= 767 16489
imp 16490 89
all 16491
imp 16492 89
* 1 16489
+ 16494 690
= 15129 16495
imp 16496 89
all 16497
imp 16498 89
imp 16499 89
imp 16493 16500
imp 16501 89
= 562 15905
imp 16503 89
all 16504
imp 16505 89
+ 15910 127
= 13697 16507
imp 16508 89
all 16509
imp 16510 89
imp 16511 89
imp 16506 16512
imp 16513 89
= 13512 810
imp 16515 89
all 16516
imp 16517 89
imp 16518 89
imp 807 16519
imp 16520 89
* 6 14951
s 16522
= 818 16523
imp 16524 89
all 16525
imp 16526 89
* 1 16523
+ 16528 364
= 15129 16529
imp 16530 89
all 16531
imp 16532 89
imp 16533 89
imp 16527 16534
imp 16535 89
= 665 15944
imp 16537 89
all 16538
imp 16539 89
+ 15949 112
= 13697 16541
imp 16542 89
all 16543
imp 16544 89
imp 16545 89
imp 16540 16546
imp 16547 89
= 13512 858
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
imp 856 16553
imp 16554 89
imp 16555 89
imp 16548 16556
imp 16557 89
imp 16558 89
imp 16536 16559
imp 16560 89
imp 16561 89
imp 16521 16562
imp 16563 89
imp 16564 89
imp 16514 16565
imp 16566 89
imp 16567 89
imp 16502 16568
imp 16569 89
imp 16570 89
imp 765 16571
imp 16572 89
imp 16573 89
imp 761 16574
imp 16575 89
imp 16576 89
all 16577
imp 16578 89
imp 16579 89
all 16580
imp 16581 89
imp 16582 89
all 16583
imp 16584 89
imp 756 16585
imp 755 16586
all 16587
all 16588
imp 16589 89
imp 754 16590
imp 16591 89
imp 16592 89
imp 745 16593
imp 16594 89
imp 16595 89
imp 14954 16596
imp 16597 89
imp 16598 89
imp 735 16599
imp 16600 89
imp 16487 16601
imp 16480 16602
imp 16468 16603
imp 2121 16604
all 16605
all 16606
all 16607
all 16608
imp 14954 2532
imp 16610 89
imp 16611 89
imp 735 16612
imp 16613 89
imp 2507 16614
imp 2495 16615
imp 2483 16616
imp 2312 16617
all 16618
all 16619
all 16620
all 16621
v n39
= 1 16623
imp 737 16624
imp 736 16625
imp 16626 1944
imp 16627 89
imp 16628 89
imp 735 16629
imp 16630 89
imp 1609 16631
imp 1594 16632
imp 1579 16633
imp 2600 16634
all 16635
all 16636
all 16637
all 16638
= 7 16239
imp 16640 89
all 16641
imp 16642 89
+ 16244 5
= 14951 16644
imp 16645 89
all 16646
imp 16647 89
imp 16648 89
imp 16643 16649
imp 16650 89
imp 16651 699
imp 2617 16652
all 16653
all 16654
imp 16135 2401
imp 2617 16656
all 16657
all 16658
= 2174 966
imp 16660 89
all 16661
imp 16662 89
imp 16663 89
imp 964 16664
imp 16665 89
imp 16666 325
imp 2617 16667
all 16668
all 16669
imp 16670 2695
imp 16671 89
imp 16672 89
imp 16659 16673
imp 16674 89
imp 16675 89
imp 16655 16676
imp 16677 89
imp 16678 89
imp 16639 16679
imp 16680 89
imp 16681 89
all 16682
imp 16683 89
imp 16684 89
all 16685
imp 16686 89
imp 16687 89
all 16688
imp 16689 89
imp 16690 89
all 16691
imp 16692 89
imp 16693 89
all 16694
imp 16695 89
imp 16696 89
all 16697
imp 16698 89
imp 16622 16699
imp 16609 16700
all 16701
all 16702
all 16703
all 16704
all 16705
all 16706
all 16707
all 16708
* 561 2174
s 16710
= 665 16711
imp 16712 89
all 16713
imp 16714 89
* 1 16711
+ 16716 112
= 13512 16717
imp 16718 89
all 16719
imp 16720 89
imp 16721 89
imp 16715 16722
imp 16723 89
= 169 16200
imp 16725 89
all 16726
imp 16727 89
+ 16205 17
= 2167 16729
imp 16730 89
all 16731
imp 16732 89
imp 16733 89
imp 16728 16734
imp 16735 89
* 168 15129
s 16737
= 767 16738
imp 16739 89
all 16740
imp 16741 89
* 1 16738
+ 16743 690
= 15463 16744
imp 16745 89
all 16746
imp 16747 89
imp 16748 89
imp 16742 16749
imp 16750 89
= 562 16239
imp 16752 89
all 16753
imp 16754 89
+ 16244 127
= 14951 16756
imp 16757 89
all 16758
imp 16759 89
imp 16760 89
imp 16755 16761
imp 16762 89
* 6 15129
s 16764
= 818 16765
imp 16766 89
all 16767
imp 16768 89
* 1 16765
+ 16770 364
= 15463 16771
imp 16772 89
all 16773
imp 16774 89
imp 16775 89
imp 16769 16776
imp 16777 89
= 665 16278
imp 16779 89
all 16780
imp 16781 89
+ 16283 112
= 14951 16783
imp 16784 89
all 16785
imp 16786 89
imp 16787 89
imp 16782 16788
imp 16789 89
imp 16790 866
imp 16791 89
imp 16792 89
imp 16778 16793
imp 16794 89
imp 16795 89
imp 817 16796
imp 16797 89
imp 16798 89
imp 16763 16799
imp 16800 89
imp 16801 89
imp 16751 16802
imp 16803 89
imp 16804 89
imp 765 16805
imp 16806 89
imp 16807 89
imp 761 16808
imp 16809 89
imp 16810 89
all 16811
imp 16812 89
imp 16813 89
all 16814
imp 16815 89
imp 16816 89
all 16817
imp 16818 89
imp 756 16819
imp 755 16820
all 16821
all 16822
imp 16823 89
imp 754 16824
imp 16825 89
imp 16826 89
imp 745 16827
imp 16828 89
imp 16829 89
imp 15132 16830
imp 16831 89
imp 16832 89
imp 735 16833
imp 16834 89
imp 2348 16835
imp 16736 16836
imp 16724 16837
imp 2121 16838
all 16839
all 16840
all 16841
all 16842
imp 15132 2532
imp 16844 89
imp 16845 89
imp 735 16846
imp 16847 89
imp 2507 16848
imp 2495 16849
imp 2483 16850
imp 2312 16851
all 16852
all 16853
all 16854
all 16855
v n40
= 1 16857
imp 737 16858
imp 736 16859
imp 16860 1944
imp 16861 89
imp 16862 89
imp 735 16863
imp 16864 89
imp 1609 16865
imp 1594 16866
imp 1579 16867
imp 2600 16868
all 16869
all 16870
all 16871
all 16872
= 7 16489
imp 16874 89
all 16875
imp 16876 89
+ 16494 5
= 15129 16878
imp 16879 89
all 16880
imp 16881 89
imp 16882 89
imp 16877 16883
imp 16884 89
imp 16885 699
imp 2617 16886
all 16887
all 16888
imp 16403 2401
imp 2617 16890
all 16891
all 16892
imp 16893 2698
imp 16894 89
imp 16895 89
imp 16889 16896
imp 16897 89
imp 16898 89
imp 16873 16899
imp 16900 89
imp 16901 89
all 16902
imp 16903 89
imp 16904 89
all 16905
imp 16906 89
imp 16907 89
all 16908
imp 16909 89
imp 16910 89
all 16911
imp 16912 89
imp 16913 89
all 16914
imp 16915 89
imp 16916 89
all 16917
imp 16918 89
imp 16856 16919
imp 16843 16920
all 16921
all 16922
all 16923
all 16924
all 16925
all 16926
all 16927
all 16928
all 16929
* 561 13512
s 16931
= 665 16932
imp 16933 89
all 16934
imp 16935 89
* 1 16932
+ 16937 112
= 13604 16938
imp 16939 89
all 16940
imp 16941 89
imp 16942 89
imp 16936 16943
imp 16944 89
= 2174 2329
imp 16946 89
all 16947
imp 16948 89
imp 16949 89
imp 2328 16950
imp 16951 89
* 168 15463
s 16953
= 767 16954
imp 16955 89
all 16956
imp 16957 89
* 1 16954
+ 16959 690
= 15781 16960
imp 16961 89
all 16962
imp 16963 89
imp 16964 89
imp 16958 16965
imp 16966 89
= 15129 794
imp 16968 89
all 16969
imp 16970 89
imp 16971 89
imp 791 16972
imp 16973 89
* 6 15463
s 16975
= 818 16976
imp 16977 89
all 16978
imp 16979 89
* 1 16976
+ 16981 364
= 15781 16982
imp 16983 89
all 16984
imp 16985 89
imp 16986 89
imp 16980 16987
imp 16988 89
= 15129 841
imp 16990 89
all 16991
imp 16992 89
imp 16993 89
imp 839 16994
imp 16995 89
imp 16996 866
imp 16997 89
imp 16998 89
imp 16989 16999
imp 17000 89
imp 17001 89
imp 817 17002
imp 17003 89
imp 17004 89
imp 16974 17005
imp 17006 89
imp 17007 89
imp 16967 17008
imp 17009 89
imp 17010 89
imp 765 17011
imp 17012 89
imp 17013 89
imp 761 17014
imp 17015 89
imp 17016 89
all 17017
imp 17018 89
imp 17019 89
all 17020
imp 17021 89
imp 17022 89
all 17023
imp 17024 89
imp 756 17025
imp 755 17026
all 17027
all 17028
imp 17029 89
imp 754 17030
imp 17031 89
imp 17032 89
imp 745 17033
imp 17034 89
imp 17035 89
imp 15466 17036
imp 17037 89
imp 17038 89
imp 735 17039
imp 17040 89
imp 2348 17041
imp 16952 17042
imp 16945 17043
imp 2121 17044
all 17045
all 17046
all 17047
all 17048
imp 15466 2532
imp 17050 89
imp 17051 89
imp 735 17052
imp 17053 89
imp 2507 17054
imp 2495 17055
imp 2483 17056
imp 2312 17057
all 17058
all 17059
all 17060
all 17061
v n41
= 1 17063
imp 737 17064
imp 736 17065
imp 17066 1944
imp 17067 89
imp 17068 89
imp 735 17069
imp 17070 89
imp 1609 17071
imp 1594 17072
imp 1579 17073
imp 2600 17074
all 17075
all 17076
all 17077
all 17078
= 7 16738
imp 17080 89
all 17081
imp 17082 89
+ 16743 5
= 15463 17084
imp 17085 89
all 17086
imp 17087 89
imp 17088 89
imp 17083 17089
imp 17090 89
imp 17091 699
imp 2617 17092
all 17093
all 17094
= 14951 927
imp 17096 89
all 17097
imp 17098 89
imp 17099 89
imp 925 17100
imp 17101 89
imp 17102 2401
imp 2617 17103
all 17104
all 17105
imp 17106 2698
imp 17107 89
imp 17108 89
imp 17095 17109
imp 17110 89
imp 17111 89
imp 17079 17112
imp 17113 89
imp 17114 89
all 17115
imp 17116 89
imp 17117 89
all 17118
imp 17119 89
imp 17120 89
all 17121
imp 17122 89
imp 17123 89
all 17124
imp 17125 89
imp 17126 89
all 17127
imp 17128 89
imp 17129 89
all 17130
imp 17131 89
imp 17062 17132
imp 17049 17133
all 17134
all 17135
all 17136
all 17137
all 17138
all 17139
all 17140
all 17141
all 17142
all 17143
* 561 13604
s 17145
= 665 17146
imp 17147 89
all 17148
imp 17149 89
* 1 17146
+ 17151 112
= 13697 17152
imp 17153 89
all 17154
imp 17155 89
imp 17156 89
imp 17150 17157
imp 17158 89
* 168 15781
s 17160
= 767 17161
imp 17162 89
all 17163
imp 17164 89
* 1 17161
+ 17166 690
= 16107 17167
imp 17168 89
all 17169
imp 17170 89
imp 17171 89
imp 17165 17172
imp 17173 89
* 6 15781
s 17175
= 818 17176
imp 17177 89
all 17178
imp 17179 89
* 1 17176
+ 17181 364
= 16107 17182
imp 17183 89
all 17184
imp 17185 89
imp 17186 89
imp 17180 17187
imp 17188 89
imp 17189 869
imp 17190 89
imp 17191 89
imp 817 17192
imp 17193 89
imp 17194 89
imp 801 17195
imp 17196 89
imp 17197 89
imp 17174 17198
imp 17199 89
imp 17200 89
imp 765 17201
imp 17202 89
imp 17203 89
imp 761 17204
imp 17205 89
imp 17206 89
all 17207
imp 17208 89
imp 17209 89
all 17210
imp 17211 89
imp 17212 89
all 17213
imp 17214 89
imp 756 17215
imp 755 17216
all 17217
all 17218
imp 17219 89
imp 754 17220
imp 17221 89
imp 17222 89
imp 745 17223
imp 17224 89
imp 17225 89
imp 15784 17226
imp 17227 89
imp 17228 89
imp 735 17229
imp 17230 89
imp 2348 17231
imp 2336 17232
imp 17159 17233
imp 2121 17234
all 17235
all 17236
all 17237
all 17238
imp 15784 2532
imp 17240 89
imp 17241 89
imp 735 17242
imp 17243 89
imp 2507 17244
imp 2495 17245
imp 2483 17246
imp 2312 17247
all 17248
all 17249
all 17250
all 17251
v n42
= 1 17253
imp 737 17254
imp 736 17255
imp 17256 1944
imp 17257 89
imp 17258 89
imp 735 17259
imp 17260 89
imp 1609 17261
imp 1594 17262
imp 1579 17263
imp 2600 17264
all 17265
all 17266
all 17267
all 17268
= 7 16954
imp 17270 89
all 17271
imp 17272 89
+ 16959 5
= 15781 17274
imp 17275 89
all 17276
imp 17277 89
imp 17278 89
imp 17273 17279
imp 17280 89
imp 17281 699
imp 2617 17282
all 17283
all 17284
imp 17285 2701
imp 17286 89
imp 17287 89
imp 17269 17288
imp 17289 89
imp 17290 89
all 17291
imp 17292 89
imp 17293 89
all 17294
imp 17295 89
imp 17296 89
all 17297
imp 17298 89
imp 17299 89
all 17300
imp 17301 89
imp 17302 89
all 17303
imp 17304 89
imp 17305 89
all 17306
imp 17307 89
imp 17252 17308
imp 17239 17309
all 17310
all 17311
all 17312
all 17313
all 17314
all 17315
all 17316
all 17317
all 17318
all 17319
all 17320
= 14951 2317
imp 17322 89
all 17323
imp 17324 89
imp 17325 89
imp 2316 17326
imp 17327 89
= 16375 777
imp 17329 89
all 17330
imp 17331 89
imp 17332 89
imp 774 17333
imp 17334 89
= 16375 826
imp 17336 89
all 17337
imp 17338 89
imp 17339 89
imp 824 17340
imp 17341 89
imp 17342 869
imp 17343 89
imp 17344 89
imp 817 17345
imp 17346 89
imp 17347 89
imp 801 17348
imp 17349 89
imp 17350 89
imp 17335 17351
imp 17352 89
imp 17353 89
imp 765 17354
imp 17355 89
imp 17356 89
imp 761 17357
imp 17358 89
imp 17359 89
all 17360
imp 17361 89
imp 17362 89
all 17363
imp 17364 89
imp 17365 89
all 17366
imp 17367 89
imp 756 17368
imp 755 17369
all 17370
all 17371
imp 17372 89
imp 754 17373
imp 17374 89
imp 17375 89
imp 745 17376
imp 17377 89
imp 17378 89
imp 16110 17379
imp 17380 89
imp 17381 89
imp 735 17382
imp 17383 89
imp 2348 17384
imp 2336 17385
imp 17328 17386
imp 2121 17387
all 17388
all 17389
all 17390
all 17391
imp 16110 2532
imp 17393 89
imp 17394 89
imp 735 17395
imp 17396 89
imp 2507 17397
imp 2495 17398
imp 2483 17399
imp 2312 17400
all 17401
all 17402
all 17403
all 17404
v n43
= 1 17406
imp 737 17407
imp 736 17408
imp 17409 1944
imp 17410 89
imp 17411 89
imp 735 17412
imp 17413 89
imp 1609 17414
imp 1594 17415
imp 1579 17416
imp 2600 17417
all 17418
all 17419
all 17420
all 17421
= 16107 2373
imp 17423 89
all 17424
imp 17425 89
imp 17426 89
imp 2371 17427
imp 17428 89
imp 17429 699
imp 2617 17430
all 17431
all 17432
imp 17433 2701
imp 17434 89
imp 17435 89
imp 17422 17436
imp 17437 89
imp 17438 89
all 17439
imp 17440 89
imp 17441 89
all 17442
imp 17443 89
imp 17444 89
all 17445
imp 17446 89
imp 17447 89
all 17448
imp 17449 89
imp 17450 89
all 17451
imp 17452 89
imp 17453 89
all 17454
imp 17455 89
imp 17405 17456
imp 17392 17457
all 17458
all 17459
all 17460
all 17461
all 17462
all 17463
all 17464
all 17465
all 17466
all 17467
all 17468
all 17469
imp 16378 906
imp 17471 89
imp 17472 89
imp 735 17473
imp 17474 89
imp 2348 17475
imp 2336 17476
imp 2324 17477
imp 2121 17478
all 17479
all 17480
all 17481
all 17482
imp 16378 2532
imp 17484 89
imp 17485 89
imp 735 17486
imp 17487 89
imp 2507 17488
imp 2495 17489
imp 2483 17490
imp 2312 17491
all 17492
all 17493
all 17494
all 17495
v n44
= 1 17497
imp 737 17498
imp 736 17499
imp 17500 1944
imp 17501 89
imp 17502 89
imp 735 17503
imp 17504 89
imp 1609 17505
imp 1594 17506
imp 1579 17507
imp 2600 17508
all 17509
all 17510
all 17511
all 17512
imp 17513 2704
imp 17514 89
imp 17515 89
all 17516
imp 17517 89
imp 17518 89
all 17519
imp 17520 89
imp 17521 89
all 17522
imp 17523 89
imp 17524 89
all 17525
imp 17526 89
imp 17527 89
all 17528
imp 17529 89
imp 17530 89
all 17531
imp 17532 89
imp 17496 17533
imp 17483 17534
all 17535
all 17536
all 17537
all 17538
all 17539
all 17540
all 17541
all 17542
all 17543
all 17544
all 17545
all 17546
all 17547
spec 2740 785 3885
spec 17548 995 17549
spec 17470 944 17550
spec 17321 937 17551
spec 17144 981 17552
spec 16930 974 17553
spec 16709 1018 17554
spec 16453 519 17555
spec 16198 512 17556
spec 15864 364 17557
spec 15559 127 17558
spec 15217 112 17559
spec 15062 17 17560
spec 14704 757 17561
spec 14441 5 17562
mp 13946 17563 3885
mp 6813 17564 3885
imp 2121 16617
all 17566
all 17567
all 17568
all 17569
s 2174
s 17571
+ 17572 1
= 17573 2759
imp 17574 89
all 17575
imp 17576 89
+ 2764 17571
= 690 17578
imp 17579 89
all 17580
imp 17581 89
imp 17582 89
imp 17577 17583
imp 17584 89
= 13716 2774
imp 17586 89
all 17587
imp 17588 89
+ 2779 13714
= 512 17590
imp 17591 89
all 17592
imp 17593 89
imp 17594 89
imp 17589 17595
imp 17596 89
+ 13529 1
= 17598 2791
imp 17599 89
all 17600
imp 17601 89
+ 2796 2184
= 127 17603
imp 17604 89
all 17605
imp 17606 89
imp 17607 89
imp 17602 17608
imp 17609 89
imp 17610 89
imp 17597 17611
imp 17612 89
imp 17613 89
imp 17585 17614
imp 17615 89
imp 17616 89
imp 379 17617
imp 17618 89
imp 17619 89
imp 17570 17620
imp 17621 89
imp 17622 89
all 17623
imp 17624 89
imp 17625 89
all 17626
imp 17627 89
imp 17628 89
all 17629
imp 17630 89
imp 17631 89
all 17632
imp 17633 89
imp 17634 89
all 17635
imp 17636 89
imp 17637 89
all 17638
imp 17639 89
imp 17640 89
all 17641
imp 17642 89
imp 17643 89
all 17644
imp 17645 89
imp 2121 16851
all 17647
all 17648
all 17649
all 17650
s 13512
s 17652
+ 17653 1
= 17654 2759
imp 17655 89
all 17656
imp 17657 89
+ 2764 17652
= 690 17659
imp 17660 89
all 17661
imp 17662 89
imp 17663 89
imp 17658 17664
imp 17665 89
= 17573 2774
imp 17667 89
all 17668
imp 17669 89
+ 2779 17571
= 512 17671
imp 17672 89
all 17673
imp 17674 89
imp 17675 89
imp 17670 17676
imp 17677 89
+ 13621 1
= 17679 2791
imp 17680 89
all 17681
imp 17682 89
+ 2796 2191
= 127 17684
imp 17685 89
all 17686
imp 17687 89
imp 17688 89
imp 17683 17689
imp 17690 89
imp 17691 89
imp 17678 17692
imp 17693 89
imp 17694 89
imp 17666 17695
imp 17696 89
imp 17697 89
imp 379 17698
imp 17699 89
imp 17700 89
imp 17651 17701
imp 17702 89
imp 17703 89
all 17704
imp 17705 89
imp 17706 89
all 17707
imp 17708 89
imp 17709 89
all 17710
imp 17711 89
imp 17712 89
all 17713
imp 17714 89
imp 17715 89
all 17716
imp 17717 89
imp 17718 89
all 17719
imp 17720 89
imp 17721 89
all 17722
imp 17723 89
imp 17724 89
all 17725
imp 17726 89
imp 2121 17057
all 17728
all 17729
all 17730
all 17731
s 13604
s 17733
+ 17734 1
= 17735 2759
imp 17736 89
all 17737
imp 17738 89
+ 2764 17733
= 690 17740
imp 17741 89
all 17742
imp 17743 89
imp 17744 89
imp 17739 17745
imp 17746 89
= 17654 2774
imp 17748 89
all 17749
imp 17750 89
+ 2779 17652
= 512 17752
imp 17753 89
all 17754
imp 17755 89
imp 17756 89
imp 17751 17757
imp 17758 89
+ 13714 1
= 17760 2791
imp 17761 89
all 17762
imp 17763 89
+ 2796 2167
= 127 17765
imp 17766 89
all 17767
imp 17768 89
imp 17769 89
imp 17764 17770
imp 17771 89
imp 17772 89
imp 17759 17773
imp 17774 89
imp 17775 89
imp 17747 17776
imp 17777 89
imp 17778 89
imp 379 17779
imp 17780 89
imp 17781 89
imp 17732 17782
imp 17783 89
imp 17784 89
all 17785
imp 17786 89
imp 17787 89
all 17788
imp 17789 89
imp 17790 89
all 17791
imp 17792 89
imp 17793 89
all 17794
imp 17795 89
imp 17796 89
all 17797
imp 17798 89
imp 17799 89
all 17800
imp 17801 89
imp 17802 89
all 17803
imp 17804 89
imp 17805 89
all 17806
imp 17807 89
imp 2121 17247
all 17809
all 17810
all 17811
all 17812
s 13697
s 17814
+ 17815 1
= 17816 2759
imp 17817 89
all 17818
imp 17819 89
+ 2764 17814
= 690 17821
imp 17822 89
all 17823
imp 17824 89
imp 17825 89
imp 17820 17826
imp 17827 89
= 17735 2774
imp 17829 89
all 17830
imp 17831 89
+ 2779 17733
= 512 17833
imp 17834 89
all 17835
imp 17836 89
imp 17837 89
imp 17832 17838
imp 17839 89
+ 17571 1
= 17841 2791
imp 17842 89
all 17843
imp 17844 89
+ 2796 2174
= 127 17846
imp 17847 89
all 17848
imp 17849 89
imp 17850 89
imp 17845 17851
imp 17852 89
imp 17853 89
imp 17840 17854
imp 17855 89
imp 17856 89
imp 17828 17857
imp 17858 89
imp 17859 89
imp 379 17860
imp 17861 89
imp 17862 89
imp 17813 17863
imp 17864 89
imp 17865 89
all 17866
imp 17867 89
imp 17868 89
all 17869
imp 17870 89
imp 17871 89
all 17872
imp 17873 89
imp 17874 89
all 17875
imp 17876 89
imp 17877 89
all 17878
imp 17879 89
imp 17880 89
all 17881
imp 17882 89
imp 17883 89
all 17884
imp 17885 89
imp 17886 89
all 17887
imp 17888 89
imp 2121 17400
all 17890
all 17891
all 17892
all 17893
s 14951
s 17895
+ 17896 1
= 17897 2759
imp 17898 89
all 17899
imp 17900 89
+ 2764 17895
= 690 17902
imp 17903 89
all 17904
imp 17905 89
imp 17906 89
imp 17901 17907
imp 17908 89
= 17816 2774
imp 17910 89
all 17911
imp 17912 89
+ 2779 17814
= 512 17914
imp 17915 89
all 17916
imp 17917 89
imp 17918 89
imp 17913 17919
imp 17920 89
+ 17652 1
= 17922 2791
imp 17923 89
all 17924
imp 17925 89
+ 2796 13512
= 127 17927
imp 17928 89
all 17929
imp 17930 89
imp 17931 89
imp 17926 17932
imp 17933 89
imp 17934 89
imp 17921 17935
imp 17936 89
imp 17937 89
imp 17909 17938
imp 17939 89
imp 17940 89
imp 379 17941
imp 17942 89
imp 17943 89
imp 17894 17944
imp 17945 89
imp 17946 89
all 17947
imp 17948 89
imp 17949 89
all 17950
imp 17951 89
imp 17952 89
all 17953
imp 17954 89
imp 17955 89
all 17956
imp 17957 89
imp 17958 89
all 17959
imp 17960 89
imp 17961 89
all 17962
imp 17963 89
imp 17964 89
all 17965
imp 17966 89
imp 17967 89
all 17968
imp 17969 89
imp 2121 17491
all 17971
all 17972
all 17973
all 17974
s 15129
s 17976
+ 17977 1
= 17978 2759
imp 17979 89
all 17980
imp 17981 89
+ 2764 17976
= 690 17983
imp 17984 89
all 17985
imp 17986 89
imp 17987 89
imp 17982 17988
imp 17989 89
= 17897 2774
imp 17991 89
all 17992
imp 17993 89
+ 2779 17895
= 512 17995
imp 17996 89
all 17997
imp 17998 89
imp 17999 89
imp 17994 18000
imp 18001 89
+ 17733 1
= 18003 2791
imp 18004 89
all 18005
imp 18006 89
+ 2796 13604
= 127 18008
imp 18009 89
all 18010
imp 18011 89
imp 18012 89
imp 18007 18013
imp 18014 89
imp 18015 89
imp 18002 18016
imp 18017 89
imp 18018 89
imp 17990 18019
imp 18020 89
imp 18021 89
imp 379 18022
imp 18023 89
imp 18024 89
imp 17975 18025
imp 18026 89
imp 18027 89
all 18028
imp 18029 89
imp 18030 89
all 18031
imp 18032 89
imp 18033 89
all 18034
imp 18035 89
imp 18036 89
all 18037
imp 18038 89
imp 18039 89
all 18040
imp 18041 89
imp 18042 89
all 18043
imp 18044 89
imp 18045 89
all 18046
imp 18047 89
imp 18048 89
all 18049
imp 18050 89
+ 2184 738
s 18052
= 562 18053
imp 18054 89
all 18055
imp 18056 89
imp 18057 15792
all 18058
all 18059
all 18060
all 18061
+ 768 944
s 18063
* 18064 364
s 18065
= 17816 18066
imp 18067 89
all 18068
imp 18069 89
* 1 18066
+ 18071 17814
= 512 18072
imp 18073 89
all 18074
imp 18075 89
imp 18076 89
imp 18070 18077
imp 18078 89
* 18064 112
s 18080
= 17735 18081
imp 18082 89
all 18083
imp 18084 89
* 1 18081
+ 18086 17733
= 127 18087
imp 18088 89
all 18089
imp 18090 89
imp 18091 89
imp 18085 18092
imp 18093 89
* 18064 5
s 18095
= 17841 18096
imp 18097 89
all 18098
imp 18099 89
* 1 18096
+ 18101 2174
= 17 18102
imp 18103 89
all 18104
imp 18105 89
imp 18106 89
imp 18100 18107
imp 18108 89
imp 18109 89
imp 18094 18110
imp 18111 89
imp 18112 89
imp 18079 18113
imp 18114 89
imp 18115 89
imp 18062 18116
imp 18117 89
imp 18118 89
all 18119
imp 18120 89
imp 18121 89
all 18122
imp 18123 89
imp 18124 89
all 18125
imp 18126 89
imp 18127 89
all 18128
imp 18129 89
imp 18130 89
all 18131
imp 18132 89
imp 18133 89
all 18134
= 13437 0
= 768 13360
imp 18136 18137
= 13437 51
= 13359 0
= 768 2184
imp 18140 18141
imp 18139 18142
= 13437 742
= 768 0
imp 18140 18145
imp 18144 18146
= 747 13529
imp 18148 89
all 18149
imp 18150 89
= 768 51
imp 18140 18152
imp 18151 18153
= 13621 6
= 13529 193
+ 792 937
= 169 18157
imp 18158 89
all 18159
imp 18160 89
= 7 18157
imp 18162 89
all 18163
imp 18164 89
= 17735 1851
imp 18166 89
all 18167
imp 18168 89
+ 1856 17733
= 974 18170
imp 18171 89
all 18172
imp 18173 89
imp 18174 89
imp 18169 18175
imp 18176 89
= 562 6993
imp 18178 89
all 18179
imp 18180 89
+ 6998 127
= 757 18182
imp 18183 89
all 18184
imp 18185 89
imp 18186 89
imp 18181 18187
imp 18188 89
= 17760 7159
imp 18190 89
all 18191
imp 18192 89
+ 7164 2167
= 519 18194
imp 18195 89
all 18196
imp 18197 89
imp 18198 89
imp 18193 18199
imp 18200 89
imp 18201 89
imp 7157 18202
imp 18203 89
imp 18204 89
imp 9399 18205
imp 18206 89
imp 18207 89
imp 7133 18208
imp 18209 89
imp 18210 89
imp 18189 18211
imp 18212 89
imp 18213 89
imp 18177 18214
imp 18215 89
imp 18216 89
imp 18165 18217
imp 18218 89
imp 18219 89
imp 18161 18220
imp 18221 89
imp 18222 89
all 18223
imp 18224 89
imp 18225 89
all 18226
imp 18227 89
imp 18228 89
all 18229
imp 18230 89
imp 18156 18231
imp 18155 18232
all 18233
all 18234
imp 18235 89
imp 18154 18236
imp 18237 89
imp 18238 89
imp 18147 18239
imp 18240 89
imp 18241 89
imp 18143 18242
imp 18243 89
imp 18244 89
imp 18138 18245
imp 18246 89
= 562 18157
imp 18248 89
all 18249
imp 18250 89
imp 13607 10122
imp 18252 89
imp 18253 89
imp 735 18254
imp 18255 89
imp 10021 18256
imp 10006 18257
imp 9991 18258
imp 18251 18259
all 18260
all 18261
all 18262
all 18263
= 13529 0
= 1 13438
imp 18265 18266
= 13529 51
imp 18136 7600
imp 18268 18269
= 13529 742
imp 18136 191
imp 18271 18272
= 747 13621
imp 18274 89
all 18275
imp 18276 89
imp 18136 752
imp 18277 18278
= 13714 6
= 13621 193
= 169 18063
imp 18282 89
all 18283
imp 18284 89
= 7 18063
imp 18286 89
all 18287
imp 18288 89
= 17816 1509
imp 18290 89
all 18291
imp 18292 89
+ 1514 17814
= 981 18294
imp 18295 89
all 18296
imp 18297 89
imp 18298 89
imp 18293 18299
imp 18300 89
= 818 7245
imp 18302 89
all 18303
imp 18304 89
+ 7250 364
= 981 18306
imp 18307 89
all 18308
imp 18309 89
imp 18310 89
imp 18305 18311
imp 18312 89
= 850 2759
imp 18314 89
all 18315
imp 18316 89
+ 2764 512
= 690 18318
imp 18319 89
all 18320
imp 18321 89
imp 18322 89
imp 18317 18323
imp 18324 89
imp 18325 89
imp 7273 18326
imp 18327 89
imp 18328 89
imp 18313 18329
imp 18330 89
imp 18331 89
imp 7243 18332
imp 18333 89
imp 18334 89
imp 7231 18335
imp 18336 89
imp 18337 89
imp 18301 18338
imp 18339 89
imp 18340 89
imp 18289 18341
imp 18342 89
imp 18343 89
imp 18285 18344
imp 18345 89
imp 18346 89
all 18347
imp 18348 89
imp 18349 89
all 18350
imp 18351 89
imp 18352 89
all 18353
imp 18354 89
imp 18281 18355
imp 18280 18356
all 18357
all 18358
imp 18359 89
imp 18279 18360
imp 18361 89
imp 18362 89
imp 18273 18363
imp 18364 89
imp 18365 89
imp 18270 18366
imp 18367 89
imp 18368 89
imp 18267 18369
imp 18370 89
+ 2191 808
s 18372
= 562 18373
imp 18374 89
all 18375
imp 18376 89
imp 18377 16118
all 18378
all 18379
all 18380
all 18381
+ 775 995
s 18383
* 18384 364
s 18385
= 17897 18386
imp 18387 89
all 18388
imp 18389 89
* 1 18386
+ 18391 17895
= 512 18392
imp 18393 89
all 18394
imp 18395 89
imp 18396 89
imp 18390 18397
imp 18398 89
* 18384 112
s 18400
= 17816 18401
imp 18402 89
all 18403
imp 18404 89
* 1 18401
+ 18406 17814
= 127 18407
imp 18408 89
all 18409
imp 18410 89
imp 18411 89
imp 18405 18412
imp 18413 89
* 18384 5
s 18415
= 2002 18416
imp 18417 89
all 18418
imp 18419 89
* 1 18416
+ 18421 519
= 17 18422
imp 18423 89
all 18424
imp 18425 89
imp 18426 89
imp 18420 18427
imp 18428 89
imp 18429 89
imp 18414 18430
imp 18431 89
imp 18432 89
imp 18399 18433
imp 18434 89
imp 18435 89
imp 18382 18436
imp 18437 89
imp 18438 89
all 18439
imp 18440 89
imp 18441 89
all 18442
imp 18443 89
imp 18444 89
all 18445
imp 18446 89
imp 18447 89
all 18448
imp 18449 89
imp 18450 89
all 18451
imp 18452 89
imp 18453 89
all 18454
imp 18455 89
imp 18371 18456
imp 18264 18457
= 562 18063
imp 18459 89
all 18460
imp 18461 89
imp 18462 13708
all 18463
all 18464
all 18465
all 18466
= 13621 0
imp 18468 734
= 13621 51
imp 18470 13344
= 13621 742
imp 18472 744
= 747 13714
imp 18474 89
all 18475
imp 18476 89
imp 18477 753
= 17571 6
= 169 18383
imp 18480 89
all 18481
imp 18482 89
= 7 18383
imp 18484 89
all 18485
imp 18486 89
= 17897 1072
imp 18488 89
all 18489
imp 18490 89
+ 1077 17895
= 937 18492
imp 18493 89
all 18494
imp 18495 89
imp 18496 89
imp 18491 18497
imp 18498 89
= 850 7032
imp 18500 89
all 18501
imp 18502 89
+ 7037 512
= 757 18504
imp 18505 89
all 18506
imp 18507 89
imp 18508 89
imp 18503 18509
imp 18510 89
imp 18511 89
imp 7030 18512
imp 18513 89
imp 18514 89
imp 7018 18515
imp 18516 89
imp 18517 89
imp 7006 18518
imp 18519 89
imp 18520 89
imp 6991 18521
imp 18522 89
imp 18523 89
imp 18499 18524
imp 18525 89
imp 18526 89
imp 18487 18527
imp 18528 89
imp 18529 89
imp 18483 18530
imp 18531 89
imp 18532 89
all 18533
imp 18534 89
imp 18535 89
all 18536
imp 18537 89
imp 18538 89
all 18539
imp 18540 89
imp 756 18541
imp 18479 18542
all 18543
all 18544
imp 18545 89
imp 18478 18546
imp 18547 89
imp 18548 89
imp 18473 18549
imp 18550 89
imp 18551 89
imp 18471 18552
imp 18553 89
imp 18554 89
imp 18469 18555
imp 18556 89
+ 2167 785
s 18558
= 562 18559
imp 18560 89
all 18561
imp 18562 89
imp 18563 16386
all 18564
all 18565
all 18566
all 18567
+ 1253 1002
s 18569
* 18570 364
s 18571
= 17978 18572
imp 18573 89
all 18574
imp 18575 89
* 1 18572
+ 18577 17976
= 512 18578
imp 18579 89
all 18580
imp 18581 89
imp 18582 89
imp 18576 18583
imp 18584 89
* 18570 112
s 18586
= 767 18587
imp 18588 89
all 18589
imp 18590 89
* 1 18587
+ 18592 690
= 127 18593
imp 18594 89
all 18595
imp 18596 89
imp 18597 89
imp 18591 18598
imp 18599 89
* 18570 5
s 18601
= 2002 18602
imp 18603 89
all 18604
imp 18605 89
* 1 18602
+ 18607 519
= 17 18608
imp 18609 89
all 18610
imp 18611 89
imp 18612 89
imp 18606 18613
imp 18614 89
imp 18615 89
imp 18600 18616
imp 18617 89
imp 18618 89
imp 18585 18619
imp 18620 89
imp 18621 89
imp 18568 18622
imp 18623 89
imp 18624 89
all 18625
imp 18626 89
imp 18627 89
all 18628
imp 18629 89
imp 18630 89
all 18631
imp 18632 89
imp 18633 89
all 18634
imp 18635 89
imp 18636 89
all 18637
imp 18638 89
imp 18639 89
all 18640
imp 18641 89
imp 18557 18642
imp 18467 18643
all 18644
= 562 18383
imp 18646 89
all 18647
imp 18648 89
imp 14954 14225
imp 18650 89
imp 18651 89
imp 735 18652
imp 18653 89
imp 14112 18654
imp 14100 18655
imp 14088 18656
imp 18649 18657
all 18658
all 18659
all 18660
all 18661
= 169 18569
imp 18663 89
all 18664
imp 18665 89
= 7 18569
imp 18667 89
all 18668
imp 18669 89
= 767 1547
imp 18671 89
all 18672
imp 18673 89
+ 1552 690
= 944 18675
imp 18676 89
all 18677
imp 18678 89
imp 18679 89
imp 18674 18680
imp 18681 89
imp 18682 9829
imp 18683 89
imp 18684 89
imp 18670 18685
imp 18686 89
imp 18687 89
imp 18666 18688
imp 18689 89
imp 18690 89
all 18691
imp 18692 89
imp 18693 89
all 18694
imp 18695 89
imp 18696 89
all 18697
imp 18698 89
imp 756 18699
imp 755 18700
all 18701
all 18702
imp 18703 89
imp 754 18704
imp 18705 89
imp 18706 89
imp 745 18707
imp 18708 89
imp 18709 89
imp 13423 18710
imp 18711 89
imp 18712 89
imp 735 18713
imp 18714 89
+ 2174 792
s 18716
= 562 18717
imp 18718 89
all 18719
imp 18720 89
imp 18721 16634
all 18722
all 18723
all 18724
all 18725
+ 1260 958
s 18727
* 18728 364
s 18729
= 1969 18730
imp 18731 89
all 18732
imp 18733 89
* 1 18730
+ 18735 757
= 512 18736
imp 18737 89
all 18738
imp 18739 89
imp 18740 89
imp 18734 18741
imp 18742 89
* 18728 112
s 18744
= 767 18745
imp 18746 89
all 18747
imp 18748 89
* 1 18745
+ 18750 690
= 127 18751
imp 18752 89
all 18753
imp 18754 89
imp 18755 89
imp 18749 18756
imp 18757 89
* 18728 5
s 18759
= 2002 18760
imp 18761 89
all 18762
imp 18763 89
* 1 18760
+ 18765 519
= 17 18766
imp 18767 89
all 18768
imp 18769 89
imp 18770 89
imp 18764 18771
imp 18772 89
imp 18773 89
imp 18758 18774
imp 18775 89
imp 18776 89
imp 18743 18777
imp 18778 89
imp 18779 89
imp 18726 18780
imp 18781 89
imp 18782 89
all 18783
imp 18784 89
imp 18785 89
all 18786
imp 18787 89
imp 18788 89
all 18789
imp 18790 89
imp 18791 89
all 18792
imp 18793 89
imp 18794 89
all 18795
imp 18796 89
imp 18797 89
all 18798
imp 18799 89
imp 18715 18800
imp 18662 18801
all 18802
all 18803
imp 15132 1768
imp 18805 89
imp 18806 89
imp 735 18807
imp 18808 89
imp 1655 18809
imp 1643 18810
imp 1628 18811
imp 1204 18812
all 18813
all 18814
all 18815
all 18816
imp 1954 16868
all 18818
all 18819
all 18820
all 18821
imp 18822 2024
imp 18823 89
imp 18824 89
all 18825
imp 18826 89
imp 18827 89
all 18828
imp 18829 89
imp 18830 89
all 18831
imp 18832 89
imp 18833 89
all 18834
imp 18835 89
imp 18836 89
all 18837
imp 18838 89
imp 18839 89
all 18840
imp 18841 89
imp 13799 18842
imp 18817 18843
all 18844
all 18845
all 18846
+ 995 519
= 974 1648
imp 18849 89
all 18850
imp 18851 89
imp 18852 89
imp 1647 18853
imp 18854 89
= 1002 1684
imp 18856 89
all 18857
imp 18858 89
imp 18859 89
imp 1683 18860
imp 18861 89
= 1002 1720
imp 18863 89
all 18864
imp 18865 89
imp 18866 89
imp 1719 18867
imp 18868 89
imp 18869 89
imp 8973 18870
imp 18871 89
imp 18872 89
imp 8961 18873
imp 18874 89
imp 18875 89
imp 18862 18876
imp 18877 89
imp 18878 89
imp 8937 18879
imp 18880 89
imp 18881 89
imp 8925 18882
imp 18883 89
imp 18884 89
imp 765 18885
imp 18886 89
imp 18887 89
imp 761 18888
imp 18889 89
imp 18890 89
all 18891
imp 18892 89
imp 18893 89
all 18894
imp 18895 89
imp 18896 89
all 18897
imp 18898 89
imp 756 18899
imp 755 18900
all 18901
all 18902
imp 18903 89
imp 754 18904
imp 18905 89
imp 18906 89
imp 745 18907
imp 18908 89
imp 18909 89
imp 15466 18910
imp 18911 89
imp 18912 89
imp 735 18913
imp 18914 89
imp 18855 18915
imp 8898 18916
imp 8886 18917
imp 1204 18918
all 18919
all 18920
all 18921
all 18922
= 981 1857
imp 18924 89
all 18925
imp 18926 89
imp 18927 89
imp 1855 18928
imp 18929 89
= 981 1896
imp 18931 89
all 18932
imp 18933 89
imp 18934 89
imp 1894 18935
imp 18936 89
imp 18937 89
imp 10081 18938
imp 18939 89
imp 18940 89
imp 10069 18941
imp 18942 89
imp 18943 89
imp 18930 18944
imp 18945 89
imp 18946 89
imp 10045 18947
imp 18948 89
imp 18949 89
imp 10033 18950
imp 18951 89
imp 18952 89
imp 765 18953
imp 18954 89
imp 18955 89
imp 761 18956
imp 18957 89
imp 18958 89
all 18959
imp 18960 89
imp 18961 89
all 18962
imp 18963 89
imp 18964 89
all 18965
imp 18966 89
imp 756 18967
imp 755 18968
all 18969
all 18970
imp 18971 89
imp 754 18972
imp 18973 89
imp 18974 89
imp 745 18975
imp 18976 89
imp 18977 89
imp 13607 18978
imp 18979 89
imp 18980 89
imp 735 18981
imp 18982 89
imp 1954 17074
all 18984
all 18985
all 18986
all 18987
imp 18988 2024
imp 18989 89
imp 18990 89
all 18991
imp 18992 89
imp 18993 89
all 18994
imp 18995 89
imp 18996 89
all 18997
imp 18998 89
imp 18999 89
all 19000
imp 19001 89
imp 19002 89
all 19003
imp 19004 89
imp 19005 89
all 19006
imp 19007 89
imp 18983 19008
imp 18923 19009
all 19010
all 19011
all 19012
all 19013
imp 1449 1728
imp 19015 89
imp 19016 89
imp 1437 19017
imp 19018 89
imp 19019 89
imp 1691 19020
imp 19021 89
imp 19022 89
imp 1413 19023
imp 19024 89
imp 19025 89
imp 1401 19026
imp 19027 89
imp 19028 89
imp 765 19029
imp 19030 89
imp 19031 89
imp 761 19032
imp 19033 89
imp 19034 89
all 19035
imp 19036 89
imp 19037 89
all 19038
imp 19039 89
imp 19040 89
all 19041
imp 19042 89
imp 756 19043
imp 755 19044
all 19045
all 19046
imp 19047 89
imp 754 19048
imp 19049 89
imp 19050 89
imp 745 19051
imp 19052 89
imp 19053 89
imp 15784 19054
imp 19055 89
imp 19056 89
imp 735 19057
imp 19058 89
imp 1655 19059
imp 8793 19060
imp 8781 19061
imp 1204 19062
all 19063
all 19064
all 19065
all 19066
imp 1115 1904
imp 19068 89
imp 19069 89
imp 1100 19070
imp 19071 89
imp 19072 89
imp 1864 19073
imp 19074 89
imp 19075 89
imp 1070 19076
imp 19077 89
imp 19078 89
imp 1055 19079
imp 19080 89
imp 19081 89
imp 765 19082
imp 19083 89
imp 19084 89
imp 761 19085
imp 19086 89
imp 19087 89
all 19088
imp 19089 89
imp 19090 89
all 19091
imp 19092 89
imp 19093 89
all 19094
imp 19095 89
imp 756 19096
imp 755 19097
all 19098
all 19099
imp 19100 89
imp 754 19101
imp 19102 89
imp 19103 89
imp 745 19104
imp 19105 89
imp 19106 89
imp 13700 19107
imp 19108 89
imp 19109 89
imp 735 19110
imp 19111 89
imp 1954 17264
all 19113
all 19114
all 19115
all 19116
imp 19117 2024
imp 19118 89
imp 19119 89
all 19120
imp 19121 89
imp 19122 89
all 19123
imp 19124 89
imp 19125 89
all 19126
imp 19127 89
imp 19128 89
all 19129
imp 19130 89
imp 19131 89
all 19132
imp 19133 89
imp 19134 89
all 19135
imp 19136 89
imp 19112 19137
imp 19067 19138
all 19139
all 19140
all 19141
all 19142
all 19143
= 995 1636
imp 19145 89
all 19146
imp 19147 89
imp 19148 89
imp 1634 19149
imp 19150 89
= 785 1672
imp 19152 89
all 19153
imp 19154 89
imp 19155 89
imp 1671 19156
imp 19157 89
= 785 1708
imp 19159 89
all 19160
imp 19161 89
imp 19162 89
imp 1707 19163
imp 19164 89
imp 19165 1728
imp 19166 89
imp 19167 89
imp 8626 19168
imp 19169 89
imp 19170 89
imp 1691 19171
imp 19172 89
imp 19173 89
imp 19158 19174
imp 19175 89
imp 19176 89
imp 8590 19177
imp 19178 89
imp 19179 89
imp 765 19180
imp 19181 89
imp 19182 89
imp 761 19183
imp 19184 89
imp 19185 89
all 19186
imp 19187 89
imp 19188 89
all 19189
imp 19190 89
imp 19191 89
all 19192
imp 19193 89
imp 756 19194
imp 755 19195
all 19196
all 19197
imp 19198 89
imp 754 19199
imp 19200 89
imp 19201 89
imp 745 19202
imp 19203 89
imp 19204 89
imp 16110 19205
imp 19206 89
imp 19207 89
imp 735 19208
imp 19209 89
imp 1655 19210
imp 19151 19211
imp 8548 19212
imp 1204 19213
all 19214
all 19215
all 19216
all 19217
= 1002 1842
imp 19219 89
all 19220
imp 19221 89
imp 19222 89
imp 1841 19223
imp 19224 89
= 1002 1881
imp 19226 89
all 19227
imp 19228 89
imp 19229 89
imp 1880 19230
imp 19231 89
imp 19232 1904
imp 19233 89
imp 19234 89
imp 14160 19235
imp 19236 89
imp 19237 89
imp 1864 19238
imp 19239 89
imp 19240 89
imp 19225 19241
imp 19242 89
imp 19243 89
imp 14124 19244
imp 19245 89
imp 19246 89
imp 765 19247
imp 19248 89
imp 19249 89
imp 761 19250
imp 19251 89
imp 19252 89
all 19253
imp 19254 89
imp 19255 89
all 19256
imp 19257 89
imp 19258 89
all 19259
imp 19260 89
imp 756 19261
imp 755 19262
all 19263
all 19264
imp 19265 89
imp 754 19266
imp 19267 89
imp 19268 89
imp 745 19269
imp 19270 89
imp 19271 89
imp 14954 19272
imp 19273 89
imp 19274 89
imp 735 19275
imp 19276 89
imp 1954 17417
all 19278
all 19279
all 19280
all 19281
imp 19282 2024
imp 19283 89
imp 19284 89
all 19285
imp 19286 89
imp 19287 89
all 19288
imp 19289 89
imp 19290 89
all 19291
imp 19292 89
imp 19293 89
all 19294
imp 19295 89
imp 19296 89
all 19297
imp 19298 89
imp 19299 89
all 19300
imp 19301 89
imp 19277 19302
imp 19218 19303
all 19304
all 19305
all 19306
all 19307
all 19308
all 19309
imp 833 1731
imp 19311 89
imp 19312 89
imp 1691 19313
imp 19314 89
imp 19315 89
imp 1679 19316
imp 19317 89
imp 19318 89
imp 784 19319
imp 19320 89
imp 19321 89
imp 765 19322
imp 19323 89
imp 19324 89
imp 761 19325
imp 19326 89
imp 19327 89
all 19328
imp 19329 89
imp 19330 89
all 19331
imp 19332 89
imp 19333 89
all 19334
imp 19335 89
imp 756 19336
imp 755 19337
all 19338
all 19339
imp 19340 89
imp 754 19341
imp 19342 89
imp 19343 89
imp 745 19344
imp 19345 89
imp 19346 89
imp 16378 19347
imp 19348 89
imp 19349 89
imp 735 19350
imp 19351 89
imp 1655 19352
imp 1643 19353
imp 2324 19354
imp 1204 19355
all 19356
all 19357
all 19358
all 19359
imp 1703 1907
imp 19361 89
imp 19362 89
imp 1864 19363
imp 19364 89
imp 19365 89
imp 1849 19366
imp 19367 89
imp 19368 89
imp 1667 19369
imp 19370 89
imp 19371 89
imp 765 19372
imp 19373 89
imp 19374 89
imp 761 19375
imp 19376 89
imp 19377 89
all 19378
imp 19379 89
imp 19380 89
all 19381
imp 19382 89
imp 19383 89
all 19384
imp 19385 89
imp 756 19386
imp 755 19387
all 19388
all 19389
imp 19390 89
imp 754 19391
imp 19392 89
imp 19393 89
imp 745 19394
imp 19395 89
imp 19396 89
imp 15132 19397
imp 19398 89
imp 19399 89
imp 735 19400
imp 19401 89
imp 1954 17508
all 19403
all 19404
all 19405
all 19406
imp 19407 2024
imp 19408 89
imp 19409 89
all 19410
imp 19411 89
imp 19412 89
all 19413
imp 19414 89
imp 19415 89
all 19416
imp 19417 89
imp 19418 89
all 19419
imp 19420 89
imp 19421 89
all 19422
imp 19423 89
imp 19424 89
all 19425
imp 19426 89
imp 19402 19427
imp 19360 19428
all 19429
all 19430
all 19431
all 19432
all 19433
all 19434
all 19435
= 808 1621
imp 19437 89
all 19438
imp 19439 89
imp 19440 89
imp 1619 19441
imp 19442 89
= 1253 1660
imp 19444 89
all 19445
imp 19446 89
imp 19447 89
imp 1659 19448
imp 19449 89
= 1253 1696
imp 19451 89
all 19452
imp 19453 89
imp 19454 89
imp 1695 19455
imp 19456 89
imp 19457 1731
imp 19458 89
imp 19459 89
imp 1691 19460
imp 19461 89
imp 19462 89
imp 1679 19463
imp 19464 89
imp 19465 89
imp 19450 19466
imp 19467 89
imp 19468 89
imp 765 19469
imp 19470 89
imp 19471 89
imp 761 19472
imp 19473 89
imp 19474 89
all 19475
imp 19476 89
imp 19477 89
all 19478
imp 19479 89
imp 19480 89
all 19481
imp 19482 89
imp 756 19483
imp 755 19484
all 19485
all 19486
imp 19487 89
imp 754 19488
imp 19489 89
imp 19490 89
imp 745 19491
imp 19492 89
imp 19493 89
imp 16626 19494
imp 19495 89
imp 19496 89
imp 735 19497
imp 19498 89
imp 1655 19499
imp 1643 19500
imp 19443 19501
imp 1204 19502
all 19503
all 19504
all 19505
all 19506
= 785 1830
imp 19508 89
all 19509
imp 19510 89
imp 19511 89
imp 1829 19512
imp 19513 89
= 785 1869
imp 19515 89
all 19516
imp 19517 89
imp 19518 89
imp 1868 19519
imp 19520 89
imp 19521 1907
imp 19522 89
imp 19523 89
imp 1864 19524
imp 19525 89
imp 19526 89
imp 1849 19527
imp 19528 89
imp 19529 89
imp 19514 19530
imp 19531 89
imp 19532 89
imp 765 19533
imp 19534 89
imp 19535 89
imp 761 19536
imp 19537 89
imp 19538 89
all 19539
imp 19540 89
imp 19541 89
all 19542
imp 19543 89
imp 19544 89
all 19545
imp 19546 89
imp 756 19547
imp 755 19548
all 19549
all 19550
imp 19551 89
imp 754 19552
imp 19553 89
imp 19554 89
imp 745 19555
imp 19556 89
imp 19557 89
imp 15466 19558
imp 19559 89
imp 19560 89
imp 735 19561
imp 19562 89
v n45
= 1 19564
imp 737 19565
imp 736 19566
imp 19567 1944
imp 19568 89
imp 19569 89
imp 735 19570
imp 19571 89
imp 1609 19572
imp 1594 19573
imp 1579 19574
imp 1954 19575
all 19576
all 19577
all 19578
all 19579
imp 19580 2024
imp 19581 89
imp 19582 89
all 19583
imp 19584 89
imp 19585 89
all 19586
imp 19587 89
imp 19588 89
all 19589
imp 19590 89
imp 19591 89
all 19592
imp 19593 89
imp 19594 89
all 19595
imp 19596 89
imp 19597 89
all 19598
imp 19599 89
imp 19563 19600
imp 19507 19601
all 19602
all 19603
all 19604
all 19605
all 19606
all 19607
all 19608
all 19609
imp 16860 1768
imp 19611 89
imp 19612 89
imp 735 19613
imp 19614 89
imp 1655 19615
imp 1643 19616
imp 1628 19617
imp 1204 19618
all 19619
all 19620
all 19621
all 19622
v n46
= 1 19624
imp 737 19625
imp 736 19626
imp 19627 1944
imp 19628 89
imp 19629 89
imp 735 19630
imp 19631 89
imp 1609 19632
imp 1594 19633
imp 1579 19634
imp 1954 19635
all 19636
all 19637
all 19638
all 19639
imp 19640 2024
imp 19641 89
imp 19642 89
all 19643
imp 19644 89
imp 19645 89
all 19646
imp 19647 89
imp 19648 89
all 19649
imp 19650 89
imp 19651 89
all 19652
imp 19653 89
imp 19654 89
all 19655
imp 19656 89
imp 19657 89
all 19658
imp 19659 89
imp 15789 19660
imp 19623 19661
all 19662
all 19663
all 19664
all 19665
all 19666
all 19667
all 19668
all 19669
all 19670
spec 2056 2184 3885
spec 19671 364 19672
spec 19610 127 19673
spec 19436 112 19674
spec 19310 17 19675
spec 19144 5 19676
spec 19014 1 19677
spec 18847 18848 19678
spec 18804 13437 19679
spec 18645 13359 19680
spec 18458 768 19681
mp 13807 19682 3885
= 0 13437
= 216 13529
imp 19685 89
all 19686
imp 19687 89
imp 229 10288
spec 189 0 3885
spec 19689 13437 19690
spec 220 1260 3885
mp 19688 19691 19692
= 1 13529
refl 13437
law 19695
subst 19694 13437 0 3885 19696
mp 19684 19693 19697
intro 19698
dne 19699
intro 19700
mp 18138 3885 19701
= 0 13359
= 216 13437
imp 19704 89
all 19705
imp 19706 89
spec 19689 13359 19690
spec 220 1253 3885
mp 19707 19708 19709
= 1 13437
refl 13359
law 19712
subst 19711 13359 0 3885 19713
mp 19703 19710 19714
intro 19715
dne 19716
intro 19717
intro 19718
mp 18143 3885 19719
mp 18147 3885 19719
mp 18154 3885 19719
= 169 13790
imp 19723 89
all 19724
imp 19725 89
= 7 13790
imp 19727 89
all 19728
imp 19729 89
= 17654 1528
imp 19731 89
all 19732
imp 19733 89
+ 1533 17652
= 1018 19735
imp 19736 89
all 19737
imp 19738 89
imp 19739 89
imp 19734 19740
imp 19741 89
= 17760 381
imp 19743 89
all 19744
imp 19745 89
+ 2393 2167
= 512 19747
imp 19748 89
all 19749
imp 19750 89
imp 19751 89
imp 19746 19752
imp 19753 89
= 17760 2759
imp 19755 89
all 19756
imp 19757 89
+ 2764 2167
= 690 19759
imp 19760 89
all 19761
imp 19762 89
imp 19763 89
imp 19758 19764
imp 19765 89
= 17679 2774
imp 19767 89
all 19768
imp 19769 89
+ 2779 2191
= 512 19771
imp 19772 89
all 19773
imp 19774 89
imp 19775 89
imp 19770 19776
imp 19777 89
imp 19778 89
imp 19766 19779
imp 19780 89
imp 19781 89
imp 9429 19782
imp 19783 89
imp 19784 89
imp 19754 19785
imp 19786 89
imp 19787 89
imp 7243 19788
imp 19789 89
imp 19790 89
imp 19742 19791
imp 19792 89
imp 19793 89
imp 19730 19794
imp 19795 89
imp 19796 89
imp 19726 19797
imp 19798 89
imp 19799 89
all 19800
imp 19801 89
imp 19802 89
all 19803
imp 19804 89
spec 18229 1260 3885
+ 808 974
= 6597 19807
imp 19808 89
all 19809
imp 19810 89
= 7 19807
imp 19812 89
all 19813
imp 19814 89
* 6535 690
s 19816
= 17573 19817
imp 19818 89
all 19819
imp 19820 89
* 1 19817
+ 19822 17571
= 757 19823
imp 19824 89
all 19825
imp 19826 89
imp 19827 89
imp 19821 19828
imp 19829 89
* 6535 512
s 19831
= 169 19832
imp 19833 89
all 19834
imp 19835 89
* 1 19832
+ 19837 17
= 519 19838
imp 19839 89
all 19840
imp 19841 89
imp 19842 89
imp 19836 19843
imp 19844 89
* 6535 127
s 19846
= 17679 19847
imp 19848 89
all 19849
imp 19850 89
* 1 19847
+ 19852 2191
= 364 19853
imp 19854 89
all 19855
imp 19856 89
imp 19857 89
imp 19851 19858
imp 19859 89
= 17679 7159
imp 19861 89
all 19862
imp 19863 89
+ 7164 2191
= 519 19865
imp 19866 89
all 19867
imp 19868 89
imp 19869 89
imp 19864 19870
imp 19871 89
= 17598 425
imp 19873 89
all 19874
imp 19875 89
* 1 425
+ 19877 2184
= 364 19878
imp 19879 89
all 19880
imp 19881 89
imp 19882 89
imp 19876 19883
imp 19884 89
imp 19885 89
imp 19872 19886
imp 19887 89
imp 19888 89
imp 7157 19889
imp 19890 89
imp 19891 89
imp 19860 19892
imp 19893 89
imp 19894 89
imp 19845 19895
imp 19896 89
imp 19897 89
imp 19830 19898
imp 19899 89
imp 19900 89
imp 19815 19901
imp 19902 89
imp 19903 89
imp 19811 19904
imp 19905 89
imp 19906 89
all 19907
imp 19908 89
spec 19803 1002 3885
+ 738 1018
= 5957 19911
imp 19912 89
all 19913
imp 19914 89
+ 738 757
s 19916
+ 19917 1
= 19918 19911
imp 19919 89
all 19920
imp 19921 89
* 5956 519
s 19923
= 13716 19924
imp 19925 89
all 19926
imp 19927 89
* 1 19924
+ 19929 13714
= 690 19930
imp 19931 89
all 19932
imp 19933 89
imp 19934 89
imp 19928 19935
imp 19936 89
* 5956 364
s 19938
= 7 19939
imp 19940 89
all 19941
imp 19942 89
* 1 19939
+ 19944 5
= 512 19945
imp 19946 89
all 19947
imp 19948 89
imp 19949 89
imp 19943 19950
imp 19951 89
* 5956 112
s 19953
= 17598 19954
imp 19955 89
all 19956
imp 19957 89
* 1 19954
+ 19959 2184
= 127 19960
imp 19961 89
all 19962
imp 19963 89
imp 19964 89
imp 19958 19965
imp 19966 89
* 19917 519
s 19968
= 169 19969
imp 19970 89
all 19971
imp 19972 89
* 1 19969
+ 19974 17
= 690 19975
imp 19976 89
all 19977
imp 19978 89
imp 19979 89
imp 19973 19980
imp 19981 89
* 19917 364
s 19983
= 17598 19984
imp 19985 89
all 19986
imp 19987 89
* 1 19984
+ 19989 2184
= 512 19990
imp 19991 89
all 19992
imp 19993 89
imp 19994 89
imp 19988 19995
imp 19996 89
* 19917 112
s 19998
= 13741 19999
imp 20000 89
all 20001
imp 20002 89
* 1 19999
+ 20004 1260
= 127 20005
imp 20006 89
all 20007
imp 20008 89
imp 20009 89
imp 20003 20010
imp 20011 89
imp 20012 89
imp 19997 20013
imp 20014 89
imp 20015 89
imp 19982 20016
imp 20017 89
imp 20018 89
imp 19967 20019
imp 20020 89
imp 20021 89
imp 19952 20022
imp 20023 89
imp 20024 89
imp 19937 20025
imp 20026 89
imp 20027 89
imp 19922 20028
imp 20029 89
imp 20030 89
imp 19915 20031
imp 20032 89
+ 958 690
spec 19907 20034 3885
+ 738 1
= 20036 19911
imp 20037 89
all 20038
imp 20039 89
= 5957 738
imp 20041 89
all 20042
imp 20043 89
= 6597 808
imp 20045 89
all 20046
imp 20047 89
+ 808 1
= 20049 5
imp 20050 89
all 20051
imp 20052 89
= 6597 5
imp 20054 89
all 20055
imp 20056 89
imp 20053 20057
imp 20048 20058
+ 958 757
= 6742 17
imp 20061 89
all 20062
imp 20063 89
= 6742 5
imp 20065 89
all 20066
imp 20067 89
imp 108 20068
imp 20064 20069
all 20070
spec 125 5511 3885
spec 20071 958 20072
spec 20059 20060 20073
mp 20044 20074 3885
= 20060 20060
spec 20038 757 3885
refl 20060
law 20078
mp 20076 20077 20079
intro 20080
mp 20040 20075 20081
mp 19915 3885 20082
+ 757 738
s 20084
+ 20085 1
= 20086 19911
imp 20087 89
all 20088
imp 20089 89
= 19918 20085
imp 20091 89
all 20092
imp 20093 89
+ 808 1018
s 20095
+ 20096 1
+ 1018 808
s 20098
= 20097 20099
imp 20100 89
all 20101
imp 20102 89
+ 20099 1
= 20104 5
imp 20105 89
all 20106
imp 20107 89
= 20097 5
imp 20109 89
all 20110
imp 20111 89
imp 20108 20112
imp 20103 20113
+ 785 974
s 20115
+ 20116 1
= 20117 17
imp 20118 89
all 20119
imp 20120 89
= 20117 5
imp 20122 89
all 20123
imp 20124 89
imp 108 20125
imp 20121 20126
all 20127
+ 690 958
s 20129
s 20034
spec 125 20131 3885
spec 20128 20130 20132
spec 20114 20060 20133
= 20131 20130
= 19917 1
imp 20136 20112
spec 110 20131 3885
spec 20137 20130 20138
+ 51 20129
= 1 20085
= 20085 1
+ 20129 51
+ 20084 51
= 20144 1
+ 51 958
+ 690 20146
+ 757 216
+ 757 1
+ 51 20149
= 20148 20150
+ 1018 8
+ 5 11795
= 20152 20153
all 20154
spec 34 690 3885
spec 20155 51 20156
spec 20151 958 20157
+ 958 51
+ 690 20159
+ 738 51
+ 757 20161
= 20162 20149
+ 1 738
= 20036 20164
spec 15 958 3885
spec 20165 51 20166
refl 20160
law 20168
subst 20163 20159 20146 20167 20169
+ 20084 1
+ 757 20036
= 20171 20172
+ 1018 5
+ 20174 1
= 20175 20152
all 20176
spec 23 690 3885
spec 20177 958 20178
spec 20173 51 20179
subst 20145 20160 20147 20170 20180
subst 20145 20147 20140 20158 20181
= 1 20144
+ 20129 0
s 20184
+ 20084 0
s 20186
= 20187 193
add0 20129
law 20189
refl 20185
law 20191
subst 20188 20184 20129 20190 20192
addS 20129 0
law 20194
subst 20145 20185 20130 20193 20195
refl 20143
law 20197
subst 20183 20143 20130 20196 20198
subst 20142 20143 20140 20182 20199
refl 20130
law 20201
subst 20141 20130 20140 20200 20202
= 19917 193
spec 20165 690 20166
refl 20131
law 20206
subst 20204 20034 20129 20205 20207
subst 20136 20130 20143 20199 20208
subst 20136 20143 20140 20182 20209
subst 20136 20140 20130 20203 20210
mp 20135 20139 20211
mp 20094 20134 20212
+ 1018 738
+ 20214 1
= 20215 19911
imp 20216 89
all 20217
imp 20218 89
= 20086 20214
imp 20220 89
all 20221
imp 20222 89
+ 974 808
= 20104 20224
imp 20225 89
all 20226
imp 20227 89
+ 20224 1
= 20229 5
imp 20230 89
all 20231
imp 20232 89
imp 20233 20108
imp 20228 20234
+ 974 785
s 20236
+ 20237 1
= 20238 17
imp 20239 89
all 20240
imp 20241 89
= 20238 5
imp 20243 89
all 20244
imp 20245 89
imp 108 20246
imp 20242 20247
all 20248
+ 757 958
spec 125 20130 3885
spec 20249 20250 20251
spec 20235 20060 20252
= 20036 738
imp 20254 89
all 20255
imp 20256 89
= 1969 1018
imp 20258 89
all 20259
imp 20260 89
= 3170 974
imp 20262 89
all 20263
imp 20264 89
+ 974 5
= 20104 20266
imp 20267 89
all 20268
imp 20269 89
imp 20053 20270
imp 20265 20271
= 3157 981
imp 20273 89
all 20274
imp 20275 89
+ 974 17
s 20277
+ 20278 1
+ 981 5
= 20279 20280
imp 20281 89
all 20282
imp 20283 89
imp 108 20284
imp 20276 20285
all 20286
= 3219 112
imp 20288 89
all 20289
imp 20290 89
+ 981 17
s 20292
+ 20293 1
= 20294 135
imp 20295 89
all 20296
imp 20297 89
imp 108 20298
imp 20291 20299
all 20300
all 20301
spec 731 690 3885
spec 20302 757 20303
spec 20287 958 20304
spec 20272 958 20305
mp 20261 20306 3885
spec 92 958 3885
mp 20257 20307 20308
mp 20223 20253 20309
= 20250 20060
= 20214 1
imp 20312 20233
spec 110 20250 3885
spec 20313 20060 20314
= 1 19911
spec 20165 757 20166
subst 20316 20060 20250 20317 20079
mp 20311 20315 20318
mp 20219 20310 20319
mp 20090 20213 20320
mp 19922 3885 20321
* 5956 775
s 20323
= 13716 20324
imp 20325 89
all 20326
imp 20327 89
* 1 20324
+ 20329 13714
= 1253 20330
imp 20331 89
all 20332
imp 20333 89
imp 20334 89
imp 20328 20335
imp 20336 89
* 6535 1253
s 20338
= 7 20339
imp 20340 89
all 20341
imp 20342 89
* 1 20339
+ 20344 5
= 1260 20345
imp 20346 89
all 20347
imp 20348 89
imp 20349 89
imp 20343 20350
imp 20351 89
= 7 19817
imp 20353 89
all 20354
imp 20355 89
+ 19822 5
= 757 20357
imp 20358 89
all 20359
imp 20360 89
imp 20361 89
imp 20356 20362
imp 20363 89
imp 20352 20364
imp 20048 20365
= 169 785
imp 20367 89
all 20368
imp 20369 89
imp 14641 1541
imp 20370 20371
all 20372
spec 20373 1002 3885
spec 20366 13621 20374
mp 20044 20375 3885
mp 20337 20376 3885
mp 19937 3885 20377
= 7 19832
imp 20379 89
all 20380
imp 20381 89
+ 19837 5
= 519 20383
imp 20384 89
all 20385
imp 20386 89
imp 20387 89
imp 20382 20388
imp 20389 89
= 8 2191
imp 20391 89
all 20392
imp 20393 89
+ 2191 1
= 20395 5
imp 20396 89
all 20397
imp 20398 89
+ 2167 1
= 20400 5
imp 20401 89
all 20402
imp 20403 89
= 8 2167
imp 20405 89
all 20406
imp 20407 89
= 2191 1
imp 20408 20409
imp 20404 20410
spec 214 2184 3885
spec 20411 1 20412
= 17679 6
imp 20414 89
all 20415
imp 20416 89
= 17760 6
imp 20418 89
all 20419
imp 20420 89
imp 20421 20404
spec 252 2184 3885
spec 20422 1 20423
= 13621 1
= 17760 5
imp 20426 89
all 20427
imp 20428 89
imp 20425 20429
spec 110 13529 3885
spec 20430 193 20431
mp 18156 20432 3885
mp 20417 20424 20433
mp 20399 20413 20434
= 7 13621
imp 20436 89
all 20437
imp 20438 89
spec 252 1 3885
spec 251 2184 20440
= 193 13529
imp 10522 186
spec 110 193 3885
spec 20443 13529 20444
= 1 13621
refl 13529
law 20447
subst 20446 13529 193 3885 20448
mp 20442 20445 20449
mp 20439 20441 20450
mp 20394 20435 20451
* 5956 792
s 20453
= 17679 20454
imp 20455 89
all 20456
imp 20457 89
* 1 20454
+ 20459 2191
= 768 20460
imp 20461 89
all 20462
imp 20463 89
imp 20464 89
imp 20458 20465
imp 20466 89
* 6535 768
s 20468
= 7 20469
imp 20470 89
all 20471
imp 20472 89
* 1 20469
+ 20474 5
= 775 20475
imp 20476 89
all 20477
imp 20478 89
imp 20479 89
imp 20473 20480
imp 20481 89
imp 20482 20390
imp 20048 20483
imp 20370 13824
all 20485
spec 20486 1002 3885
spec 20484 2184 20487
mp 20044 20488 3885
mp 20467 20489 3885
subst 20390 2184 1 20452 20490
mp 19952 3885 20491
* 5956 808
s 20493
= 17598 20494
imp 20495 89
all 20496
imp 20497 89
* 1 20494
+ 20499 2184
= 785 20500
imp 20501 89
all 20502
imp 20503 89
imp 20504 89
imp 20498 20505
imp 20506 89
* 6535 785
s 20508
= 7 20509
imp 20510 89
all 20511
imp 20512 89
* 1 20509
+ 20514 5
= 792 20515
imp 20516 89
all 20517
imp 20518 89
imp 20519 89
imp 20513 20520
imp 20521 89
= 7 19847
imp 20523 89
all 20524
imp 20525 89
+ 19852 5
= 364 20527
imp 20528 89
all 20529
imp 20530 89
imp 20531 89
imp 20526 20532
imp 20533 89
imp 20522 20534
imp 20048 20535
imp 20370 13828
all 20537
spec 20538 1002 3885
spec 20536 1260 20539
mp 20044 20540 3885
mp 20507 20541 3885
mp 19967 3885 20542
* 20096 690
s 20544
= 7 20545
imp 20546 89
all 20547
imp 20548 89
* 1 20545
+ 20550 5
= 757 20551
imp 20552 89
all 20553
imp 20554 89
imp 20555 89
imp 20549 20556
imp 20557 89
= 25 2167
imp 20559 89
all 20560
imp 20561 89
= 20400 17
imp 20563 89
all 20564
imp 20565 89
+ 2174 1
= 20567 5
imp 20568 89
all 20569
imp 20570 89
= 8 2174
imp 20572 89
all 20573
imp 20574 89
= 2167 1
imp 20575 20576
imp 20571 20577
spec 214 2191 3885
spec 20578 5 20579
= 17760 168
imp 20581 89
all 20582
imp 20583 89
= 17841 6
imp 20585 89
all 20586
imp 20587 89
imp 20588 20571
spec 252 2191 3885
spec 20589 5 20590
= 13714 1
= 17841 5
imp 20593 89
all 20594
imp 20595 89
imp 20592 20596
spec 110 13621 3885
spec 20597 6 20598
mp 18155 20599 3885
mp 20584 20591 20600
mp 20566 20580 20601
= 169 13714
imp 20603 89
all 20604
imp 20605 89
= 665 6
imp 20607 89
all 20608
imp 20609 89
imp 20610 121
spec 252 5 3885
spec 20611 2191 20612
= 6 13621
= 168 1
imp 20615 9066
spec 110 6 3885
spec 20616 13621 20617
= 1 13714
refl 13621
law 20620
subst 20619 13621 6 3885 20621
mp 20614 20618 20622
mp 20606 20613 20623
mp 20562 20602 20624
* 1968 995
s 20626
= 17760 20627
imp 20628 89
all 20629
imp 20630 89
* 1 20627
+ 20632 2167
= 1002 20633
imp 20634 89
all 20635
imp 20636 89
imp 20637 89
imp 20631 20638
imp 20639 89
* 1970 1002
s 20641
= 7 20642
imp 20643 89
all 20644
imp 20645 89
* 1 20642
+ 20647 5
= 958 20648
imp 20649 89
all 20650
imp 20651 89
imp 20652 89
imp 20646 20653
imp 20654 89
imp 20655 20558
imp 20265 20656
= 169 981
imp 20658 89
all 20659
imp 20660 89
+ 785 17
s 20662
* 20663 757
s 20664
= 7 20665
imp 20666 89
all 20667
imp 20668 89
* 1 20665
+ 20670 5
= 1018 20671
imp 20672 89
all 20673
imp 20674 89
imp 20675 89
imp 20669 20676
imp 20677 89
imp 973 20678
imp 20661 20679
all 20680
spec 20681 690 3885
spec 20657 2191 20682
mp 20261 20683 3885
mp 20640 20684 3885
subst 20558 2191 5 20625 20685
mp 19982 3885 20686
* 1968 937
s 20688
= 17598 20689
imp 20690 89
all 20691
imp 20692 89
* 1 20689
+ 20694 2184
= 944 20695
imp 20696 89
all 20697
imp 20698 89
imp 20699 89
imp 20693 20700
imp 20701 89
* 1970 944
s 20703
= 7 20704
imp 20705 89
all 20706
imp 20707 89
* 1 20704
+ 20709 5
= 995 20710
imp 20711 89
all 20712
imp 20713 89
imp 20714 89
imp 20708 20715
imp 20716 89
* 20096 512
s 20718
= 7 20719
imp 20720 89
all 20721
imp 20722 89
* 1 20719
+ 20724 5
= 519 20725
imp 20726 89
all 20727
imp 20728 89
imp 20729 89
imp 20723 20730
imp 20731 89
imp 20717 20732
imp 20265 20733
* 20663 519
s 20735
= 7 20736
imp 20737 89
all 20738
imp 20739 89
* 1 20736
+ 20741 5
= 690 20742
imp 20743 89
all 20744
imp 20745 89
imp 20746 89
imp 20740 20747
imp 20748 89
imp 1011 20749
imp 20661 20750
all 20751
spec 20752 690 3885
spec 20734 1260 20753
mp 20261 20754 3885
mp 20702 20755 3885
mp 19997 3885 20756
* 1968 974
s 20758
= 13741 20759
imp 20760 89
all 20761
imp 20762 89
* 1 20759
+ 20764 1260
= 981 20765
imp 20766 89
all 20767
imp 20768 89
imp 20769 89
imp 20763 20770
imp 20771 89
* 1970 981
s 20773
= 7 20774
imp 20775 89
all 20776
imp 20777 89
* 1 20774
+ 20779 5
= 937 20780
imp 20781 89
all 20782
imp 20783 89
imp 20784 89
imp 20778 20785
imp 20786 89
* 20096 127
s 20788
= 7 20789
imp 20790 89
all 20791
imp 20792 89
* 1 20789
+ 20794 5
= 364 20795
imp 20796 89
all 20797
imp 20798 89
imp 20799 89
imp 20793 20800
imp 20801 89
imp 20787 20802
imp 20265 20803
* 20663 364
s 20805
= 7 20806
imp 20807 89
all 20808
imp 20809 89
* 1 20806
+ 20811 5
= 512 20812
imp 20813 89
all 20814
imp 20815 89
imp 20816 89
imp 20810 20817
imp 20818 89
imp 1560 20819
imp 20661 20820
all 20821
spec 20822 690 3885
spec 20804 1253 20823
mp 20261 20824 3885
mp 20772 20825 3885
mp 20012 20757 20826
intro 20827
mp 20015 20687 20828
intro 20829
mp 20018 20543 20830
intro 20831
mp 20021 20492 20832
intro 20833
mp 20024 20378 20834
intro 20835
mp 20027 20322 20836
intro 20837
mp 20030 20083 20838
intro 20839
mp 20033 20035 20840
intro 20841
mp 19909 19910 20842
intro 20843
mp 19805 19806 20844
intro 20845
intro 20846
intro 20847
gen 20848
gen 20849
mp 18235 19722 20850
intro 20851
mp 18238 19721 20852
intro 20853
mp 18241 19720 20854
intro 20855
mp 18244 19702 20856
intro 20857
mp 18247 19683 20858
imp 16626 2532
imp 20860 89
imp 20861 89
imp 735 20862
imp 20863 89
imp 2507 20864
imp 2495 20865
imp 2483 20866
imp 2121 20867
all 20868
all 20869
all 20870
all 20871
s 15463
s 20873
+ 20874 1
= 20875 2759
imp 20876 89
all 20877
imp 20878 89
+ 2764 20873
= 690 20880
imp 20881 89
all 20882
imp 20883 89
imp 20884 89
imp 20879 20885
imp 20886 89
= 17978 2774
imp 20888 89
all 20889
imp 20890 89
+ 2779 17976
= 512 20892
imp 20893 89
all 20894
imp 20895 89
imp 20896 89
imp 20891 20897
imp 20898 89
+ 17814 1
= 20900 2791
imp 20901 89
all 20902
imp 20903 89
+ 2796 13697
= 127 20905
imp 20906 89
all 20907
imp 20908 89
imp 20909 89
imp 20904 20910
imp 20911 89
imp 20912 89
imp 20899 20913
imp 20914 89
imp 20915 89
imp 20887 20916
imp 20917 89
imp 20918 89
imp 379 20919
imp 20920 89
imp 20921 89
imp 20872 20922
imp 20923 89
imp 20924 89
all 20925
imp 20926 89
imp 20927 89
all 20928
imp 20929 89
imp 20930 89
all 20931
imp 20932 89
imp 20933 89
all 20934
imp 20935 89
imp 20936 89
all 20937
imp 20938 89
imp 20939 89
all 20940
imp 20941 89
imp 20942 89
all 20943
imp 20944 89
imp 20945 89
all 20946
imp 20947 89
imp 16860 2532
imp 20949 89
imp 20950 89
imp 735 20951
imp 20952 89
imp 2507 20953
imp 2495 20954
imp 2483 20955
imp 2121 20956
all 20957
all 20958
all 20959
all 20960
s 15781
s 20962
+ 20963 1
= 20964 2759
imp 20965 89
all 20966
imp 20967 89
+ 2764 20962
= 690 20969
imp 20970 89
all 20971
imp 20972 89
imp 20973 89
imp 20968 20974
imp 20975 89
= 20875 2774
imp 20977 89
all 20978
imp 20979 89
+ 2779 20873
= 512 20981
imp 20982 89
all 20983
imp 20984 89
imp 20985 89
imp 20980 20986
imp 20987 89
+ 17895 1
= 20989 2791
imp 20990 89
all 20991
imp 20992 89
+ 2796 14951
= 127 20994
imp 20995 89
all 20996
imp 20997 89
imp 20998 89
imp 20993 20999
imp 21000 89
imp 21001 89
imp 20988 21002
imp 21003 89
imp 21004 89
imp 20976 21005
imp 21006 89
imp 21007 89
imp 379 21008
imp 21009 89
imp 21010 89
imp 20961 21011
imp 21012 89
imp 21013 89
all 21014
imp 21015 89
imp 21016 89
all 21017
imp 21018 89
imp 21019 89
all 21020
imp 21021 89
imp 21022 89
all 21023
imp 21024 89
imp 21025 89
all 21026
imp 21027 89
imp 21028 89
all 21029
imp 21030 89
imp 21031 89
all 21032
imp 21033 89
imp 21034 89
all 21035
imp 21036 89
imp 17066 2532
imp 21038 89
imp 21039 89
imp 735 21040
imp 21041 89
imp 2507 21042
imp 2495 21043
imp 2483 21044
imp 2121 21045
all 21046
all 21047
all 21048
all 21049
s 16107
s 21051
+ 21052 1
= 21053 2759
imp 21054 89
all 21055
imp 21056 89
+ 2764 21051
= 690 21058
imp 21059 89
all 21060
imp 21061 89
imp 21062 89
imp 21057 21063
imp 21064 89
= 20964 2774
imp 21066 89
all 21067
imp 21068 89
+ 2779 20962
= 512 21070
imp 21071 89
all 21072
imp 21073 89
imp 21074 89
imp 21069 21075
imp 21076 89
+ 17976 1
= 21078 2791
imp 21079 89
all 21080
imp 21081 89
+ 2796 15129
= 127 21083
imp 21084 89
all 21085
imp 21086 89
imp 21087 89
imp 21082 21088
imp 21089 89
imp 21090 89
imp 21077 21091
imp 21092 89
imp 21093 89
imp 21065 21094
imp 21095 89
imp 21096 89
imp 379 21097
imp 21098 89
imp 21099 89
imp 21050 21100
imp 21101 89
imp 21102 89
all 21103
imp 21104 89
imp 21105 89
all 21106
imp 21107 89
imp 21108 89
all 21109
imp 21110 89
imp 21111 89
all 21112
imp 21113 89
imp 21114 89
all 21115
imp 21116 89
imp 21117 89
all 21118
imp 21119 89
imp 21120 89
all 21121
imp 21122 89
imp 21123 89
all 21124
imp 21125 89
imp 17256 2532
imp 21127 89
imp 21128 89
imp 735 21129
imp 21130 89
imp 2507 21131
imp 2495 21132
imp 2483 21133
imp 2121 21134
all 21135
all 21136
all 21137
all 21138
s 16375
s 21140
+ 21141 1
= 21142 2759
imp 21143 89
all 21144
imp 21145 89
+ 2764 21140
= 690 21147
imp 21148 89
all 21149
imp 21150 89
imp 21151 89
imp 21146 21152
imp 21153 89
= 21053 2774
imp 21155 89
all 21156
imp 21157 89
+ 2779 21051
= 512 21159
imp 21160 89
all 21161
imp 21162 89
imp 21163 89
imp 21158 21164
imp 21165 89
+ 20873 1
= 21167 2791
imp 21168 89
all 21169
imp 21170 89
+ 2796 15463
= 127 21172
imp 21173 89
all 21174
imp 21175 89
imp 21176 89
imp 21171 21177
imp 21178 89
imp 21179 89
imp 21166 21180
imp 21181 89
imp 21182 89
imp 21154 21183
imp 21184 89
imp 21185 89
imp 379 21186
imp 21187 89
imp 21188 89
imp 21139 21189
imp 21190 89
imp 21191 89
all 21192
imp 21193 89
imp 21194 89
all 21195
imp 21196 89
imp 21197 89
all 21198
imp 21199 89
imp 21200 89
all 21201
imp 21202 89
imp 21203 89
all 21204
imp 21205 89
imp 21206 89
all 21207
imp 21208 89
imp 21209 89
all 21210
imp 21211 89
imp 21212 89
all 21213
imp 21214 89
imp 17409 2532
imp 21216 89
imp 21217 89
imp 735 21218
imp 21219 89
imp 2507 21220
imp 2495 21221
imp 2483 21222
imp 2121 21223
all 21224
all 21225
all 21226
all 21227
s 16623
s 21229
+ 21230 1
= 21231 2759
imp 21232 89
all 21233
imp 21234 89
+ 2764 21229
= 690 21236
imp 21237 89
all 21238
imp 21239 89
imp 21240 89
imp 21235 21241
imp 21242 89
= 21142 2774
imp 21244 89
all 21245
imp 21246 89
+ 2779 21140
= 512 21248
imp 21249 89
all 21250
imp 21251 89
imp 21252 89
imp 21247 21253
imp 21254 89
+ 20962 1
= 21256 2791
imp 21257 89
all 21258
imp 21259 89
+ 2796 15781
= 127 21261
imp 21262 89
all 21263
imp 21264 89
imp 21265 89
imp 21260 21266
imp 21267 89
imp 21268 89
imp 21255 21269
imp 21270 89
imp 21271 89
imp 21243 21272
imp 21273 89
imp 21274 89
imp 379 21275
imp 21276 89
imp 21277 89
imp 21228 21278
imp 21279 89
imp 21280 89
all 21281
imp 21282 89
imp 21283 89
all 21284
imp 21285 89
imp 21286 89
all 21287
imp 21288 89
imp 21289 89
all 21290
imp 21291 89
imp 21292 89
all 21293
imp 21294 89
imp 21295 89
all 21296
imp 21297 89
imp 21298 89
all 21299
imp 21300 89
imp 21301 89
all 21302
imp 21303 89
imp 17500 2532
imp 21305 89
imp 21306 89
imp 735 21307
imp 21308 89
imp 2507 21309
imp 2495 21310
imp 2483 21311
imp 2121 21312
all 21313
all 21314
all 21315
all 21316
s 16857
s 21318
+ 21319 1
= 21320 2759
imp 21321 89
all 21322
imp 21323 89
+ 2764 21318
= 690 21325
imp 21326 89
all 21327
imp 21328 89
imp 21329 89
imp 21324 21330
imp 21331 89
= 21231 2774
imp 21333 89
all 21334
imp 21335 89
+ 2779 21229
= 512 21337
imp 21338 89
all 21339
imp 21340 89
imp 21341 89
imp 21336 21342
imp 21343 89
+ 21051 1
= 21345 2791
imp 21346 89
all 21347
imp 21348 89
+ 2796 16107
= 127 21350
imp 21351 89
all 21352
imp 21353 89
imp 21354 89
imp 21349 21355
imp 21356 89
imp 21357 89
imp 21344 21358
imp 21359 89
imp 21360 89
imp 21332 21361
imp 21362 89
imp 21363 89
imp 379 21364
imp 21365 89
imp 21366 89
imp 21317 21367
imp 21368 89
imp 21369 89
all 21370
imp 21371 89
imp 21372 89
all 21373
imp 21374 89
imp 21375 89
all 21376
imp 21377 89
imp 21378 89
all 21379
imp 21380 89
imp 21381 89
all 21382
imp 21383 89
imp 21384 89
all 21385
imp 21386 89
imp 21387 89
all 21388
imp 21389 89
imp 21390 89
all 21391
imp 21392 89
= 958 2476
imp 21394 89
all 21395
imp 21396 89
imp 21397 89
imp 2475 21398
imp 21399 89
= 768 1048
imp 21401 89
all 21402
imp 21403 89
imp 21404 89
imp 1046 21405
imp 21406 89
= 768 1093
imp 21408 89
all 21409
imp 21410 89
imp 21411 89
imp 1091 21412
imp 21413 89
imp 21414 1134
imp 21415 89
imp 21416 89
imp 1085 21417
imp 21418 89
imp 21419 89
imp 1070 21420
imp 21421 89
imp 21422 89
imp 21407 21423
imp 21424 89
imp 21425 89
imp 765 21426
imp 21427 89
imp 21428 89
imp 761 21429
imp 21430 89
imp 21431 89
all 21432
imp 21433 89
imp 21434 89
all 21435
imp 21436 89
imp 21437 89
all 21438
imp 21439 89
imp 756 21440
imp 755 21441
all 21442
all 21443
imp 21444 89
imp 754 21445
imp 21446 89
imp 21447 89
imp 745 21448
imp 21449 89
imp 21450 89
imp 17409 21451
imp 21452 89
imp 21453 89
imp 735 21454
imp 21455 89
imp 2507 21456
imp 2495 21457
imp 21400 21458
imp 2121 21459
all 21460
all 21461
all 21462
all 21463
= 937 21236
imp 21465 89
all 21466
imp 21467 89
imp 21468 89
imp 21235 21469
imp 21470 89
imp 21471 21272
imp 21472 89
imp 21473 89
imp 379 21474
imp 21475 89
imp 21476 89
imp 21464 21477
imp 21478 89
imp 21479 89
all 21480
imp 21481 89
imp 21482 89
all 21483
imp 21484 89
imp 21485 89
all 21486
imp 21487 89
imp 21488 89
all 21489
imp 21490 89
imp 21491 89
all 21492
imp 21493 89
imp 21494 89
all 21495
imp 21496 89
imp 21497 89
all 21498
imp 21499 89
spec 21391 364 3885
imp 1437 1134
imp 21502 89
imp 21503 89
imp 1085 21504
imp 21505 89
imp 21506 89
imp 1070 21507
imp 21508 89
imp 21509 89
imp 1401 21510
imp 21511 89
imp 21512 89
imp 765 21513
imp 21514 89
imp 21515 89
imp 761 21516
imp 21517 89
imp 21518 89
all 21519
imp 21520 89
imp 21521 89
all 21522
imp 21523 89
imp 21524 89
all 21525
imp 21526 89
imp 756 21527
imp 755 21528
all 21529
all 21530
imp 21531 89
imp 754 21532
imp 21533 89
imp 21534 89
imp 745 21535
imp 21536 89
imp 21537 89
imp 17256 21538
imp 21539 89
imp 21540 89
imp 735 21541
imp 21542 89
imp 2507 21543
imp 2495 21544
imp 8781 21545
imp 2121 21546
all 21547
all 21548
all 21549
all 21550
= 21142 7245
imp 21552 89
all 21553
imp 21554 89
+ 7250 21140
= 981 21556
imp 21557 89
all 21558
imp 21559 89
imp 21560 89
imp 21555 21561
imp 21562 89
imp 21563 21183
imp 21564 89
imp 21565 89
imp 379 21566
imp 21567 89
imp 21568 89
imp 21551 21569
imp 21570 89
imp 21571 89
all 21572
imp 21573 89
imp 21574 89
all 21575
imp 21576 89
imp 21577 89
all 21578
imp 21579 89
imp 21580 89
all 21581
imp 21582 89
imp 21583 89
all 21584
imp 21585 89
imp 21586 89
all 21587
imp 21588 89
spec 21498 127 3885
= 937 2488
imp 21591 89
all 21592
imp 21593 89
imp 21594 89
imp 2487 21595
imp 21596 89
= 738 1063
imp 21598 89
all 21599
imp 21600 89
imp 21601 89
imp 1061 21602
imp 21603 89
= 738 1108
imp 21605 89
all 21606
imp 21607 89
imp 21608 89
imp 1106 21609
imp 21610 89
imp 21611 1131
imp 21612 89
imp 21613 89
imp 8961 21614
imp 21615 89
imp 21616 89
imp 1085 21617
imp 21618 89
imp 21619 89
imp 21604 21620
imp 21621 89
imp 21622 89
imp 8925 21623
imp 21624 89
imp 21625 89
imp 765 21626
imp 21627 89
imp 21628 89
imp 761 21629
imp 21630 89
imp 21631 89
all 21632
imp 21633 89
imp 21634 89
all 21635
imp 21636 89
imp 21637 89
all 21638
imp 21639 89
imp 756 21640
imp 755 21641
all 21642
all 21643
imp 21644 89
imp 754 21645
imp 21646 89
imp 21647 89
imp 745 21648
imp 21649 89
imp 21650 89
imp 17066 21651
imp 21652 89
imp 21653 89
imp 735 21654
imp 21655 89
imp 2507 21656
imp 21597 21657
imp 8886 21658
imp 2121 21659
all 21660
all 21661
all 21662
all 21663
= 21053 1890
imp 21665 89
all 21666
imp 21667 89
+ 1895 21051
= 974 21669
imp 21670 89
all 21671
imp 21672 89
imp 21673 89
imp 21668 21674
imp 21675 89
= 757 21070
imp 21677 89
all 21678
imp 21679 89
imp 21680 89
imp 21069 21681
imp 21682 89
imp 21683 21091
imp 21684 89
imp 21685 89
imp 21676 21686
imp 21687 89
imp 21688 89
imp 379 21689
imp 21690 89
imp 21691 89
imp 21664 21692
imp 21693 89
imp 21694 89
all 21695
imp 21696 89
imp 21697 89
all 21698
imp 21699 89
imp 21700 89
all 21701
imp 21702 89
imp 21703 89
all 21704
imp 21705 89
imp 21706 89
all 21707
imp 21708 89
spec 21587 112 3885
imp 1715 1131
imp 21711 89
imp 21712 89
imp 1703 21713
imp 21714 89
imp 21715 89
imp 1085 21716
imp 21717 89
imp 21718 89
imp 1679 21719
imp 21720 89
imp 21721 89
imp 1667 21722
imp 21723 89
imp 21724 89
imp 765 21725
imp 21726 89
imp 21727 89
imp 761 21728
imp 21729 89
imp 21730 89
all 21731
imp 21732 89
imp 21733 89
all 21734
imp 21735 89
imp 21736 89
all 21737
imp 21738 89
imp 756 21739
imp 755 21740
all 21741
all 21742
imp 21743 89
imp 754 21744
imp 21745 89
imp 21746 89
imp 745 21747
imp 21748 89
imp 21749 89
imp 16860 21750
imp 21751 89
imp 21752 89
imp 735 21753
imp 21754 89
imp 2507 21755
imp 1643 21756
imp 1628 21757
imp 2121 21758
all 21759
all 21760
all 21761
all 21762
= 20964 7260
imp 21764 89
all 21765
imp 21766 89
+ 7265 20962
= 1018 21768
imp 21769 89
all 21770
imp 21771 89
imp 21772 89
imp 21767 21773
imp 21774 89
imp 20887 21002
imp 21776 89
imp 21777 89
imp 21775 21778
imp 21779 89
imp 21780 89
imp 379 21781
imp 21782 89
imp 21783 89
imp 21763 21784
imp 21785 89
imp 21786 89
all 21787
imp 21788 89
imp 21789 89
all 21790
imp 21791 89
imp 21792 89
all 21793
imp 21794 89
imp 21795 89
all 21796
imp 21797 89
spec 21707 17 3885
= 757 2500
imp 21800 89
all 21801
imp 21802 89
imp 21803 89
imp 2499 21804
imp 21805 89
= 944 1078
imp 21807 89
all 21808
imp 21809 89
imp 21810 89
imp 1076 21811
imp 21812 89
= 944 1123
imp 21814 89
all 21815
imp 21816 89
imp 21817 89
imp 1121 21818
imp 21819 89
imp 21820 89
imp 14172 21821
imp 21822 89
imp 21823 89
imp 14160 21824
imp 21825 89
imp 21826 89
imp 21813 21827
imp 21828 89
imp 21829 89
imp 14136 21830
imp 21831 89
imp 21832 89
imp 14124 21833
imp 21834 89
imp 21835 89
imp 765 21836
imp 21837 89
imp 21838 89
imp 761 21839
imp 21840 89
imp 21841 89
all 21842
imp 21843 89
imp 21844 89
all 21845
imp 21846 89
imp 21847 89
all 21848
imp 21849 89
imp 756 21850
imp 755 21851
all 21852
all 21853
imp 21854 89
imp 754 21855
imp 21856 89
imp 21857 89
imp 745 21858
imp 21859 89
imp 21860 89
imp 16626 21861
imp 21862 89
imp 21863 89
imp 735 21864
imp 21865 89
imp 21806 21866
imp 14100 21867
imp 14088 21868
imp 2121 21869
all 21870
all 21871
all 21872
all 21873
= 20875 7032
imp 21875 89
all 21876
imp 21877 89
+ 7037 20873
= 757 21879
imp 21880 89
all 21881
imp 21882 89
imp 21883 89
imp 21878 21884
imp 21885 89
= 17978 7159
imp 21887 89
all 21888
imp 21889 89
+ 7164 17976
= 519 21891
imp 21892 89
all 21893
imp 21894 89
imp 21895 89
imp 21890 21896
imp 21897 89
= 364 20905
imp 21899 89
all 21900
imp 21901 89
imp 21902 89
imp 20904 21903
imp 21904 89
imp 21905 89
imp 21898 21906
imp 21907 89
imp 21908 89
imp 21886 21909
imp 21910 89
imp 21911 89
imp 379 21912
imp 21913 89
imp 21914 89
imp 21874 21915
imp 21916 89
imp 21917 89
all 21918
imp 21919 89
imp 21920 89
all 21921
imp 21922 89
imp 21923 89
all 21924
imp 21925 89
spec 21796 5 3885
spec 21924 1 3885
imp 16110 10122
imp 21929 89
imp 21930 89
imp 735 21931
imp 21932 89
imp 10021 21933
imp 10006 21934
imp 9991 21935
imp 18377 21936
all 21937
all 21938
all 21939
all 21940
= 7 18384
imp 21942 89
all 21943
imp 21944 89
= 17897 7159
imp 21946 89
all 21947
imp 21948 89
+ 7164 17895
= 519 21950
imp 21951 89
all 21952
imp 21953 89
imp 21954 89
imp 21949 21955
imp 21956 89
= 17816 425
imp 21958 89
all 21959
imp 21960 89
+ 19877 17814
= 364 21962
imp 21963 89
all 21964
imp 21965 89
imp 21966 89
imp 21961 21967
imp 21968 89
* 6 17
s 21970
= 17922 21971
imp 21972 89
all 21973
imp 21974 89
* 1 21971
+ 21976 13512
= 112 21977
imp 21978 89
all 21979
imp 21980 89
imp 21981 89
imp 21975 21982
imp 21983 89
imp 21984 89
imp 21969 21985
imp 21986 89
imp 21987 89
imp 21957 21988
imp 21989 89
imp 21990 89
imp 21945 21991
imp 21992 89
imp 21993 89
imp 21941 21994
imp 21995 89
imp 21996 89
all 21997
imp 21998 89
s 18157
spec 18031 22000 3885
+ 18064 1
= 22002 18064
imp 22003 89
all 22004
imp 22005 89
imp 22006 18116
imp 22007 89
imp 22008 89
imp 18062 22009
imp 22010 89
spec 21997 18157 3885
mp 18062 3885 3885
spec 92 22000 3885
mp 22006 3885 22014
mp 18079 3885 3885
mp 18094 3885 3885
mp 18109 22017 3885
intro 22018
mp 18112 22016 22019
intro 22020
mp 18115 22015 22021
intro 22022
mp 22008 22013 22023
intro 22024
mp 22011 22012 22025
intro 22026
mp 21999 22001 22027
intro 22028
mp 18033 21928 22029
intro 22030
mp 21926 21927 22031
intro 22032
mp 21798 21799 22033
intro 22034
mp 21709 21710 22035
intro 22036
mp 21589 21590 22037
intro 22038
mp 21500 21501 22039
intro 22040
intro 22041
mp 18109 3885 3885
intro 22043
intro 22044
mp 18111 3885 22045
intro 22046
dne 22047
mp 18109 22042 22048
intro 22049
intro 22017
intro 22051
mp 18111 3885 22052
intro 22053
dne 22054
mp 18094 22050 22055
intro 22056
mp 18112 3885 3885
intro 22058
intro 22059
mp 18114 3885 22060
intro 22061
dne 22062
mp 18112 22057 22063
intro 22064
intro 22016
intro 22066
mp 18114 3885 22067
intro 22068
dne 22069
mp 18079 22065 22070
intro 22071
mp 18115 3885 3885
intro 22073
intro 22074
mp 18117 3885 22075
intro 22076
dne 22077
mp 18115 22072 22078
intro 22079
intro 22013
intro 22081
mp 18117 3885 22082
intro 22083
dne 22084
mp 18062 22080 22085
intro 22086
mp 18118 22087 3885
mp 21393 3885 22088
intro 22089
gen 22090
mp 18120 3885 22091
intro 22092
dne 22093
mp 21304 3885 22094
intro 22095
gen 22096
mp 18123 3885 22097
intro 22098
dne 22099
mp 21215 3885 22100
intro 22101
gen 22102
mp 18126 3885 22103
intro 22104
dne 22105
mp 21126 3885 22106
intro 22107
gen 22108
mp 18129 3885 22109
intro 22110
dne 22111
mp 21037 3885 22112
intro 22113
gen 22114
mp 18132 3885 22115
intro 22116
dne 22117
mp 20948 3885 22118
intro 22119
gen 22120
mp 18135 20859 22121
intro 22122
dne 22123
intro 22124
mp 13894 3885 3885
intro 22126
intro 22127
mp 13896 3885 22128
intro 22129
dne 22130
mp 13894 22125 22131
intro 22132
mp 13875 3885 3885
intro 22134
intro 22135
mp 13896 3885 22136
intro 22137
dne 22138
mp 13875 22133 22139
intro 22140
mp 13897 3885 3885
intro 22142
intro 22143
mp 13899 3885 22144
intro 22145
dne 22146
mp 13897 22141 22147
intro 22148
mp 13856 3885 3885
intro 22150
intro 22151
mp 13899 3885 22152
intro 22153
dne 22154
mp 13856 22149 22155
intro 22156
mp 13900 3885 3885
intro 22158
intro 22159
mp 13902 3885 22160
intro 22161
dne 22162
mp 13900 22157 22163
intro 22164
mp 13835 3885 3885
intro 22166
intro 22167
mp 13902 3885 22168
intro 22169
dne 22170
mp 13835 22165 22171
intro 22172
mp 13903 3885 3885
intro 22174
intro 22175
mp 13905 3885 22176
intro 22177
dne 22178
mp 13903 22173 22179
intro 22180
mp 13831 3885 3885
intro 22182
intro 22183
mp 13905 3885 22184
intro 22185
dne 22186
mp 13831 22181 22187
intro 22188
mp 13906 3885 3885
intro 22190
intro 22191
mp 13908 3885 22192
intro 22193
dne 22194
mp 13906 22189 22195
intro 22196
mp 13827 3885 3885
intro 22198
intro 22199
mp 13908 3885 22200
intro 22201
dne 22202
mp 13827 22197 22203
intro 22204
mp 13909 3885 3885
intro 22206
intro 22207
mp 13911 3885 22208
intro 22209
dne 22210
mp 13909 22205 22211
intro 22212
mp 13807 3885 3885
intro 22214
intro 22215
mp 13911 3885 22216
intro 22217
dne 22218
mp 13807 22213 22219
intro 22220
mp 13912 22221 3885
mp 18051 3885 22222
intro 22223
gen 22224
mp 13914 3885 22225
intro 22226
dne 22227
mp 17970 3885 22228
intro 22229
gen 22230
mp 13917 3885 22231
intro 22232
dne 22233
mp 17889 3885 22234
intro 22235
gen 22236
mp 13920 3885 22237
intro 22238
dne 22239
mp 17808 3885 22240
intro 22241
gen 22242
mp 13923 3885 22243
intro 22244
dne 22245
mp 17727 3885 22246
intro 22247
gen 22248
mp 13926 3885 22249
intro 22250
dne 22251
mp 17646 3885 22252
intro 22253
gen 22254
mp 13929 17565 22255
intro 22256
dne 22257
intro 22258
mp 6766 3885 3885
intro 22260
intro 22261
mp 13168 3885 22262
intro 22263
dne 22264
mp 6766 22259 22265
intro 22266
mp 6706 3885 3885
intro 22268
intro 22269
mp 13168 3885 22270
intro 22271
dne 22272
mp 6706 22267 22273
intro 22274
mp 13169 3885 3885
intro 22276
intro 22277
mp 13171 3885 22278
intro 22279
dne 22280
mp 13169 22275 22281
intro 22282
mp 6888 3885 3885
intro 22284
intro 22285
mp 13171 3885 22286
intro 22287
dne 22288
mp 6888 22283 22289
intro 22290
mp 13172 3885 3885
intro 22292
intro 22293
mp 13174 3885 22294
intro 22295
dne 22296
mp 13172 22291 22297
intro 22298
mp 13174 3885 10186
intro 22300
dne 22301
mp 379 22299 22302
intro 22303
mp 13175 3885 3885
intro 22305
intro 22306
mp 13177 3885 22307
intro 22308
dne 22309
mp 13175 22304 22310
intro 22311
mp 6813 3885 3885
intro 22313
intro 22314
mp 13177 3885 22315
intro 22316
dne 22317
mp 6813 22312 22318
intro 22319
mp 13178 22320 3885
mp 13789 3885 22321
intro 22322
gen 22323
mp 13180 3885 22324
intro 22325
dne 22326
mp 13696 3885 22327
intro 22328
gen 22329
mp 13183 3885 22330
intro 22331
dne 22332
mp 13603 3885 22333
intro 22334
gen 22335
mp 13186 3885 22336
intro 22337
dne 22338
mp 13511 3885 22339
intro 22340
gen 22341
mp 13189 3885 22342
intro 22343
dne 22344
mp 13420 3885 22345
intro 22346
gen 22347
mp 13192 3885 22348
intro 22349
dne 22350
mp 13342 3885 22351
intro 22352
gen 22353
mp 13195 3885 22354
intro 22355
dne 22356
mp 13295 3885 22357
intro 22358
gen 22359
mp 13198 3885 22360
intro 22361
dne 22362
mp 13248 3885 22363
intro 22364
gen 22365
mp 13201 3885 22366
intro 22367
dne 22368
intro 22369
mp 3182 3885 3885
intro 22371
intro 22372
mp 3184 3885 22373
intro 22374
dne 22375
mp 3182 22370 22376
intro 22377
mp 3169 3885 3885
intro 22379
intro 22380
mp 3184 3885 22381
intro 22382
dne 22383
mp 3169 22378 22384
intro 22385
mp 3185 3885 3885
intro 22387
intro 22388
mp 3187 3885 22389
intro 22390
dne 22391
mp 3185 22386 22392
intro 22393
mp 3155 3885 3885
intro 22395
intro 22396
mp 3187 3885 22397
intro 22398
dne 22399
mp 3155 22394 22400
intro 22401
mp 3188 3885 3885
intro 22403
intro 22404
mp 3190 3885 22405
intro 22406
dne 22407
mp 3188 22402 22408
intro 22409
mp 3190 3885 10186
intro 22411
dne 22412
mp 379 22410 22413
intro 22414
mp 3191 3885 3885
intro 22416
intro 22417
mp 3193 3885 22418
intro 22419
dne 22420
mp 3191 22415 22421
intro 22422
mp 3140 3885 3885
intro 22424
intro 22425
mp 3193 3885 22426
intro 22427
dne 22428
mp 3140 22423 22429
intro 22430
mp 3194 22431 3885
mp 13167 3885 22432
intro 22433
gen 22434
mp 3196 3885 22435
intro 22436
dne 22437
mp 13120 3885 22438
intro 22439
gen 22440
mp 3199 3885 22441
intro 22442
dne 22443
mp 13073 3885 22444
intro 22445
gen 22446
mp 3202 3885 22447
intro 22448
dne 22449
mp 13026 3885 22450
intro 22451
gen 22452
mp 3205 3885 22453
intro 22454
dne 22455
mp 12979 3885 22456
intro 22457
gen 22458
mp 3208 3885 22459
intro 22460
dne 22461
mp 12932 3885 22462
intro 22463
gen 22464
mp 3211 3885 22465
intro 22466
dne 22467
mp 12885 3885 22468
intro 22469
gen 22470
mp 3214 3885 22471
intro 22472
dne 22473
mp 5425 3885 22474
intro 22475
gen 22476
mp 3217 3885 22477
intro 22478
dne 22479
intro 22480
intro 22481
intro 22482
intro 22483
gen 22484
gen 22485
gen 22486
gen 22487
gen 22488
mp 3336 12850 22489
intro 22490
imp 752 89
spec 10278 1 10279
spec 10290 1 10291
spec 97 1 3885
mp 97 22494 22495
subst 191 0 1 3885 10296
mp 191 3885 22497
intro 22498
mp 10288 22496 22499
mp 229 22493 22500
subst 752 51 1 3885 10303
mp 752 3885 22502
intro 22503
mp 10272 22501 22504
imp 3635 89
all 22506
imp 22507 89
imp 3089 2887
imp 22509 89
imp 22510 89
imp 379 22511
imp 22512 89
imp 22513 89
imp 3075 22514
imp 22515 89
imp 22516 89
all 22517
imp 22518 89
imp 22519 89
all 22520
imp 22521 89
imp 22522 89
all 22523
imp 22524 89
imp 22525 89
all 22526
imp 22527 89
imp 22528 89
all 22529
imp 22530 89
imp 22531 89
all 22532
imp 22533 89
imp 22534 89
all 22535
imp 22536 89
imp 22537 89
all 22538
imp 22539 89
spec 22506 51 3885
imp 10410 2887
imp 22542 89
imp 22543 89
imp 379 22544
imp 22545 89
imp 22546 89
imp 3352 22547
imp 22548 89
imp 22549 89
all 22550
imp 22551 89
imp 22552 89
all 22553
imp 22554 89
imp 22555 89
all 22556
imp 22557 89
imp 22558 89
all 22559
imp 22560 89
imp 22561 89
all 22562
imp 22563 89
imp 22564 89
all 22565
imp 22566 89
imp 22567 89
all 22568
imp 22569 89
imp 22570 89
all 22571
imp 22572 89
subst 10449 2871 5 3885 10547
subst 10448 10443 5 22574 10550
imp 3352 2893
imp 22576 89
imp 22577 89
all 22578
imp 22579 89
imp 22580 89
all 22581
imp 22582 89
imp 22583 89
all 22584
imp 22585 89
imp 22586 89
all 22587
imp 22588 89
imp 22589 89
all 22590
imp 22591 89
imp 22592 89
all 22593
imp 22594 89
imp 22595 89
all 22596
imp 22597 89
imp 22598 89
all 22599
imp 22600 89
imp 2057 22601
spec 2921 17 3885
spec 22602 1 22603
mp 2057 22604 3885
subst 22573 10444 6 22575 22605
mp 22540 22541 22606
intro 22607
mp 22508 3885 22608
intro 22609
gen 22610
mp 10275 22505 22611
intro 22612
dne 22613
mp 3124 3885 22614
intro 22615
= 2789 2759
imp 22617 89
all 22618
imp 22619 89
+ 2764 1968
= 690 22621
imp 22622 89
all 22623
imp 22624 89
imp 22625 89
imp 22620 22626
imp 22627 89
imp 22628 2966
imp 22629 89
imp 22630 89
imp 379 22631
imp 22632 89
imp 22633 89
imp 2757 22634
imp 22635 89
imp 22636 89
all 22637
imp 22638 89
imp 22639 89
all 22640
imp 22641 89
imp 22642 89
all 22643
imp 22644 89
imp 22645 89
all 22646
imp 22647 89
imp 22648 89
all 22649
imp 22650 89
imp 22651 89
all 22652
imp 22653 89
imp 22654 89
all 22655
imp 22656 89
imp 22657 89
all 22658
imp 22659 89
spec 3122 0 3885
imp 10410 2966
imp 22662 89
imp 22663 89
imp 379 22664
imp 22665 89
imp 22666 89
imp 3075 22667
imp 22668 89
imp 22669 89
all 22670
imp 22671 89
imp 22672 89
all 22673
imp 22674 89
imp 22675 89
all 22676
imp 22677 89
imp 22678 89
all 22679
imp 22680 89
imp 22681 89
all 22682
imp 22683 89
imp 22684 89
all 22685
imp 22686 89
imp 22687 89
all 22688
imp 22689 89
imp 22690 89
all 22691
imp 22692 89
subst 3553 1 51 3885 4756
subst 10723 51 1 22694 10729
spec 2999 5 3885
mp 2057 22696 3885
subst 22693 742 193 22695 22697
mp 22660 22661 22698
intro 22699
mp 3124 3885 22700
intro 22701
mp 22492 22616 22702
intro 22703
dne 22704
mp 3124 3885 22705
intro 22706
imp 22628 3571
imp 22708 89
imp 22709 89
imp 379 22710
imp 22711 89
imp 22712 89
imp 2757 22713
imp 22714 89
imp 22715 89
all 22716
imp 22717 89
imp 22718 89
all 22719
imp 22720 89
imp 22721 89
all 22722
imp 22723 89
imp 22724 89
all 22725
imp 22726 89
imp 22727 89
all 22728
imp 22729 89
imp 22730 89
all 22731
imp 22732 89
imp 22733 89
all 22734
imp 22735 89
imp 22736 89
all 22737
imp 22738 89
spec 3122 5 3885
imp 3075 10416
imp 22741 89
imp 22742 89
all 22743
imp 22744 89
imp 22745 89
all 22746
imp 22747 89
imp 22748 89
all 22749
imp 22750 89
imp 22751 89
all 22752
imp 22753 89
imp 22754 89
all 22755
imp 22756 89
imp 22757 89
all 22758
imp 22759 89
imp 22760 89
all 22761
imp 22762 89
imp 22763 89
all 22764
imp 22765 89
subst 3553 1 0 3885 4756
subst 10860 0 1 22767 10303
spec 3061 5 3885
mp 2057 22769 3885
subst 22766 51 193 22768 22770
mp 22739 22740 22771
intro 22772
mp 3124 3885 22773
intro 22774
mp 192 22707 22775
intro 22776
dne 22777
intro 22778
gen 22779
gen 22780
mp 3127 22491 22781
intro 22782
= 562 51
imp 22784 89
all 22785
imp 22786 89
imp 1609 1949
imp 1594 22788
imp 1579 22789
imp 22787 22790
all 22791
all 22792
all 22793
all 22794
* 51 364
s 22796
= 2871 22797
imp 22798 89
all 22799
imp 22800 89
* 1 22797
+ 22802 51
= 512 22803
imp 22804 89
all 22805
imp 22806 89
imp 22807 89
imp 22801 22808
imp 22809 89
* 51 112
s 22811
= 216 22812
imp 22813 89
all 22814
imp 22815 89
* 1 22812
+ 22817 0
= 127 22818
imp 22819 89
all 22820
imp 22821 89
imp 22822 89
imp 22816 22823
imp 22824 89
* 51 5
s 22826
= 2002 22827
imp 22828 89
all 22829
imp 22830 89
* 1 22827
+ 22832 519
= 17 22833
imp 22834 89
all 22835
imp 22836 89
imp 22837 89
imp 22831 22838
imp 22839 89
imp 22840 89
imp 22825 22841
imp 22842 89
imp 22843 89
imp 22810 22844
imp 22845 89
imp 22846 89
imp 22795 22847
imp 22848 89
imp 22849 89
all 22850
imp 22851 89
imp 22852 89
all 22853
imp 22854 89
imp 22855 89
all 22856
imp 22857 89
imp 22858 89
all 22859
imp 22860 89
imp 22861 89
all 22862
imp 22863 89
imp 22864 89
all 22865
= 1 1
imp 10927 22867
imp 10926 22868
= 169 0
imp 22870 89
all 22871
imp 22872 89
= 7 0
imp 22874 89
all 22875
imp 22876 89
* 168 0
s 22878
= 2871 22879
imp 22880 89
all 22881
imp 22882 89
* 1 22879
+ 22884 51
= 0 22885
imp 22886 89
all 22887
imp 22888 89
imp 22889 89
imp 22883 22890
imp 22891 89
= 562 22879
imp 22893 89
all 22894
imp 22895 89
+ 22884 127
= 0 22897
imp 22898 89
all 22899
imp 22900 89
imp 22901 89
imp 22896 22902
imp 22903 89
= 665 22879
imp 22905 89
all 22906
imp 22907 89
+ 22884 112
= 0 22909
imp 22910 89
all 22911
imp 22912 89
imp 22913 89
imp 22908 22914
imp 22915 89
* 6 0
s 22917
= 818 22918
imp 22919 89
all 22920
imp 22921 89
* 1 22918
+ 22923 364
= 0 22924
imp 22925 89
all 22926
imp 22927 89
imp 22928 89
imp 22922 22929
imp 22930 89
= 665 22918
imp 22932 89
all 22933
imp 22934 89
+ 22923 112
= 0 22936
imp 22937 89
all 22938
imp 22939 89
imp 22940 89
imp 22935 22941
imp 22942 89
= 850 22918
imp 22944 89
all 22945
imp 22946 89
+ 22923 512
= 0 22948
imp 22949 89
all 22950
imp 22951 89
imp 22952 89
imp 22947 22953
imp 22954 89
imp 22955 89
imp 22943 22956
imp 22957 89
imp 22958 89
imp 22931 22959
imp 22960 89
imp 22961 89
imp 22916 22962
imp 22963 89
imp 22964 89
imp 22904 22965
imp 22966 89
imp 22967 89
imp 22892 22968
imp 22969 89
imp 22970 89
imp 22877 22971
imp 22972 89
imp 22973 89
imp 22873 22974
imp 22975 89
imp 22976 89
all 22977
imp 22978 89
imp 22979 89
all 22980
imp 22981 89
imp 22982 89
all 22983
imp 22984 89
imp 10940 22985
imp 10939 22986
all 22987
all 22988
imp 22989 89
imp 11083 22990
imp 22991 89
imp 22992 89
imp 11081 22993
imp 22994 89
imp 22995 89
imp 22869 22996
imp 22997 89
imp 22998 89
imp 11077 22999
imp 23000 89
= 562 0
imp 23002 89
all 23003
imp 23004 89
* 561 0
s 23006
= 665 23007
imp 23008 89
all 23009
imp 23010 89
* 1 23007
+ 23012 112
= 0 23013
imp 23014 89
all 23015
imp 23016 89
imp 23017 89
imp 23011 23018
imp 23019 89
= 169 23007
imp 23021 89
all 23022
imp 23023 89
+ 23012 17
= 0 23025
imp 23026 89
all 23027
imp 23028 89
imp 23029 89
imp 23024 23030
imp 23031 89
= 7 23007
imp 23033 89
all 23034
imp 23035 89
+ 23012 5
= 0 23037
imp 23038 89
all 23039
imp 23040 89
imp 23041 89
imp 23036 23042
imp 23043 89
imp 737 10856
imp 736 23045
= 767 22879
imp 23047 89
all 23048
imp 23049 89
+ 22884 690
= 0 23051
imp 23052 89
all 23053
imp 23054 89
imp 23055 89
imp 23050 23056
imp 23057 89
imp 23058 22968
imp 23059 89
imp 23060 89
imp 765 23061
imp 23062 89
imp 23063 89
imp 761 23064
imp 23065 89
imp 23066 89
all 23067
imp 23068 89
imp 23069 89
all 23070
imp 23071 89
imp 23072 89
all 23073
imp 23074 89
imp 756 23075
imp 755 23076
all 23077
all 23078
imp 23079 89
imp 754 23080
imp 23081 89
imp 23082 89
imp 745 23083
imp 23084 89
imp 23085 89
imp 23046 23086
imp 23087 89
imp 23088 89
imp 735 23089
imp 23090 89
imp 23044 23091
imp 23032 23092
imp 23020 23093
imp 23005 23094
all 23095
all 23096
all 23097
all 23098
= 1 364
imp 737 23100
imp 736 23101
imp 23102 23086
imp 23103 89
imp 23104 89
imp 735 23105
imp 23106 89
imp 23044 23107
imp 23032 23108
imp 23020 23109
imp 23005 23110
all 23111
all 23112
all 23113
all 23114
imp 10927 3553
imp 10926 23116
imp 23117 22996
imp 23118 89
imp 23119 89
imp 11077 23120
imp 23121 89
imp 736 11147
imp 23123 1944
imp 23124 89
imp 23125 89
imp 735 23126
imp 23127 89
imp 1609 23128
imp 1594 23129
imp 1579 23130
imp 22787 23131
all 23132
all 23133
all 23134
all 23135
imp 23136 22847
imp 23137 89
imp 23138 89
all 23139
imp 23140 89
imp 23141 89
all 23142
imp 23143 89
imp 23144 89
all 23145
imp 23146 89
imp 23147 89
all 23148
imp 23149 89
imp 23150 89
all 23151
imp 23152 89
imp 23153 89
all 23154
imp 23155 89
imp 23122 23156
imp 23115 23157
= 1 512
imp 737 23159
imp 736 23160
imp 23161 23086
imp 23162 89
imp 23163 89
imp 735 23164
imp 23165 89
imp 23044 23166
imp 23032 23167
imp 23020 23168
imp 23005 23169
all 23170
all 23171
all 23172
all 23173
imp 737 6077
imp 10926 23175
imp 756 22985
imp 10939 23177
all 23178
all 23179
imp 23180 89
imp 11150 23181
imp 23182 89
imp 23183 89
imp 11149 23184
imp 23185 89
imp 23186 89
imp 23176 23187
imp 23188 89
imp 23189 89
imp 11145 23190
imp 23191 89
imp 2925 1944
imp 23193 89
imp 23194 89
imp 735 23195
imp 23196 89
imp 1609 23197
imp 1594 23198
imp 1579 23199
imp 22787 23200
all 23201
all 23202
all 23203
all 23204
= 767 22812
imp 23206 89
all 23207
imp 23208 89
+ 22817 690
= 127 23210
imp 23211 89
all 23212
imp 23213 89
imp 23214 89
imp 23209 23215
imp 23216 89
imp 23217 22841
imp 23218 89
imp 23219 89
imp 22810 23220
imp 23221 89
imp 23222 89
imp 23205 23223
imp 23224 89
imp 23225 89
all 23226
imp 23227 89
imp 23228 89
all 23229
imp 23230 89
imp 23231 89
all 23232
imp 23233 89
imp 23234 89
all 23235
imp 23236 89
imp 23237 89
all 23238
imp 23239 89
imp 23240 89
all 23241
imp 23242 89
imp 23192 23243
imp 23174 23244
all 23245
= 1 519
imp 737 23247
imp 736 23248
imp 23249 23086
imp 23250 89
imp 23251 89
imp 735 23252
imp 23253 89
imp 23044 23254
imp 23032 23255
imp 23020 23256
imp 23005 23257
all 23258
all 23259
all 23260
all 23261
imp 737 10724
imp 736 23263
imp 22877 23061
imp 23265 89
imp 23266 89
imp 22873 23267
imp 23268 89
imp 23269 89
all 23270
imp 23271 89
imp 23272 89
all 23273
imp 23274 89
imp 23275 89
all 23276
imp 23277 89
imp 756 23278
imp 755 23279
all 23280
all 23281
imp 23282 89
imp 754 23283
imp 23284 89
imp 23285 89
imp 745 23286
imp 23287 89
imp 23288 89
imp 23264 23289
imp 23290 89
imp 23291 89
imp 735 23292
imp 23293 89
imp 2744 1944
imp 23295 89
imp 23296 89
imp 735 23297
imp 23298 89
imp 1609 23299
imp 1594 23300
imp 1579 23301
imp 22787 23302
all 23303
all 23304
all 23305
all 23306
= 1969 22797
imp 23308 89
all 23309
imp 23310 89
+ 22802 757
= 512 23312
imp 23313 89
all 23314
imp 23315 89
imp 23316 89
imp 23311 23317
imp 23318 89
imp 23319 23220
imp 23320 89
imp 23321 89
imp 23307 23322
imp 23323 89
imp 23324 89
all 23325
imp 23326 89
imp 23327 89
all 23328
imp 23329 89
imp 23330 89
all 23331
imp 23332 89
imp 23333 89
all 23334
imp 23335 89
imp 23336 89
all 23337
imp 23338 89
imp 23339 89
all 23340
imp 23341 89
imp 23294 23342
imp 23262 23343
all 23344
all 23345
= 1 690
imp 737 23347
imp 736 23348
imp 23349 23086
imp 23350 89
imp 23351 89
imp 735 23352
imp 23353 89
imp 23044 23354
imp 23032 23355
imp 23020 23356
imp 1204 23357
all 23358
all 23359
all 23360
all 23361
imp 1809 1944
imp 23363 89
imp 23364 89
imp 735 23365
imp 23366 89
imp 1609 23367
imp 1594 23368
imp 1579 23369
imp 1954 23370
all 23371
all 23372
all 23373
all 23374
imp 23375 2024
imp 23376 89
imp 23377 89
all 23378
imp 23379 89
imp 23380 89
all 23381
imp 23382 89
imp 23383 89
all 23384
imp 23385 89
imp 23386 89
all 23387
imp 23388 89
imp 23389 89
all 23390
imp 23391 89
imp 23392 89
all 23393
imp 23394 89
imp 23091 23395
imp 23362 23396
all 23397
all 23398
all 23399
= 0 1648
imp 23401 89
all 23402
imp 23403 89
imp 23404 89
imp 1647 23405
imp 23406 89
= 1 757
imp 737 23408
imp 736 23409
= 0 1684
imp 23411 89
all 23412
imp 23413 89
imp 23414 89
imp 1683 23415
imp 23416 89
= 0 1720
imp 23418 89
all 23419
imp 23420 89
imp 23421 89
imp 1719 23422
imp 23423 89
imp 23424 89
imp 22943 23425
imp 23426 89
imp 23427 89
imp 22931 23428
imp 23429 89
imp 23430 89
imp 23417 23431
imp 23432 89
imp 23433 89
imp 22904 23434
imp 23435 89
imp 23436 89
imp 23058 23437
imp 23438 89
imp 23439 89
imp 765 23440
imp 23441 89
imp 23442 89
imp 761 23443
imp 23444 89
imp 23445 89
all 23446
imp 23447 89
imp 23448 89
all 23449
imp 23450 89
imp 23451 89
all 23452
imp 23453 89
imp 756 23454
imp 755 23455
all 23456
all 23457
imp 23458 89
imp 754 23459
imp 23460 89
imp 23461 89
imp 745 23462
imp 23463 89
imp 23464 89
imp 23410 23465
imp 23466 89
imp 23467 89
imp 735 23468
imp 23469 89
imp 23407 23470
imp 23032 23471
imp 23020 23472
imp 1204 23473
all 23474
all 23475
all 23476
all 23477
= 0 1857
imp 23479 89
all 23480
imp 23481 89
imp 23482 89
imp 1855 23483
imp 23484 89
= 0 1896
imp 23486 89
all 23487
imp 23488 89
imp 23489 89
imp 1894 23490
imp 23491 89
imp 23492 89
imp 22943 23493
imp 23494 89
imp 23495 89
imp 22931 23496
imp 23497 89
imp 23498 89
imp 23485 23499
imp 23500 89
imp 23501 89
imp 22904 23502
imp 23503 89
imp 23504 89
imp 23058 23505
imp 23506 89
imp 23507 89
imp 765 23508
imp 23509 89
imp 23510 89
imp 761 23511
imp 23512 89
imp 23513 89
all 23514
imp 23515 89
imp 23516 89
all 23517
imp 23518 89
imp 23519 89
all 23520
imp 23521 89
imp 756 23522
imp 755 23523
all 23524
all 23525
imp 23526 89
imp 754 23527
imp 23528 89
imp 23529 89
imp 745 23530
imp 23531 89
imp 23532 89
imp 23102 23533
imp 23534 89
imp 23535 89
imp 735 23536
imp 23537 89
imp 3339 1944
imp 23539 89
imp 23540 89
imp 735 23541
imp 23542 89
imp 1609 23543
imp 1594 23544
imp 1579 23545
imp 1954 23546
all 23547
all 23548
all 23549
all 23550
imp 23551 2024
imp 23552 89
imp 23553 89
all 23554
imp 23555 89
imp 23556 89
all 23557
imp 23558 89
imp 23559 89
all 23560
imp 23561 89
imp 23562 89
all 23563
imp 23564 89
imp 23565 89
all 23566
imp 23567 89
imp 23568 89
all 23569
imp 23570 89
imp 23538 23571
imp 23478 23572
all 23573
all 23574
all 23575
all 23576
imp 22943 1728
imp 23578 89
imp 23579 89
imp 22931 23580
imp 23581 89
imp 23582 89
imp 1691 23583
imp 23584 89
imp 23585 89
imp 22904 23586
imp 23587 89
imp 23588 89
imp 23058 23589
imp 23590 89
imp 23591 89
imp 765 23592
imp 23593 89
imp 23594 89
imp 761 23595
imp 23596 89
imp 23597 89
all 23598
imp 23599 89
imp 23600 89
all 23601
imp 23602 89
imp 23603 89
all 23604
imp 23605 89
imp 756 23606
imp 755 23607
all 23608
all 23609
imp 23610 89
imp 754 23611
imp 23612 89
imp 23613 89
imp 745 23614
imp 23615 89
imp 23616 89
imp 1825 23617
imp 23618 89
imp 23619 89
imp 735 23620
imp 23621 89
imp 1655 23622
imp 23032 23623
imp 23020 23624
imp 1204 23625
all 23626
all 23627
all 23628
all 23629
imp 22943 1904
imp 23631 89
imp 23632 89
imp 22931 23633
imp 23634 89
imp 23635 89
imp 1864 23636
imp 23637 89
imp 23638 89
imp 22904 23639
imp 23640 89
imp 23641 89
imp 23058 23642
imp 23643 89
imp 23644 89
imp 765 23645
imp 23646 89
imp 23647 89
imp 761 23648
imp 23649 89
imp 23650 89
all 23651
imp 23652 89
imp 23653 89
all 23654
imp 23655 89
imp 23656 89
all 23657
imp 23658 89
imp 756 23659
imp 755 23660
all 23661
all 23662
imp 23663 89
imp 754 23664
imp 23665 89
imp 23666 89
imp 745 23667
imp 23668 89
imp 23669 89
imp 23161 23670
imp 23671 89
imp 23672 89
imp 735 23673
imp 23674 89
imp 1389 1944
imp 23676 89
imp 23677 89
imp 735 23678
imp 23679 89
imp 1609 23680
imp 1594 23681
imp 1579 23682
imp 1954 23683
all 23684
all 23685
all 23686
all 23687
imp 23688 2024
imp 23689 89
imp 23690 89
all 23691
imp 23692 89
imp 23693 89
all 23694
imp 23695 89
imp 23696 89
all 23697
imp 23698 89
imp 23699 89
all 23700
imp 23701 89
imp 23702 89
all 23703
imp 23704 89
imp 23705 89
all 23706
imp 23707 89
imp 23675 23708
imp 23630 23709
all 23710
all 23711
all 23712
all 23713
all 23714
= 0 1636
imp 23716 89
all 23717
imp 23718 89
imp 23719 89
imp 1634 23720
imp 23721 89
= 0 1672
imp 23723 89
all 23724
imp 23725 89
imp 23726 89
imp 1671 23727
imp 23728 89
= 0 1708
imp 23730 89
all 23731
imp 23732 89
imp 23733 89
imp 1707 23734
imp 23735 89
imp 23736 1728
imp 23737 89
imp 23738 89
imp 22931 23739
imp 23740 89
imp 23741 89
imp 1691 23742
imp 23743 89
imp 23744 89
imp 23729 23745
imp 23746 89
imp 23747 89
imp 23058 23748
imp 23749 89
imp 23750 89
imp 765 23751
imp 23752 89
imp 23753 89
imp 761 23754
imp 23755 89
imp 23756 89
all 23757
imp 23758 89
imp 23759 89
all 23760
imp 23761 89
imp 23762 89
all 23763
imp 23764 89
imp 756 23765
imp 755 23766
all 23767
all 23768
imp 23769 89
imp 754 23770
imp 23771 89
imp 23772 89
imp 745 23773
imp 23774 89
imp 23775 89
imp 23123 23776
imp 23777 89
imp 23778 89
imp 735 23779
imp 23780 89
imp 1655 23781
imp 23722 23782
imp 23020 23783
imp 1204 23784
all 23785
all 23786
all 23787
all 23788
= 0 1842
imp 23790 89
all 23791
imp 23792 89
imp 23793 89
imp 1841 23794
imp 23795 89
= 0 1881
imp 23797 89
all 23798
imp 23799 89
imp 23800 89
imp 1880 23801
imp 23802 89
imp 23803 1904
imp 23804 89
imp 23805 89
imp 22931 23806
imp 23807 89
imp 23808 89
imp 1864 23809
imp 23810 89
imp 23811 89
imp 23796 23812
imp 23813 89
imp 23814 89
imp 23058 23815
imp 23816 89
imp 23817 89
imp 765 23818
imp 23819 89
imp 23820 89
imp 761 23821
imp 23822 89
imp 23823 89
all 23824
imp 23825 89
imp 23826 89
all 23827
imp 23828 89
imp 23829 89
all 23830
imp 23831 89
imp 756 23832
imp 755 23833
all 23834
all 23835
imp 23836 89
imp 754 23837
imp 23838 89
imp 23839 89
imp 745 23840
imp 23841 89
imp 23842 89
imp 23249 23843
imp 23844 89
imp 23845 89
imp 735 23846
imp 23847 89
imp 3968 1944
imp 23849 89
imp 23850 89
imp 735 23851
imp 23852 89
imp 1609 23853
imp 1594 23854
imp 1579 23855
imp 1954 23856
all 23857
all 23858
all 23859
all 23860
imp 23861 2024
imp 23862 89
imp 23863 89
all 23864
imp 23865 89
imp 23866 89
all 23867
imp 23868 89
imp 23869 89
all 23870
imp 23871 89
imp 23872 89
all 23873
imp 23874 89
imp 23875 89
all 23876
imp 23877 89
imp 23878 89
all 23879
imp 23880 89
imp 23848 23881
imp 23789 23882
all 23883
all 23884
all 23885
all 23886
all 23887
all 23888
imp 22931 1731
imp 23890 89
imp 23891 89
imp 1691 23892
imp 23893 89
imp 23894 89
imp 1679 23895
imp 23896 89
imp 23897 89
imp 23058 23898
imp 23899 89
imp 23900 89
imp 765 23901
imp 23902 89
imp 23903 89
imp 761 23904
imp 23905 89
imp 23906 89
all 23907
imp 23908 89
imp 23909 89
all 23910
imp 23911 89
imp 23912 89
all 23913
imp 23914 89
imp 756 23915
imp 755 23916
all 23917
all 23918
imp 23919 89
imp 754 23920
imp 23921 89
imp 23922 89
imp 745 23923
imp 23924 89
imp 23925 89
imp 2925 23926
imp 23927 89
imp 23928 89
imp 735 23929
imp 23930 89
imp 1655 23931
imp 1643 23932
imp 23020 23933
imp 1204 23934
all 23935
all 23936
all 23937
all 23938
imp 22931 1907
imp 23940 89
imp 23941 89
imp 1864 23942
imp 23943 89
imp 23944 89
imp 1849 23945
imp 23946 89
imp 23947 89
imp 23058 23948
imp 23949 89
imp 23950 89
imp 765 23951
imp 23952 89
imp 23953 89
imp 761 23954
imp 23955 89
imp 23956 89
all 23957
imp 23958 89
imp 23959 89
all 23960
imp 23961 89
imp 23962 89
all 23963
imp 23964 89
imp 756 23965
imp 755 23966
all 23967
all 23968
imp 23969 89
imp 754 23970
imp 23971 89
imp 23972 89
imp 745 23973
imp 23974 89
imp 23975 89
imp 23349 23976
imp 23977 89
imp 23978 89
imp 735 23979
imp 23980 89
imp 741 1944
imp 23982 89
imp 23983 89
imp 735 23984
imp 23985 89
imp 1609 23986
imp 1594 23987
imp 1579 23988
imp 1954 23989
all 23990
all 23991
all 23992
all 23993
imp 23994 2024
imp 23995 89
imp 23996 89
all 23997
imp 23998 89
imp 23999 89
all 24000
imp 24001 89
imp 24002 89
all 24003
imp 24004 89
imp 24005 89
all 24006
imp 24007 89
imp 24008 89
all 24009
imp 24010 89
imp 24011 89
all 24012
imp 24013 89
imp 23981 24014
imp 23939 24015
all 24016
all 24017
all 24018
all 24019
all 24020
all 24021
all 24022
= 0 1621
imp 24024 89
all 24025
imp 24026 89
imp 24027 89
imp 1619 24028
imp 24029 89
= 0 1660
imp 24031 89
all 24032
imp 24033 89
imp 24034 89
imp 1659 24035
imp 24036 89
= 0 1696
imp 24038 89
all 24039
imp 24040 89
imp 24041 89
imp 1695 24042
imp 24043 89
imp 24044 1731
imp 24045 89
imp 24046 89
imp 1691 24047
imp 24048 89
imp 24049 89
imp 1679 24050
imp 24051 89
imp 24052 89
imp 24037 24053
imp 24054 89
imp 24055 89
imp 765 24056
imp 24057 89
imp 24058 89
imp 761 24059
imp 24060 89
imp 24061 89
all 24062
imp 24063 89
imp 24064 89
all 24065
imp 24066 89
imp 24067 89
all 24068
imp 24069 89
imp 756 24070
imp 755 24071
all 24072
all 24073
imp 24074 89
imp 754 24075
imp 24076 89
imp 24077 89
imp 745 24078
imp 24079 89
imp 24080 89
imp 2744 24081
imp 24082 89
imp 24083 89
imp 735 24084
imp 24085 89
imp 1655 24086
imp 1643 24087
imp 24030 24088
imp 1204 24089
all 24090
all 24091
all 24092
all 24093
= 0 1830
imp 24095 89
all 24096
imp 24097 89
imp 24098 89
imp 1829 24099
imp 24100 89
= 0 1869
imp 24102 89
all 24103
imp 24104 89
imp 24105 89
imp 1868 24106
imp 24107 89
imp 24108 1907
imp 24109 89
imp 24110 89
imp 1864 24111
imp 24112 89
imp 24113 89
imp 1849 24114
imp 24115 89
imp 24116 89
imp 24101 24117
imp 24118 89
imp 24119 89
imp 765 24120
imp 24121 89
imp 24122 89
imp 761 24123
imp 24124 89
imp 24125 89
all 24126
imp 24127 89
imp 24128 89
all 24129
imp 24130 89
imp 24131 89
all 24132
imp 24133 89
imp 756 24134
imp 755 24135
all 24136
all 24137
imp 24138 89
imp 754 24139
imp 24140 89
imp 24141 89
imp 745 24142
imp 24143 89
imp 24144 89
imp 23410 24145
imp 24146 89
imp 24147 89
imp 735 24148
imp 24149 89
imp 4318 1944
imp 24151 89
imp 24152 89
imp 735 24153
imp 24154 89
imp 1609 24155
imp 1594 24156
imp 1579 24157
imp 1954 24158
all 24159
all 24160
all 24161
all 24162
imp 24163 2024
imp 24164 89
imp 24165 89
all 24166
imp 24167 89
imp 24168 89
all 24169
imp 24170 89
imp 24171 89
all 24172
imp 24173 89
imp 24174 89
all 24175
imp 24176 89
imp 24177 89
all 24178
imp 24179 89
imp 24180 89
all 24181
imp 24182 89
imp 24150 24183
imp 24094 24184
all 24185
all 24186
all 24187
all 24188
all 24189
all 24190
all 24191
all 24192
spec 2056 1 3885
spec 2055 0 24194
spec 24193 0 24195
spec 24023 0 24196
spec 23889 0 24197
spec 23715 0 24198
spec 23577 0 24199
spec 23400 0 24200
spec 23346 51 24201
spec 23246 0 24202
spec 23158 1 24203
= 562 127
imp 24205 89
all 24206
imp 24207 89
spec 181 112 3885
= 2 127
imp 24210 89
all 24211
imp 24212 89
= 818 0
imp 24214 89
all 24215
imp 24216 89
imp 97 9095
imp 24217 24218
= 850 17
imp 24220 89
all 24221
imp 24222 89
= 850 5
imp 24224 89
all 24225
imp 24226 89
imp 108 24227
imp 24223 24228
all 24229
spec 125 283 3885
spec 24230 0 24231
spec 24219 112 24232
mp 23005 24233 3885
spec 97 112 3885
mp 24213 24234 24235
mp 24208 24209 24236
intro 24237
dne 24238
intro 24239
intro 24240
intro 24241
intro 24242
gen 24243
gen 24244
gen 24245
gen 24246
mp 23099 24204 24247
= 216 51
imp 24249 89
all 24250
imp 24251 89
spec 19689 51 19690
spec 220 0 3885
mp 24252 24253 24254
subst 752 51 0 3885 10303
mp 12299 24255 24256
intro 24257
dne 24258
intro 24259
mp 11077 3885 24260
intro 4756
intro 24262
mp 22869 3885 24263
= 2871 742
imp 24265 89
all 24266
imp 24267 89
imp 10276 10272
spec 189 51 3885
spec 24269 742 24270
spec 92 742 3885
mp 24268 24271 24272
mp 10930 24273 3885
intro 24274
dne 24275
intro 24276
intro 24277
mp 11081 3885 24278
spec 181 742 3885
= 216 742
imp 24281 89
all 24282
imp 24283 89
= 747 5
imp 24285 89
all 24286
imp 24287 89
imp 229 24288
imp 10936 24289
= 747 17
imp 24291 89
all 24292
imp 24293 89
imp 108 24288
imp 24294 24295
all 24296
spec 125 746 3885
spec 24297 51 24298
spec 24290 742 24299
mp 10936 24300 3885
spec 102 51 3885
mp 24284 24301 24302
mp 11348 24280 24303
intro 24304
dne 24305
intro 24306
intro 24307
mp 11083 3885 24308
spec 19689 193 19690
spec 220 1 3885
mp 220 24310 24311
mp 10940 24312 3885
intro 24313
dne 24314
intro 24315
intro 24316
gen 24317
gen 24318
mp 22989 24309 24319
intro 24320
mp 22992 24279 24321
intro 24322
mp 22995 24264 24323
intro 24324
mp 22998 24261 24325
intro 24326
mp 23001 24248 24327
imp 2757 10872
imp 24329 89
imp 24330 89
all 24331
imp 24332 89
imp 24333 89
all 24334
imp 24335 89
imp 24336 89
all 24337
imp 24338 89
imp 24339 89
all 24340
imp 24341 89
imp 24342 89
all 24343
imp 24344 89
imp 24345 89
all 24346
imp 24347 89
imp 24348 89
all 24349
imp 24350 89
imp 24351 89
all 24352
imp 24353 89
imp 3012 4811
imp 24355 89
imp 24356 89
imp 379 24357
imp 24358 89
imp 24359 89
imp 3075 24360
imp 24361 89
imp 24362 89
all 24363
imp 24364 89
imp 24365 89
all 24366
imp 24367 89
imp 24368 89
all 24369
imp 24370 89
imp 24371 89
all 24372
imp 24373 89
imp 24374 89
all 24375
imp 24376 89
imp 24377 89
all 24378
imp 24379 89
imp 24380 89
all 24381
imp 24382 89
imp 24383 89
all 24384
imp 24385 89
imp 3012 10591
imp 24387 89
imp 24388 89
imp 379 24389
imp 24390 89
imp 24391 89
imp 3352 24392
imp 24393 89
imp 24394 89
all 24395
imp 24396 89
imp 24397 89
all 24398
imp 24399 89
imp 24400 89
all 24401
imp 24402 89
imp 24403 89
all 24404
imp 24405 89
imp 24406 89
all 24407
imp 24408 89
imp 24409 89
all 24410
imp 24411 89
imp 24412 89
all 24413
imp 24414 89
imp 24415 89
all 24416
imp 24417 89
imp 2870 5815
imp 24419 89
imp 24420 89
imp 3012 24421
imp 24422 89
imp 24423 89
imp 379 24424
imp 24425 89
imp 24426 89
imp 3140 24427
imp 24428 89
imp 24429 89
all 24430
imp 24431 89
imp 24432 89
all 24433
imp 24434 89
imp 24435 89
all 24436
imp 24437 89
imp 24438 89
all 24439
imp 24440 89
imp 24441 89
all 24442
imp 24443 89
imp 24444 89
all 24445
imp 24446 89
imp 24447 89
all 24448
imp 24449 89
imp 24450 89
all 24451
imp 24452 89
imp 2870 6362
imp 24454 89
imp 24455 89
imp 3012 24456
imp 24457 89
imp 24458 89
imp 379 24459
imp 24460 89
imp 24461 89
imp 3981 24462
imp 24463 89
imp 24464 89
all 24465
imp 24466 89
imp 24467 89
all 24468
imp 24469 89
imp 24470 89
all 24471
imp 24472 89
imp 24473 89
all 24474
imp 24475 89
imp 24476 89
all 24477
imp 24478 89
imp 24479 89
all 24480
imp 24481 89
imp 24482 89
all 24483
imp 24484 89
imp 24485 89
all 24486
imp 24487 89
imp 2870 6477
imp 24489 89
imp 24490 89
imp 3012 24491
imp 24492 89
imp 24493 89
imp 379 24494
imp 24495 89
imp 24496 89
imp 4157 24497
imp 24498 89
imp 24499 89
all 24500
imp 24501 89
imp 24502 89
all 24503
imp 24504 89
imp 24505 89
all 24506
imp 24507 89
imp 24508 89
all 24509
imp 24510 89
imp 24511 89
all 24512
imp 24513 89
imp 24514 89
all 24515
imp 24516 89
imp 24517 89
all 24518
imp 24519 89
imp 24520 89
all 24521
imp 24522 89
imp 3968 21451
imp 24524 89
imp 24525 89
imp 735 24526
imp 24527 89
imp 2507 24528
imp 2495 24529
imp 21400 24530
imp 2121 24531
all 24532
all 24533
all 24534
all 24535
= 937 3005
imp 24537 89
all 24538
imp 24539 89
imp 24540 89
imp 3004 24541
imp 24542 89
imp 24543 24456
imp 24544 89
imp 24545 89
imp 379 24546
imp 24547 89
imp 24548 89
imp 24536 24549
imp 24550 89
imp 24551 89
all 24552
imp 24553 89
imp 24554 89
all 24555
imp 24556 89
imp 24557 89
all 24558
imp 24559 89
imp 24560 89
all 24561
imp 24562 89
imp 24563 89
all 24564
imp 24565 89
imp 24566 89
all 24567
imp 24568 89
imp 24569 89
all 24570
imp 24571 89
spec 24521 364 3885
imp 1389 21538
imp 24574 89
imp 24575 89
imp 735 24576
imp 24577 89
imp 2507 24578
imp 2495 24579
imp 8781 24580
imp 2121 24581
all 24582
all 24583
all 24584
all 24585
= 2871 7245
imp 24587 89
all 24588
imp 24589 89
+ 7250 51
= 981 24591
imp 24592 89
all 24593
imp 24594 89
imp 24595 89
imp 24590 24596
imp 24597 89
imp 24598 24421
imp 24599 89
imp 24600 89
imp 379 24601
imp 24602 89
imp 24603 89
imp 24586 24604
imp 24605 89
imp 24606 89
all 24607
imp 24608 89
imp 24609 89
all 24610
imp 24611 89
imp 24612 89
all 24613
imp 24614 89
imp 24615 89
all 24616
imp 24617 89
imp 24618 89
all 24619
imp 24620 89
imp 24621 89
all 24622
imp 24623 89
spec 24570 127 3885
imp 3339 21651
imp 24626 89
imp 24627 89
imp 735 24628
imp 24629 89
imp 2507 24630
imp 21597 24631
imp 8886 24632
imp 2121 24633
all 24634
all 24635
all 24636
all 24637
= 2871 1890
imp 24639 89
all 24640
imp 24641 89
+ 1895 51
= 974 24643
imp 24644 89
all 24645
imp 24646 89
imp 24647 89
imp 24642 24648
imp 24649 89
= 757 2863
imp 24651 89
all 24652
imp 24653 89
imp 24654 89
imp 2862 24655
imp 24656 89
imp 24657 5767
imp 24658 89
imp 24659 89
imp 24650 24660
imp 24661 89
imp 24662 89
imp 379 24663
imp 24664 89
imp 24665 89
imp 24638 24666
imp 24667 89
imp 24668 89
all 24669
imp 24670 89
imp 24671 89
all 24672
imp 24673 89
imp 24674 89
all 24675
imp 24676 89
imp 24677 89
all 24678
imp 24679 89
imp 24680 89
all 24681
imp 24682 89
spec 24622 112 3885
imp 1809 21750
imp 24685 89
imp 24686 89
imp 735 24687
imp 24688 89
imp 2507 24689
imp 1643 24690
imp 1628 24691
imp 2121 24692
all 24693
all 24694
all 24695
all 24696
= 2871 7260
imp 24698 89
all 24699
imp 24700 89
+ 7265 51
= 1018 24702
imp 24703 89
all 24704
imp 24705 89
imp 24706 89
imp 24701 24707
imp 24708 89
imp 2772 4021
imp 24710 89
imp 24711 89
imp 24709 24712
imp 24713 89
imp 24714 89
imp 379 24715
imp 24716 89
imp 24717 89
imp 24697 24718
imp 24719 89
imp 24720 89
all 24721
imp 24722 89
imp 24723 89
all 24724
imp 24725 89
imp 24726 89
all 24727
imp 24728 89
imp 24729 89
all 24730
imp 24731 89
spec 24681 17 3885
imp 2744 21861
imp 24734 89
imp 24735 89
imp 735 24736
imp 24737 89
imp 21806 24738
imp 14100 24739
imp 14088 24740
imp 2121 24741
all 24742
all 24743
all 24744
all 24745
= 2871 7032
imp 24747 89
all 24748
imp 24749 89
+ 7037 51
= 757 24751
imp 24752 89
all 24753
imp 24754 89
imp 24755 89
imp 24750 24756
imp 24757 89
= 216 7159
imp 24759 89
all 24760
imp 24761 89
+ 7164 0
= 519 24763
imp 24764 89
all 24765
imp 24766 89
imp 24767 89
imp 24762 24768
imp 24769 89
= 364 3175
imp 24771 89
all 24772
imp 24773 89
imp 24774 89
imp 3174 24775
imp 24776 89
imp 24777 89
imp 24770 24778
imp 24779 89
imp 24780 89
imp 24758 24781
imp 24782 89
imp 24783 89
imp 379 24784
imp 24785 89
imp 24786 89
imp 24746 24787
imp 24788 89
imp 24789 89
all 24790
imp 24791 89
imp 24792 89
all 24793
imp 24794 89
imp 24795 89
all 24796
imp 24797 89
spec 24730 5 3885
spec 24796 1 3885
imp 23123 10122
imp 24801 89
imp 24802 89
imp 735 24803
imp 24804 89
imp 10021 24805
imp 10006 24806
imp 9991 24807
imp 22787 24808
all 24809
all 24810
all 24811
all 24812
= 7 51
imp 24814 89
all 24815
imp 24816 89
= 2871 7159
imp 24818 89
all 24819
imp 24820 89
+ 7164 51
= 519 24822
imp 24823 89
all 24824
imp 24825 89
imp 24826 89
imp 24821 24827
imp 24828 89
= 216 425
imp 24830 89
all 24831
imp 24832 89
+ 19877 0
= 364 24834
imp 24835 89
all 24836
imp 24837 89
imp 24838 89
imp 24833 24839
imp 24840 89
= 767 21971
imp 24842 89
all 24843
imp 24844 89
+ 21976 690
= 112 24846
imp 24847 89
all 24848
imp 24849 89
imp 24850 89
imp 24845 24851
imp 24852 89
imp 24853 89
imp 24841 24854
imp 24855 89
imp 24856 89
imp 24829 24857
imp 24858 89
imp 24859 89
imp 24817 24860
imp 24861 89
imp 24862 89
imp 24813 24863
imp 24864 89
imp 24865 89
all 24866
imp 24867 89
spec 3040 51 3885
imp 24252 22847
imp 24870 89
imp 24871 89
imp 22795 24872
imp 24873 89
spec 24866 0 3885
mp 22795 3885 3885
mp 24252 3885 24254
mp 22810 3885 3885
mp 22825 3885 3885
mp 22840 24879 3885
intro 24880
mp 22843 24878 24881
intro 24882
mp 22846 24877 24883
intro 24884
mp 24871 24876 24885
intro 24886
mp 24874 24875 24887
intro 24888
mp 24868 24869 24889
intro 24890
mp 3042 24800 24891
intro 24892
mp 24798 24799 24893
intro 24894
mp 24732 24733 24895
intro 24896
mp 24683 24684 24897
intro 24898
mp 24624 24625 24899
intro 24900
mp 24572 24573 24901
intro 24902
intro 24903
mp 22840 3885 3885
intro 24905
intro 24906
mp 22842 3885 24907
intro 24908
dne 24909
mp 22840 24904 24910
intro 24911
intro 24879
intro 24913
mp 22842 3885 24914
intro 24915
dne 24916
mp 22825 24912 24917
intro 24918
mp 22843 3885 3885
intro 24920
intro 24921
mp 22845 3885 24922
intro 24923
dne 24924
mp 22843 24919 24925
intro 24926
intro 24878
intro 24928
mp 22845 3885 24929
intro 24930
dne 24931
mp 22810 24927 24932
intro 24933
mp 22846 3885 3885
intro 24935
intro 24936
mp 22848 3885 24937
intro 24938
dne 24939
mp 22846 24934 24940
intro 24941
intro 24876
intro 24943
mp 22848 3885 24944
intro 24945
dne 24946
mp 22795 24942 24947
intro 24948
mp 22849 24949 3885
mp 24523 3885 24950
intro 24951
gen 24952
mp 22851 3885 24953
intro 24954
dne 24955
mp 24488 3885 24956
intro 24957
gen 24958
mp 22854 3885 24959
intro 24960
dne 24961
mp 24453 3885 24962
intro 24963
gen 24964
mp 22857 3885 24965
intro 24966
dne 24967
mp 24418 3885 24968
intro 24969
gen 24970
mp 22860 3885 24971
intro 24972
dne 24973
mp 24386 3885 24974
intro 24975
gen 24976
mp 22863 3885 24977
intro 24978
dne 24979
mp 24354 3885 24980
intro 24981
gen 24982
mp 22866 24328 24983
intro 24984
dne 24985
intro 24986
gen 24987
mp 3062 22783 24988
intro 24989
= 747 22797
imp 24991 89
all 24992
imp 24993 89
+ 22802 742
= 512 24995
imp 24996 89
all 24997
imp 24998 89
imp 24999 89
imp 24994 25000
imp 25001 89
= 216 22827
imp 25003 89
all 25004
imp 25005 89
+ 22832 0
= 17 25007
imp 25008 89
all 25009
imp 25010 89
imp 25011 89
imp 25006 25012
imp 25013 89
imp 25014 89
imp 22825 25015
imp 25016 89
imp 25017 89
imp 25002 25018
imp 25019 89
imp 25020 89
imp 22795 25021
imp 25022 89
imp 25023 89
all 25024
imp 25025 89
imp 25026 89
all 25027
imp 25028 89
imp 25029 89
all 25030
imp 25031 89
imp 25032 89
all 25033
imp 25034 89
imp 25035 89
all 25036
imp 25037 89
imp 25038 89
all 25039
imp 11339 12299
imp 10927 10287
imp 11341 25042
imp 10927 10927
imp 11343 25044
imp 10927 12299
imp 11348 25046
= 747 22879
imp 25048 89
all 25049
imp 25050 89
+ 22884 742
= 0 25052
imp 25053 89
all 25054
imp 25055 89
imp 25056 89
imp 25051 25057
imp 25058 89
= 216 22918
imp 25060 89
all 25061
imp 25062 89
+ 22923 0
= 0 25064
imp 25065 89
all 25066
imp 25067 89
imp 25068 89
imp 25063 25069
imp 25070 89
imp 25071 89
imp 22943 25072
imp 25073 89
imp 25074 89
imp 22931 25075
imp 25076 89
imp 25077 89
imp 22916 25078
imp 25079 89
imp 25080 89
imp 22904 25081
imp 25082 89
imp 25083 89
imp 25059 25084
imp 25085 89
imp 25086 89
imp 22877 25087
imp 25088 89
imp 25089 89
imp 22873 25090
imp 25091 89
imp 25092 89
all 25093
imp 25094 89
imp 25095 89
all 25096
imp 25097 89
imp 25098 89
all 25099
imp 25100 89
imp 10940 25101
imp 11350 25102
all 25103
all 25104
imp 25105 89
imp 25047 25106
imp 25107 89
imp 25108 89
imp 25045 25109
imp 25110 89
imp 25111 89
imp 25043 25112
imp 25113 89
imp 25114 89
imp 25041 25115
imp 25116 89
imp 11341 23116
imp 25059 22968
imp 25119 89
imp 25120 89
imp 22877 25121
imp 25122 89
imp 25123 89
imp 22873 25124
imp 25125 89
imp 25126 89
all 25127
imp 25128 89
imp 25129 89
all 25130
imp 25131 89
imp 25132 89
all 25133
imp 25134 89
imp 10940 25135
imp 11350 25136
all 25137
all 25138
imp 25139 89
imp 11478 25140
imp 25141 89
imp 25142 89
imp 11477 25143
imp 25144 89
imp 25145 89
imp 25118 25146
imp 25147 89
imp 25148 89
imp 11475 25149
imp 25150 89
imp 25002 22844
imp 25152 89
imp 25153 89
imp 23136 25154
imp 25155 89
imp 25156 89
all 25157
imp 25158 89
imp 25159 89
all 25160
imp 25161 89
imp 25162 89
all 25163
imp 25164 89
imp 25165 89
all 25166
imp 25167 89
imp 25168 89
all 25169
imp 25170 89
imp 25171 89
all 25172
imp 25173 89
imp 25151 25174
imp 23115 25175
imp 11341 23175
imp 756 25135
imp 11350 25178
all 25179
all 25180
imp 25181 89
imp 11543 25182
imp 25183 89
imp 25184 89
imp 11542 25185
imp 25186 89
imp 25187 89
imp 25177 25188
imp 25189 89
imp 25190 89
imp 11540 25191
imp 25192 89
imp 25002 23220
imp 25194 89
imp 25195 89
imp 23205 25196
imp 25197 89
imp 25198 89
all 25199
imp 25200 89
imp 25201 89
all 25202
imp 25203 89
imp 25204 89
all 25205
imp 25206 89
imp 25207 89
all 25208
imp 25209 89
imp 25210 89
all 25211
imp 25212 89
imp 25213 89
all 25214
imp 25215 89
imp 25193 25216
imp 23174 25217
all 25218
spec 23346 742 24201
spec 25219 0 25220
spec 25176 0 25221
mp 23099 25222 24247
spec 19689 742 19690
= 10454 742
spec 24282 51 3885
subst 10722 742 10454 10481 10729
mp 25225 25226 25227
intro 25228
mp 24284 25224 25229
subst 10722 742 0 3885 10729
mp 12303 25230 25231
intro 25232
dne 25233
intro 25234
mp 25041 3885 25235
subst 10722 742 51 3885 10729
mp 10930 24273 25237
intro 25238
dne 25239
intro 25240
intro 25241
mp 25043 3885 25242
intro 3885
intro 25244
mp 25045 3885 25245
imp 10276 24288
imp 11348 25247
spec 24297 742 24298
spec 25248 742 25249
mp 11348 25250 3885
mp 24268 25251 24272
mp 11348 24280 25252
intro 25253
dne 25254
intro 25255
intro 25256
mp 25047 3885 25257
mp 25105 25258 24319
intro 25259
mp 25108 25246 25260
intro 25261
mp 25111 25243 25262
intro 25263
mp 25114 25236 25264
intro 25265
mp 25117 25223 25266
imp 2757 2972
imp 25268 89
imp 25269 89
all 25270
imp 25271 89
imp 25272 89
all 25273
imp 25274 89
imp 25275 89
all 25276
imp 25277 89
imp 25278 89
all 25279
imp 25280 89
imp 25281 89
all 25282
imp 25283 89
imp 25284 89
all 25285
imp 25286 89
imp 25287 89
all 25288
imp 25289 89
imp 25290 89
all 25291
imp 25292 89
imp 3075 2972
imp 25294 89
imp 25295 89
all 25296
imp 25297 89
imp 25298 89
all 25299
imp 25300 89
imp 25301 89
all 25302
imp 25303 89
imp 25304 89
all 25305
imp 25306 89
imp 25307 89
all 25308
imp 25309 89
imp 25310 89
all 25311
imp 25312 89
imp 25313 89
all 25314
imp 25315 89
imp 25316 89
all 25317
imp 25318 89
imp 3352 2972
imp 25320 89
imp 25321 89
all 25322
imp 25323 89
imp 25324 89
all 25325
imp 25326 89
imp 25327 89
all 25328
imp 25329 89
imp 25330 89
all 25331
imp 25332 89
imp 25333 89
all 25334
imp 25335 89
imp 25336 89
all 25337
imp 25338 89
imp 25339 89
all 25340
imp 25341 89
imp 25342 89
all 25343
imp 25344 89
imp 3140 2972
imp 25346 89
imp 25347 89
all 25348
imp 25349 89
imp 25350 89
all 25351
imp 25352 89
imp 25353 89
all 25354
imp 25355 89
imp 25356 89
all 25357
imp 25358 89
imp 25359 89
all 25360
imp 25361 89
imp 25362 89
all 25363
imp 25364 89
imp 25365 89
all 25366
imp 25367 89
imp 25368 89
all 25369
imp 25370 89
imp 3981 2972
imp 25372 89
imp 25373 89
all 25374
imp 25375 89
imp 25376 89
all 25377
imp 25378 89
imp 25379 89
all 25380
imp 25381 89
imp 25382 89
all 25383
imp 25384 89
imp 25385 89
all 25386
imp 25387 89
imp 25388 89
all 25389
imp 25390 89
imp 25391 89
all 25392
imp 25393 89
imp 25394 89
all 25395
imp 25396 89
imp 4157 2972
imp 25398 89
imp 25399 89
all 25400
imp 25401 89
imp 25402 89
all 25403
imp 25404 89
imp 25405 89
all 25406
imp 25407 89
imp 25408 89
all 25409
imp 25410 89
imp 25411 89
all 25412
imp 25413 89
imp 25414 89
all 25415
imp 25416 89
imp 25417 89
all 25418
imp 25419 89
imp 25420 89
all 25421
imp 25422 89
= 937 2943
imp 25424 89
all 25425
imp 25426 89
imp 25427 89
imp 2942 25428
imp 25429 89
imp 25430 2966
imp 25431 89
imp 25432 89
imp 379 25433
imp 25434 89
imp 25435 89
imp 24536 25436
imp 25437 89
imp 25438 89
all 25439
imp 25440 89
imp 25441 89
all 25442
imp 25443 89
imp 25444 89
all 25445
imp 25446 89
imp 25447 89
all 25448
imp 25449 89
imp 25450 89
all 25451
imp 25452 89
imp 25453 89
all 25454
imp 25455 89
imp 25456 89
all 25457
imp 25458 89
spec 25421 364 3885
= 747 7245
imp 25461 89
all 25462
imp 25463 89
+ 7250 742
= 981 25465
imp 25466 89
all 25467
imp 25468 89
imp 25469 89
imp 25464 25470
imp 25471 89
imp 25472 2966
imp 25473 89
imp 25474 89
imp 379 25475
imp 25476 89
imp 25477 89
imp 24586 25478
imp 25479 89
imp 25480 89
all 25481
imp 25482 89
imp 25483 89
all 25484
imp 25485 89
imp 25486 89
all 25487
imp 25488 89
imp 25489 89
all 25490
imp 25491 89
imp 25492 89
all 25493
imp 25494 89
imp 25495 89
all 25496
imp 25497 89
spec 25457 127 3885
= 747 1890
imp 25500 89
all 25501
imp 25502 89
+ 1895 742
= 974 25504
imp 25505 89
all 25506
imp 25507 89
imp 25508 89
imp 25503 25509
imp 25510 89
imp 24657 2963
imp 25512 89
imp 25513 89
imp 25511 25514
imp 25515 89
imp 25516 89
imp 379 25517
imp 25518 89
imp 25519 89
imp 24638 25520
imp 25521 89
imp 25522 89
all 25523
imp 25524 89
imp 25525 89
all 25526
imp 25527 89
imp 25528 89
all 25529
imp 25530 89
imp 25531 89
all 25532
imp 25533 89
imp 25534 89
all 25535
imp 25536 89
spec 25496 112 3885
= 747 7260
imp 25539 89
all 25540
imp 25541 89
+ 7265 742
= 1018 25543
imp 25544 89
all 25545
imp 25546 89
imp 25547 89
imp 25542 25548
imp 25549 89
imp 2772 2963
imp 25551 89
imp 25552 89
imp 25550 25553
imp 25554 89
imp 25555 89
imp 379 25556
imp 25557 89
imp 25558 89
imp 24697 25559
imp 25560 89
imp 25561 89
all 25562
imp 25563 89
imp 25564 89
all 25565
imp 25566 89
imp 25567 89
all 25568
imp 25569 89
imp 25570 89
all 25571
imp 25572 89
spec 25535 17 3885
= 747 7032
imp 25575 89
all 25576
imp 25577 89
+ 7037 742
= 757 25579
imp 25580 89
all 25581
imp 25582 89
imp 25583 89
imp 25578 25584
imp 25585 89
= 364 2955
imp 25587 89
all 25588
imp 25589 89
imp 25590 89
imp 2954 25591
imp 25592 89
imp 25593 89
imp 24770 25594
imp 25595 89
imp 25596 89
imp 25586 25597
imp 25598 89
imp 25599 89
imp 379 25600
imp 25601 89
imp 25602 89
imp 24746 25603
imp 25604 89
imp 25605 89
all 25606
imp 25607 89
imp 25608 89
all 25609
imp 25610 89
imp 25611 89
all 25612
imp 25613 89
spec 25571 5 3885
spec 25612 1 3885
= 747 7159
imp 25617 89
all 25618
imp 25619 89
+ 7164 742
= 519 25621
imp 25622 89
all 25623
imp 25624 89
imp 25625 89
imp 25620 25626
imp 25627 89
= 216 21971
imp 25629 89
all 25630
imp 25631 89
+ 21976 0
= 112 25633
imp 25634 89
all 25635
imp 25636 89
imp 25637 89
imp 25632 25638
imp 25639 89
imp 25640 89
imp 24841 25641
imp 25642 89
imp 25643 89
imp 25628 25644
imp 25645 89
imp 25646 89
imp 24817 25647
imp 25648 89
imp 25649 89
imp 24813 25650
imp 25651 89
imp 25652 89
all 25653
imp 25654 89
spec 2978 51 3885
imp 24252 25021
imp 25657 89
imp 25658 89
imp 22795 25659
imp 25660 89
spec 25653 0 3885
mp 25002 3885 3885
mp 25014 24879 3885
intro 25664
mp 25017 25663 25665
intro 25666
mp 25020 24877 25667
intro 25668
mp 25658 24876 25669
intro 25670
mp 25661 25662 25671
intro 25672
mp 25655 25656 25673
intro 25674
mp 2980 25616 25675
intro 25676
mp 25614 25615 25677
intro 25678
mp 25573 25574 25679
intro 25680
mp 25537 25538 25681
intro 25682
mp 25498 25499 25683
intro 25684
mp 25459 25460 25685
intro 25686
intro 25687
mp 25014 3885 3885
intro 25689
intro 25690
mp 25016 3885 25691
intro 25692
dne 25693
mp 25014 25688 25694
intro 25695
mp 25016 3885 24914
intro 25697
dne 25698
mp 22825 25696 25699
intro 25700
mp 25017 3885 3885
intro 25702
intro 25703
mp 25019 3885 25704
intro 25705
dne 25706
mp 25017 25701 25707
intro 25708
intro 25663
intro 25710
mp 25019 3885 25711
intro 25712
dne 25713
mp 25002 25709 25714
intro 25715
mp 25020 3885 3885
intro 25717
intro 25718
mp 25022 3885 25719
intro 25720
dne 25721
mp 25020 25716 25722
intro 25723
mp 25022 3885 24944
intro 25725
dne 25726
mp 22795 25724 25727
intro 25728
mp 25023 25729 3885
mp 25423 3885 25730
intro 25731
gen 25732
mp 25025 3885 25733
intro 25734
dne 25735
mp 25397 3885 25736
intro 25737
gen 25738
mp 25028 3885 25739
intro 25740
dne 25741
mp 25371 3885 25742
intro 25743
gen 25744
mp 25031 3885 25745
intro 25746
dne 25747
mp 25345 3885 25748
intro 25749
gen 25750
mp 25034 3885 25751
intro 25752
dne 25753
mp 25319 3885 25754
intro 25755
gen 25756
mp 25037 3885 25757
intro 25758
dne 25759
mp 25293 3885 25760
intro 25761
gen 25762
mp 25040 25267 25763
intro 25764
dne 25765
intro 25766
gen 25767
mp 3000 24990 25768
intro 25769
s 2001
s 25771
s 25772
+ 25773 1
= 25774 22797
imp 25775 89
all 25776
imp 25777 89
+ 22802 25772
= 512 25779
imp 25780 89
all 25781
imp 25782 89
imp 25783 89
imp 25778 25784
imp 25785 89
= 2871 22827
imp 25787 89
all 25788
imp 25789 89
+ 22832 51
= 17 25791
imp 25792 89
all 25793
imp 25794 89
imp 25795 89
imp 25790 25796
imp 25797 89
imp 25798 89
imp 22825 25799
imp 25800 89
imp 25801 89
imp 25786 25802
imp 25803 89
imp 25804 89
imp 23136 25805
imp 25806 89
imp 25807 89
all 25808
imp 25809 89
imp 25810 89
all 25811
imp 25812 89
imp 25813 89
all 25814
imp 25815 89
imp 25816 89
all 25817
imp 25818 89
imp 25819 89
all 25820
imp 25821 89
imp 25822 89
all 25823
= 10444 0
imp 25825 10926
= 10444 51
= 51 5
imp 10927 25828
imp 25827 25829
= 10444 742
imp 10927 10924
imp 25831 25832
= 747 10446
imp 25834 89
all 25835
imp 25836 89
imp 10927 10926
imp 25837 25838
s 168
s 25840
= 25841 6
s 849
s 25843
s 25844
+ 25845 1
= 25846 22879
imp 25847 89
all 25848
imp 25849 89
+ 22884 25844
= 0 25851
imp 25852 89
all 25853
imp 25854 89
imp 25855 89
imp 25850 25856
imp 25857 89
= 2871 22918
imp 25859 89
all 25860
imp 25861 89
+ 22923 51
= 0 25863
imp 25864 89
all 25865
imp 25866 89
imp 25867 89
imp 25862 25868
imp 25869 89
imp 25870 89
imp 22943 25871
imp 25872 89
imp 25873 89
imp 22931 25874
imp 25875 89
imp 25876 89
imp 22916 25877
imp 25878 89
imp 25879 89
imp 22904 25880
imp 25881 89
imp 25882 89
imp 25858 25883
imp 25884 89
imp 25885 89
imp 22877 25886
imp 25887 89
imp 25888 89
imp 22873 25889
imp 25890 89
imp 25891 89
all 25892
imp 25893 89
imp 25894 89
all 25895
imp 25896 89
imp 25897 89
all 25898
imp 25899 89
imp 10940 25900
imp 25842 25901
all 25902
all 25903
imp 25904 89
imp 25839 25905
imp 25906 89
imp 25907 89
imp 25833 25908
imp 25909 89
imp 25910 89
imp 25830 25911
imp 25912 89
imp 25913 89
imp 25826 25914
imp 25915 89
= 10446 0
imp 25917 752
= 10446 51
imp 10927 6077
imp 25919 25920
= 10446 742
imp 25922 11080
= 747 25841
imp 25924 89
all 25925
imp 25926 89
imp 25927 11082
s 283
s 25929
= 25930 6
= 25774 22879
imp 25932 89
all 25933
imp 25934 89
+ 22884 25772
= 0 25936
imp 25937 89
all 25938
imp 25939 89
imp 25940 89
imp 25935 25941
imp 25942 89
imp 25943 22968
imp 25944 89
imp 25945 89
imp 22877 25946
imp 25947 89
imp 25948 89
imp 22873 25949
imp 25950 89
imp 25951 89
all 25952
imp 25953 89
imp 25954 89
all 25955
imp 25956 89
imp 25957 89
all 25958
imp 25959 89
imp 10940 25960
imp 25931 25961
all 25962
all 25963
imp 25964 89
imp 25928 25965
imp 25966 89
imp 25967 89
imp 25923 25968
imp 25969 89
imp 25970 89
imp 25921 25971
imp 25972 89
imp 25973 89
imp 25918 25974
imp 25975 89
s 766
s 25977
s 25978
+ 25979 1
= 25980 22797
imp 25981 89
all 25982
imp 25983 89
+ 22802 25978
= 512 25985
imp 25986 89
all 25987
imp 25988 89
imp 25989 89
imp 25984 25990
imp 25991 89
imp 25992 22844
imp 25993 89
imp 25994 89
imp 23205 25995
imp 25996 89
imp 25997 89
all 25998
imp 25999 89
imp 26000 89
all 26001
imp 26002 89
imp 26003 89
all 26004
imp 26005 89
imp 26006 89
all 26007
imp 26008 89
imp 26009 89
all 26010
imp 26011 89
imp 26012 89
all 26013
imp 26014 89
imp 25976 26015
imp 23174 26016
= 25841 0
imp 26018 734
= 25841 51
imp 26020 23263
= 25841 742
imp 26022 744
= 747 25930
imp 26024 89
all 26025
imp 26026 89
imp 26027 753
s 561
s 26029
= 26030 6
= 25980 22879
imp 26032 89
all 26033
imp 26034 89
+ 22884 25978
= 0 26036
imp 26037 89
all 26038
imp 26039 89
imp 26040 89
imp 26035 26041
imp 26042 89
imp 26043 22968
imp 26044 89
imp 26045 89
imp 22877 26046
imp 26047 89
imp 26048 89
imp 22873 26049
imp 26050 89
imp 26051 89
all 26052
imp 26053 89
imp 26054 89
all 26055
imp 26056 89
imp 26057 89
all 26058
imp 26059 89
imp 756 26060
imp 26031 26061
all 26062
all 26063
imp 26064 89
imp 26028 26065
imp 26066 89
imp 26067 89
imp 26023 26068
imp 26069 89
imp 26070 89
imp 26021 26071
imp 26072 89
imp 26073 89
imp 26019 26074
imp 26075 89
= 2846 22797
imp 26077 89
all 26078
imp 26079 89
+ 22802 2844
= 512 26081
imp 26082 89
all 26083
imp 26084 89
imp 26085 89
imp 26080 26086
imp 26087 89
imp 26088 23220
imp 26089 89
imp 26090 89
imp 23307 26091
imp 26092 89
imp 26093 89
all 26094
imp 26095 89
imp 26096 89
all 26097
imp 26098 89
imp 26099 89
all 26100
imp 26101 89
imp 26102 89
all 26103
imp 26104 89
imp 26105 89
all 26106
imp 26107 89
imp 26108 89
all 26109
imp 26110 89
imp 26076 26111
imp 23262 26112
all 26113
imp 23005 23357
all 26115
all 26116
all 26117
all 26118
imp 23046 23289
imp 26120 89
imp 26121 89
imp 735 26122
imp 26123 89
imp 22787 23370
all 26125
all 26126
all 26127
all 26128
imp 26129 23322
imp 26130 89
imp 26131 89
all 26132
imp 26133 89
imp 26134 89
all 26135
imp 26136 89
imp 26137 89
all 26138
imp 26139 89
imp 26140 89
all 26141
imp 26142 89
imp 26143 89
all 26144
imp 26145 89
imp 26146 89
all 26147
imp 26148 89
imp 26124 26149
imp 26119 26150
all 26151
all 26152
imp 23410 23086
imp 26154 89
imp 26155 89
imp 735 26156
imp 26157 89
imp 23044 26158
imp 23032 26159
imp 23020 26160
imp 1204 26161
all 26162
all 26163
all 26164
all 26165
imp 23107 23571
imp 26166 26167
all 26168
all 26169
all 26170
imp 1825 23465
imp 26172 89
imp 26173 89
imp 735 26174
imp 26175 89
imp 23407 26176
imp 23032 26177
imp 23020 26178
imp 1204 26179
all 26180
all 26181
all 26182
all 26183
imp 23161 23533
imp 26185 89
imp 26186 89
imp 735 26187
imp 26188 89
imp 26189 23708
imp 26184 26190
all 26191
all 26192
all 26193
all 26194
imp 23123 23617
imp 26196 89
imp 26197 89
imp 735 26198
imp 26199 89
imp 1655 26200
imp 23032 26201
imp 23020 26202
imp 1204 26203
all 26204
all 26205
all 26206
all 26207
imp 23249 23670
imp 26209 89
imp 26210 89
imp 735 26211
imp 26212 89
imp 26213 23881
imp 26208 26214
all 26215
all 26216
all 26217
all 26218
all 26219
imp 2925 23776
imp 26221 89
imp 26222 89
imp 735 26223
imp 26224 89
imp 1655 26225
imp 23722 26226
imp 23020 26227
imp 1204 26228
all 26229
all 26230
all 26231
all 26232
imp 23349 23843
imp 26234 89
imp 26235 89
imp 735 26236
imp 26237 89
imp 26238 24014
imp 26233 26239
all 26240
all 26241
all 26242
all 26243
all 26244
all 26245
imp 2744 23926
imp 26247 89
imp 26248 89
imp 735 26249
imp 26250 89
imp 1655 26251
imp 1643 26252
imp 23020 26253
imp 1204 26254
all 26255
all 26256
all 26257
all 26258
imp 23410 23976
imp 26260 89
imp 26261 89
imp 735 26262
imp 26263 89
imp 26264 24183
imp 26259 26265
all 26266
all 26267
all 26268
all 26269
all 26270
all 26271
all 26272
imp 1809 24081
imp 26274 89
imp 26275 89
imp 735 26276
imp 26277 89
imp 1655 26278
imp 1643 26279
imp 24030 26280
imp 1204 26281
all 26282
all 26283
all 26284
all 26285
imp 1825 24145
imp 26287 89
imp 26288 89
imp 735 26289
imp 26290 89
imp 26291 2044
imp 26286 26292
all 26293
all 26294
all 26295
all 26296
all 26297
all 26298
all 26299
all 26300
imp 3339 1768
imp 26302 89
imp 26303 89
imp 735 26304
imp 26305 89
imp 1655 26306
imp 1643 26307
imp 1628 26308
imp 1204 26309
all 26310
all 26311
all 26312
all 26313
imp 5639 1944
imp 26315 89
imp 26316 89
imp 735 26317
imp 26318 89
imp 1609 26319
imp 1594 26320
imp 1579 26321
imp 1954 26322
all 26323
all 26324
all 26325
all 26326
imp 26327 2024
imp 26328 89
imp 26329 89
all 26330
imp 26331 89
imp 26332 89
all 26333
imp 26334 89
imp 26335 89
all 26336
imp 26337 89
imp 26338 89
all 26339
imp 26340 89
imp 26341 89
all 26342
imp 26343 89
imp 26344 89
all 26345
imp 26346 89
imp 23128 26347
imp 26314 26348
all 26349
all 26350
all 26351
all 26352
all 26353
all 26354
all 26355
all 26356
all 26357
spec 2056 5 3885
spec 26358 0 26359
spec 26301 0 26360
spec 26273 0 26361
spec 26246 0 26362
spec 26220 0 26363
spec 26195 0 26364
spec 26171 0 26365
spec 26153 10444 26366
spec 26114 0 26367
spec 26017 51 26368
mp 23115 26369 24247
= 0 10444
= 216 10446
imp 26372 89
all 26373
imp 26374 89
spec 19689 10444 19690
= 216 746
imp 26377 89
all 26378
imp 26379 89
imp 24288 229
imp 26380 26381
imp 108 229
imp 225 26383
all 26384
spec 125 51 3885
spec 26385 746 26386
spec 26382 10444 26387
= 2 742
imp 26389 89
all 26390
imp 26391 89
imp 97 220
spec 175 0 3885
spec 26393 742 26394
spec 97 742 3885
mp 26392 26395 26396
mp 26380 26388 26397
= 747 10444
spec 25835 1 3885
+ 746 5
= 26401 1
+ 51 10450
= 10446 1
+ 10450 51
+ 51 10457
+ 26406 51
= 26407 1
+ 51 10487
+ 51 10488
= 26410 216
refl 26409
law 26412
subst 26411 10487 10450 10502 26413
+ 26406 1
+ 51 10458
= 26415 26416
spec 10461 216 10462
spec 26417 51 26418
subst 26408 26409 26403 26414 26419
s 10450
= 1 26407
+ 10450 0
s 26423
+ 26406 0
s 26425
= 26426 193
add0 10450
law 26428
refl 26424
law 26430
subst 26427 26423 10450 26429 26431
addS 10450 0
law 26433
subst 26408 26424 26421 26432 26434
refl 26405
law 26436
subst 26422 26405 26421 26435 26437
subst 10448 10443 10450 10546 10550
subst 26404 26421 26405 26438 26439
subst 26404 26405 26403 26420 26440
subst 10447 10444 26403 26441 10550
+ 11888 5
= 26443 1
+ 10454 5
+ 51 26445
= 26446 216
refl 11902
law 26448
subst 26447 10455 10450 10464 26449
spec 11903 1 11904
subst 26444 11902 26403 26450 26451
= 26401 13
refl 747
law 26454
subst 26453 746 11888 11933 26455
subst 26402 11901 26403 26452 26456
subst 26402 26403 10444 26442 26457
mp 26399 26400 26458
intro 26459
mp 25837 26398 26460
mp 26375 26376 26461
subst 10447 10444 0 3885 10550
mp 26371 26462 26463
intro 26464
dne 26465
intro 26466
mp 25826 3885 26467
= 51 10444
= 2871 10446
imp 26470 89
all 26471
imp 26472 89
spec 24269 10444 24270
= 2871 746
imp 26475 89
all 26476
imp 26477 89
imp 24288 10276
imp 26478 26479
= 2871 17
imp 26481 89
all 26482
imp 26483 89
imp 108 10276
imp 26484 26485
all 26486
spec 125 742 3885
spec 26487 746 26488
spec 26480 10444 26489
= 2871 6
imp 26491 89
all 26492
imp 26493 89
imp 229 26494
spec 175 51 3885
spec 26495 742 26496
mp 24284 26497 24302
mp 26478 26490 26498
mp 25837 26499 26460
mp 26473 26474 26500
subst 10447 10444 51 3885 10550
mp 26469 26501 26502
intro 26503
dne 26504
intro 26505
intro 26506
mp 25830 3885 26507
= 742 10444
= 742 1
imp 26510 89
imp 24288 26511
spec 189 742 3885
spec 26512 10444 26513
mp 25837 26514 26460
subst 10447 10444 742 3885 10550
mp 26509 26515 26516
intro 26517
dne 26518
intro 26519
intro 26520
mp 25833 3885 26521
intro 10303
intro 26523
mp 25839 3885 26524
mp 25904 26525 24319
intro 26526
mp 25907 26522 26527
intro 26528
mp 25910 26508 26529
intro 26530
mp 25913 26468 26531
intro 26532
mp 25916 26370 26533
imp 3455 2887
imp 26535 89
imp 26536 89
imp 379 26537
imp 26538 89
imp 26539 89
imp 3075 26540
imp 26541 89
imp 26542 89
all 26543
imp 26544 89
imp 26545 89
all 26546
imp 26547 89
imp 26548 89
all 26549
imp 26550 89
imp 26551 89
all 26552
imp 26553 89
imp 26554 89
all 26555
imp 26556 89
imp 26557 89
all 26558
imp 26559 89
imp 26560 89
all 26561
imp 26562 89
imp 26563 89
all 26564
imp 26565 89
= 12009 2759
imp 26567 89
all 26568
imp 26569 89
+ 2764 11719
= 690 26571
imp 26572 89
all 26573
imp 26574 89
imp 26575 89
imp 26570 26576
imp 26577 89
imp 26578 2887
imp 26579 89
imp 26580 89
imp 379 26581
imp 26582 89
imp 26583 89
imp 3352 26584
imp 26585 89
imp 26586 89
all 26587
imp 26588 89
imp 26589 89
all 26590
imp 26591 89
imp 26592 89
all 26593
imp 26594 89
imp 26595 89
all 26596
imp 26597 89
imp 26598 89
all 26599
imp 26600 89
imp 26601 89
all 26602
imp 26603 89
imp 26604 89
all 26605
imp 26606 89
imp 26607 89
all 26608
imp 26609 89
= 12089 2759
imp 26611 89
all 26612
imp 26613 89
+ 2764 12034
= 690 26615
imp 26616 89
all 26617
imp 26618 89
imp 26619 89
imp 26614 26620
imp 26621 89
imp 26622 2887
imp 26623 89
imp 26624 89
imp 379 26625
imp 26626 89
imp 26627 89
imp 3140 26628
imp 26629 89
imp 26630 89
all 26631
imp 26632 89
imp 26633 89
all 26634
imp 26635 89
imp 26636 89
all 26637
imp 26638 89
imp 26639 89
all 26640
imp 26641 89
imp 26642 89
all 26643
imp 26644 89
imp 26645 89
all 26646
imp 26647 89
imp 26648 89
all 26649
imp 26650 89
imp 26651 89
all 26652
imp 26653 89
s 12113
+ 26655 1
= 26656 2759
imp 26657 89
all 26658
imp 26659 89
+ 2764 12113
= 690 26661
imp 26662 89
all 26663
imp 26664 89
imp 26665 89
imp 26660 26666
imp 26667 89
imp 26668 2887
imp 26669 89
imp 26670 89
imp 379 26671
imp 26672 89
imp 26673 89
imp 3981 26674
imp 26675 89
imp 26676 89
all 26677
imp 26678 89
imp 26679 89
all 26680
imp 26681 89
imp 26682 89
all 26683
imp 26684 89
imp 26685 89
all 26686
imp 26687 89
imp 26688 89
all 26689
imp 26690 89
imp 26691 89
all 26692
imp 26693 89
imp 26694 89
all 26695
imp 26696 89
imp 26697 89
all 26698
imp 26699 89
s 4158
s 26701
+ 26702 1
= 26703 2759
imp 26704 89
all 26705
imp 26706 89
+ 2764 26701
= 690 26708
imp 26709 89
all 26710
imp 26711 89
imp 26712 89
imp 26707 26713
imp 26714 89
imp 26715 2887
imp 26716 89
imp 26717 89
imp 379 26718
imp 26719 89
imp 26720 89
imp 4157 26721
imp 26722 89
imp 26723 89
all 26724
imp 26725 89
imp 26726 89
all 26727
imp 26728 89
imp 26729 89
all 26730
imp 26731 89
imp 26732 89
all 26733
imp 26734 89
imp 26735 89
all 26736
imp 26737 89
imp 26738 89
all 26739
imp 26740 89
imp 26741 89
all 26742
imp 26743 89
imp 26744 89
all 26745
imp 26746 89
= 11723 2759
imp 26748 89
all 26749
imp 26750 89
+ 2764 11721
= 690 26752
imp 26753 89
all 26754
imp 26755 89
imp 26756 89
imp 26751 26757
imp 26758 89
imp 26759 2887
imp 26760 89
imp 26761 89
imp 379 26762
imp 26763 89
imp 26764 89
imp 4331 26765
imp 26766 89
imp 26767 89
all 26768
imp 26769 89
imp 26770 89
all 26771
imp 26772 89
imp 26773 89
all 26774
imp 26775 89
imp 26776 89
all 26777
imp 26778 89
imp 26779 89
all 26780
imp 26781 89
imp 26782 89
all 26783
imp 26784 89
imp 26785 89
all 26786
imp 26787 89
imp 26788 89
all 26789
imp 26790 89
imp 741 21451
imp 26792 89
imp 26793 89
imp 735 26794
imp 26795 89
imp 2507 26796
imp 2495 26797
imp 21400 26798
imp 2121 26799
all 26800
all 26801
all 26802
all 26803
= 937 26708
imp 26805 89
all 26806
imp 26807 89
imp 26808 89
imp 26707 26809
imp 26810 89
imp 26811 2887
imp 26812 89
imp 26813 89
imp 379 26814
imp 26815 89
imp 26816 89
imp 26804 26817
imp 26818 89
imp 26819 89
all 26820
imp 26821 89
imp 26822 89
all 26823
imp 26824 89
imp 26825 89
all 26826
imp 26827 89
imp 26828 89
all 26829
imp 26830 89
imp 26831 89
all 26832
imp 26833 89
imp 26834 89
all 26835
imp 26836 89
imp 26837 89
all 26838
imp 26839 89
spec 26789 364 3885
imp 3968 21538
imp 26842 89
imp 26843 89
imp 735 26844
imp 26845 89
imp 2507 26846
imp 2495 26847
imp 8781 26848
imp 2121 26849
all 26850
all 26851
all 26852
all 26853
= 26656 7245
imp 26855 89
all 26856
imp 26857 89
+ 7250 12113
= 981 26859
imp 26860 89
all 26861
imp 26862 89
imp 26863 89
imp 26858 26864
imp 26865 89
imp 26866 2887
imp 26867 89
imp 26868 89
imp 379 26869
imp 26870 89
imp 26871 89
imp 26854 26872
imp 26873 89
imp 26874 89
all 26875
imp 26876 89
imp 26877 89
all 26878
imp 26879 89
imp 26880 89
all 26881
imp 26882 89
imp 26883 89
all 26884
imp 26885 89
imp 26886 89
all 26887
imp 26888 89
imp 26889 89
all 26890
imp 26891 89
spec 26838 127 3885
imp 1389 21651
imp 26894 89
imp 26895 89
imp 735 26896
imp 26897 89
imp 2507 26898
imp 21597 26899
imp 8886 26900
imp 2121 26901
all 26902
all 26903
all 26904
all 26905
= 12089 1890
imp 26907 89
all 26908
imp 26909 89
+ 1895 12034
= 974 26911
imp 26912 89
all 26913
imp 26914 89
imp 26915 89
imp 26910 26916
imp 26917 89
imp 24657 2884
imp 26919 89
imp 26920 89
imp 26918 26921
imp 26922 89
imp 26923 89
imp 379 26924
imp 26925 89
imp 26926 89
imp 26906 26927
imp 26928 89
imp 26929 89
all 26930
imp 26931 89
imp 26932 89
all 26933
imp 26934 89
imp 26935 89
all 26936
imp 26937 89
imp 26938 89
all 26939
imp 26940 89
imp 26941 89
all 26942
imp 26943 89
spec 26890 112 3885
imp 3339 21750
imp 26946 89
imp 26947 89
imp 735 26948
imp 26949 89
imp 2507 26950
imp 1643 26951
imp 1628 26952
imp 2121 26953
all 26954
all 26955
all 26956
all 26957
= 12009 7260
imp 26959 89
all 26960
imp 26961 89
+ 7265 11719
= 1018 26963
imp 26964 89
all 26965
imp 26966 89
imp 26967 89
imp 26962 26968
imp 26969 89
imp 2772 2884
imp 26971 89
imp 26972 89
imp 26970 26973
imp 26974 89
imp 26975 89
imp 379 26976
imp 26977 89
imp 26978 89
imp 26958 26979
imp 26980 89
imp 26981 89
all 26982
imp 26983 89
imp 26984 89
all 26985
imp 26986 89
imp 26987 89
all 26988
imp 26989 89
imp 26990 89
all 26991
imp 26992 89
spec 26942 17 3885
imp 1809 21861
imp 26995 89
imp 26996 89
imp 735 26997
imp 26998 89
imp 21806 26999
imp 14100 27000
imp 14088 27001
imp 2121 27002
all 27003
all 27004
all 27005
all 27006
= 3443 7032
imp 27008 89
all 27009
imp 27010 89
+ 7037 3441
= 757 27012
imp 27013 89
all 27014
imp 27015 89
imp 27016 89
imp 27011 27017
imp 27018 89
= 364 2876
imp 27020 89
all 27021
imp 27022 89
imp 27023 89
imp 2875 27024
imp 27025 89
imp 27026 89
imp 24770 27027
imp 27028 89
imp 27029 89
imp 27019 27030
imp 27031 89
imp 27032 89
imp 379 27033
imp 27034 89
imp 27035 89
imp 27007 27036
imp 27037 89
imp 27038 89
all 27039
imp 27040 89
imp 27041 89
all 27042
imp 27043 89
imp 27044 89
all 27045
imp 27046 89
spec 26991 5 3885
spec 27045 1 3885
imp 22787 11208
all 27050
all 27051
all 27052
all 27053
= 25980 7159
imp 27055 89
all 27056
imp 27057 89
+ 7164 25978
= 519 27059
imp 27060 89
all 27061
imp 27062 89
imp 27063 89
imp 27058 27064
imp 27065 89
= 2871 21971
imp 27067 89
all 27068
imp 27069 89
+ 21976 51
= 112 27071
imp 27072 89
all 27073
imp 27074 89
imp 27075 89
imp 27070 27076
imp 27077 89
imp 27078 89
imp 24841 27079
imp 27080 89
imp 27081 89
imp 27066 27082
imp 27083 89
imp 27084 89
imp 24817 27085
imp 27086 89
imp 27087 89
imp 27054 27088
imp 27089 89
imp 27090 89
all 27091
imp 27092 89
spec 2899 51 3885
imp 24252 25805
imp 27095 89
imp 27096 89
imp 23136 27097
imp 27098 89
spec 27091 0 3885
mp 23136 3885 3885
mp 25786 3885 3885
mp 25798 24879 3885
intro 27103
mp 25801 27102 27104
intro 27105
mp 25804 24877 27106
intro 27107
mp 27096 27101 27108
intro 27109
mp 27099 27100 27110
intro 27111
mp 27093 27094 27112
intro 27113
mp 2901 27049 27114
intro 27115
mp 27047 27048 27116
intro 27117
mp 26993 26994 27118
intro 27119
mp 26944 26945 27120
intro 27121
mp 26892 26893 27122
intro 27123
mp 26840 26841 27124
intro 27125
intro 27126
mp 25798 3885 3885
intro 27128
intro 27129
mp 25800 3885 27130
intro 27131
dne 27132
mp 25798 27127 27133
intro 27134
mp 25800 3885 24914
intro 27136
dne 27137
mp 22825 27135 27138
intro 27139
mp 25801 3885 3885
intro 27141
intro 27142
mp 25803 3885 27143
intro 27144
dne 27145
mp 25801 27140 27146
intro 27147
intro 27102
intro 27149
mp 25803 3885 27150
intro 27151
dne 27152
mp 25786 27148 27153
intro 27154
mp 25804 3885 3885
intro 27156
intro 27157
mp 25806 3885 27158
intro 27159
dne 27160
mp 25804 27155 27161
intro 27162
intro 27101
intro 27164
mp 25806 3885 27165
intro 27166
dne 27167
mp 23136 27163 27168
intro 27169
mp 25807 27170 3885
mp 26791 3885 27171
intro 27172
gen 27173
mp 25809 3885 27174
intro 27175
dne 27176
mp 26747 3885 27177
intro 27178
gen 27179
mp 25812 3885 27180
intro 27181
dne 27182
mp 26700 3885 27183
intro 27184
gen 27185
mp 25815 3885 27186
intro 27187
dne 27188
mp 26654 3885 27189
intro 27190
gen 27191
mp 25818 3885 27192
intro 27193
dne 27194
mp 26610 3885 27195
intro 27196
gen 27197
mp 25821 3885 27198
intro 27199
dne 27200
mp 26566 3885 27201
intro 27202
gen 27203
mp 25824 26534 27204
intro 27205
dne 27206
intro 27207
gen 27208
gen 27209
mp 2922 25770 27210
intro 27211
= 216 22797
imp 27213 89
all 27214
imp 27215 89
+ 22802 0
= 512 27217
imp 27218 89
all 27219
imp 27220 89
imp 27221 89
imp 27216 27222
imp 27223 89
= 2002 22812
imp 27225 89
all 27226
imp 27227 89
+ 22817 519
= 127 27229
imp 27230 89
all 27231
imp 27232 89
imp 27233 89
imp 27228 27234
imp 27235 89
+ 25771 1
= 27237 22827
imp 27238 89
all 27239
imp 27240 89
+ 22832 2001
= 17 27242
imp 27243 89
all 27244
imp 27245 89
imp 27246 89
imp 27241 27247
imp 27248 89
imp 27249 89
imp 27236 27250
imp 27251 89
imp 27252 89
imp 27224 27253
imp 27254 89
imp 27255 89
imp 23136 27256
imp 27257 89
imp 27258 89
all 27259
imp 27260 89
imp 27261 89
all 27262
imp 27263 89
imp 27264 89
all 27265
imp 27266 89
imp 27267 89
all 27268
imp 27269 89
imp 27270 89
all 27271
imp 27272 89
imp 27273 89
all 27274
= 193 193
imp 10927 27276
= 193 5
imp 191 27278
imp 12299 27279
= 193 0
imp 191 27281
imp 12303 27282
= 193 51
imp 191 27284
imp 12309 27285
= 17 193
= 216 22879
imp 27288 89
all 27289
imp 27290 89
+ 22884 0
= 0 27292
imp 27293 89
all 27294
imp 27295 89
imp 27296 89
imp 27291 27297
imp 27298 89
+ 25843 1
= 27300 22918
imp 27301 89
all 27302
imp 27303 89
+ 22923 849
= 0 27305
imp 27306 89
all 27307
imp 27308 89
imp 27309 89
imp 27304 27310
imp 27311 89
imp 27312 89
imp 22943 27313
imp 27314 89
imp 27315 89
imp 22931 27316
imp 27317 89
imp 27318 89
imp 22916 27319
imp 27320 89
imp 27321 89
imp 22904 27322
imp 27323 89
imp 27324 89
imp 27299 27325
imp 27326 89
imp 27327 89
imp 22877 27328
imp 27329 89
imp 27330 89
imp 22873 27331
imp 27332 89
imp 27333 89
all 27334
imp 27335 89
imp 27336 89
all 27337
imp 27338 89
imp 27339 89
all 27340
imp 27341 89
imp 27287 27342
imp 12312 27343
all 27344
all 27345
imp 27346 89
imp 27286 27347
imp 27348 89
imp 27349 89
imp 27283 27350
imp 27351 89
imp 27352 89
imp 27280 27353
imp 27354 89
imp 27355 89
imp 27277 27356
imp 27357 89
imp 12299 23175
imp 27299 22968
imp 27360 89
imp 27361 89
imp 22877 27362
imp 27363 89
imp 27364 89
imp 22873 27365
imp 27366 89
imp 27367 89
all 27368
imp 27369 89
imp 27370 89
all 27371
imp 27372 89
imp 27373 89
all 27374
imp 27375 89
imp 756 27376
imp 12312 27377
all 27378
all 27379
imp 27380 89
imp 12523 27381
imp 27382 89
imp 27383 89
imp 12522 27384
imp 27385 89
imp 27386 89
imp 27359 27387
imp 27388 89
imp 27389 89
imp 12520 27390
imp 27391 89
imp 27224 23220
imp 27393 89
imp 27394 89
imp 23205 27395
imp 27396 89
imp 27397 89
all 27398
imp 27399 89
imp 27400 89
all 27401
imp 27402 89
imp 27403 89
all 27404
imp 27405 89
imp 27406 89
all 27407
imp 27408 89
imp 27409 89
all 27410
imp 27411 89
imp 27412 89
all 27413
imp 27414 89
imp 27392 27415
imp 23174 27416
imp 12299 23263
imp 27418 27387
imp 27419 89
imp 27420 89
imp 12520 27421
imp 27422 89
imp 23307 27395
imp 27424 89
imp 27425 89
all 27426
imp 27427 89
imp 27428 89
all 27429
imp 27430 89
imp 27431 89
all 27432
imp 27433 89
imp 27434 89
all 27435
imp 27436 89
imp 27437 89
all 27438
imp 27439 89
imp 27440 89
all 27441
imp 27442 89
imp 27423 27443
imp 23262 27444
all 27445
spec 26153 0 26366
spec 27446 1 27447
spec 27417 193 27448
mp 23115 27449 24247
refl 193
law 27451
intro 27452
mp 27277 3885 27453
mp 12299 24255 3885
intro 27455
dne 27456
intro 27457
intro 27458
mp 27280 3885 27459
mp 12303 25230 3885
intro 27461
dne 27462
intro 27463
intro 27464
mp 27283 3885 27465
imp 97 24288
imp 12309 27467
spec 24297 0 24298
spec 27468 742 27469
mp 12309 27470 3885
mp 26392 27471 26396
mp 11348 24280 27472
intro 27473
dne 27474
intro 27475
intro 27476
mp 27286 3885 27477
= 216 168
imp 27479 89
all 27480
imp 27481 89
spec 19689 6 19690
spec 220 5 3885
mp 27482 27483 27484
mp 12312 27485 3885
intro 27486
dne 27487
intro 27488
intro 27489
gen 27490
gen 27491
mp 27346 27478 27492
intro 27493
mp 27349 27466 27494
intro 27495
mp 27352 27460 27496
intro 27497
mp 27355 27454 27498
intro 27499
mp 27358 27450 27500
= 3077 2791
imp 27502 89
all 27503
imp 27504 89
+ 2796 1970
= 127 27506
imp 27507 89
all 27508
imp 27509 89
imp 27510 89
imp 27505 27511
imp 27512 89
imp 27513 89
imp 3243 27514
imp 27515 89
imp 27516 89
imp 2772 27517
imp 27518 89
imp 27519 89
imp 379 27520
imp 27521 89
imp 27522 89
imp 3075 27523
imp 27524 89
imp 27525 89
all 27526
imp 27527 89
imp 27528 89
all 27529
imp 27530 89
imp 27531 89
all 27532
imp 27533 89
imp 27534 89
all 27535
imp 27536 89
imp 27537 89
all 27538
imp 27539 89
imp 27540 89
all 27541
imp 27542 89
imp 27543 89
all 27544
imp 27545 89
imp 27546 89
all 27547
imp 27548 89
= 3280 2791
imp 27550 89
all 27551
imp 27552 89
+ 2796 3156
= 127 27554
imp 27555 89
all 27556
imp 27557 89
imp 27558 89
imp 27553 27559
imp 27560 89
imp 27561 89
imp 3169 27562
imp 27563 89
imp 27564 89
imp 2772 27565
imp 27566 89
imp 27567 89
imp 379 27568
imp 27569 89
imp 27570 89
imp 3352 27571
imp 27572 89
imp 27573 89
all 27574
imp 27575 89
imp 27576 89
all 27577
imp 27578 89
imp 27579 89
all 27580
imp 27581 89
imp 27582 89
all 27583
imp 27584 89
imp 27585 89
all 27586
imp 27587 89
imp 27588 89
all 27589
imp 27590 89
imp 27591 89
all 27592
imp 27593 89
imp 27594 89
all 27595
imp 27596 89
= 3143 2791
imp 27598 89
all 27599
imp 27600 89
+ 2796 3141
= 127 27602
imp 27603 89
all 27604
imp 27605 89
imp 27606 89
imp 27601 27607
imp 27608 89
imp 27609 89
imp 4008 27610
imp 27611 89
imp 27612 89
imp 2772 27613
imp 27614 89
imp 27615 89
imp 379 27616
imp 27617 89
imp 27618 89
imp 3140 27619
imp 27620 89
imp 27621 89
all 27622
imp 27623 89
imp 27624 89
all 27625
imp 27626 89
imp 27627 89
all 27628
imp 27629 89
imp 27630 89
all 27631
imp 27632 89
imp 27633 89
all 27634
imp 27635 89
imp 27636 89
all 27637
imp 27638 89
imp 27639 89
all 27640
imp 27641 89
imp 27642 89
all 27643
imp 27644 89
= 3984 2791
imp 27646 89
all 27647
imp 27648 89
+ 2796 3982
= 127 27650
imp 27651 89
all 27652
imp 27653 89
imp 27654 89
imp 27649 27655
imp 27656 89
imp 27657 89
imp 4183 27658
imp 27659 89
imp 27660 89
imp 2772 27661
imp 27662 89
imp 27663 89
imp 379 27664
imp 27665 89
imp 27666 89
imp 3981 27667
imp 27668 89
imp 27669 89
all 27670
imp 27671 89
imp 27672 89
all 27673
imp 27674 89
imp 27675 89
all 27676
imp 27677 89
imp 27678 89
all 27679
imp 27680 89
imp 27681 89
all 27682
imp 27683 89
imp 27684 89
all 27685
imp 27686 89
imp 27687 89
all 27688
imp 27689 89
imp 27690 89
all 27691
imp 27692 89
= 4159 2791
imp 27694 89
all 27695
imp 27696 89
+ 2796 1950
= 127 27698
imp 27699 89
all 27700
imp 27701 89
imp 27702 89
imp 27697 27703
imp 27704 89
imp 27705 89
imp 5437 27706
imp 27707 89
imp 27708 89
imp 2772 27709
imp 27710 89
imp 27711 89
imp 379 27712
imp 27713 89
imp 27714 89
imp 4157 27715
imp 27716 89
imp 27717 89
all 27718
imp 27719 89
imp 27720 89
all 27721
imp 27722 89
imp 27723 89
all 27724
imp 27725 89
imp 27726 89
all 27727
imp 27728 89
imp 27729 89
all 27730
imp 27731 89
imp 27732 89
all 27733
imp 27734 89
imp 27735 89
all 27736
imp 27737 89
imp 27738 89
all 27739
imp 27740 89
= 4334 2791
imp 27742 89
all 27743
imp 27744 89
+ 2796 4332
= 127 27746
imp 27747 89
all 27748
imp 27749 89
imp 27750 89
imp 27745 27751
imp 27752 89
imp 27753 89
imp 6126 27754
imp 27755 89
imp 27756 89
imp 2772 27757
imp 27758 89
imp 27759 89
imp 379 27760
imp 27761 89
imp 27762 89
imp 4331 27763
imp 27764 89
imp 27765 89
all 27766
imp 27767 89
imp 27768 89
all 27769
imp 27770 89
imp 27771 89
all 27772
imp 27773 89
imp 27774 89
all 27775
imp 27776 89
imp 27777 89
all 27778
imp 27779 89
imp 27780 89
all 27781
imp 27782 89
imp 27783 89
all 27784
imp 27785 89
imp 27786 89
all 27787
imp 27788 89
= 937 2765
imp 27790 89
all 27791
imp 27792 89
imp 27793 89
imp 2763 27794
imp 27795 89
imp 27796 27709
imp 27797 89
imp 27798 89
imp 379 27799
imp 27800 89
imp 27801 89
imp 26804 27802
imp 27803 89
imp 27804 89
all 27805
imp 27806 89
imp 27807 89
all 27808
imp 27809 89
imp 27810 89
all 27811
imp 27812 89
imp 27813 89
all 27814
imp 27815 89
imp 27816 89
all 27817
imp 27818 89
imp 27819 89
all 27820
imp 27821 89
imp 27822 89
all 27823
imp 27824 89
spec 27787 364 3885
= 216 7245
imp 27827 89
all 27828
imp 27829 89
+ 7250 0
= 981 27831
imp 27832 89
all 27833
imp 27834 89
imp 27835 89
imp 27830 27836
imp 27837 89
imp 27838 27661
imp 27839 89
imp 27840 89
imp 379 27841
imp 27842 89
imp 27843 89
imp 26854 27844
imp 27845 89
imp 27846 89
all 27847
imp 27848 89
imp 27849 89
all 27850
imp 27851 89
imp 27852 89
all 27853
imp 27854 89
imp 27855 89
all 27856
imp 27857 89
imp 27858 89
all 27859
imp 27860 89
imp 27861 89
all 27862
imp 27863 89
spec 27823 127 3885
= 216 1890
imp 27866 89
all 27867
imp 27868 89
+ 1895 0
= 974 27870
imp 27871 89
all 27872
imp 27873 89
imp 27874 89
imp 27869 27875
imp 27876 89
= 757 4001
imp 27878 89
all 27879
imp 27880 89
imp 27881 89
imp 4000 27882
imp 27883 89
imp 27884 27610
imp 27885 89
imp 27886 89
imp 27877 27887
imp 27888 89
imp 27889 89
imp 379 27890
imp 27891 89
imp 27892 89
imp 26906 27893
imp 27894 89
imp 27895 89
all 27896
imp 27897 89
imp 27898 89
all 27899
imp 27900 89
imp 27901 89
all 27902
imp 27903 89
imp 27904 89
all 27905
imp 27906 89
imp 27907 89
all 27908
imp 27909 89
spec 27862 112 3885
= 216 7260
imp 27912 89
all 27913
imp 27914 89
+ 7265 0
= 1018 27916
imp 27917 89
all 27918
imp 27919 89
imp 27920 89
imp 27915 27921
imp 27922 89
imp 3364 27562
imp 27924 89
imp 27925 89
imp 27923 27926
imp 27927 89
imp 27928 89
imp 379 27929
imp 27930 89
imp 27931 89
imp 26958 27932
imp 27933 89
imp 27934 89
all 27935
imp 27936 89
imp 27937 89
all 27938
imp 27939 89
imp 27940 89
all 27941
imp 27942 89
imp 27943 89
all 27944
imp 27945 89
spec 27908 17 3885
= 216 7032
imp 27948 89
all 27949
imp 27950 89
+ 7037 0
= 757 27952
imp 27953 89
all 27954
imp 27955 89
imp 27956 89
imp 27951 27957
imp 27958 89
= 3170 7159
imp 27960 89
all 27961
imp 27962 89
+ 7164 1018
= 519 27964
imp 27965 89
all 27966
imp 27967 89
imp 27968 89
imp 27963 27969
imp 27970 89
= 364 27506
imp 27972 89
all 27973
imp 27974 89
imp 27975 89
imp 27505 27976
imp 27977 89
imp 27978 89
imp 27971 27979
imp 27980 89
imp 27981 89
imp 27959 27982
imp 27983 89
imp 27984 89
imp 379 27985
imp 27986 89
imp 27987 89
imp 27007 27988
imp 27989 89
imp 27990 89
all 27991
imp 27992 89
imp 27993 89
all 27994
imp 27995 89
imp 27996 89
all 27997
imp 27998 89
spec 27944 5 3885
spec 27997 1 3885
= 767 425
imp 28002 89
all 28003
imp 28004 89
+ 19877 690
= 364 28006
imp 28007 89
all 28008
imp 28009 89
imp 28010 89
imp 28005 28011
imp 28012 89
+ 25977 1
= 28014 21971
imp 28015 89
all 28016
imp 28017 89
+ 21976 766
= 112 28019
imp 28020 89
all 28021
imp 28022 89
imp 28023 89
imp 28018 28024
imp 28025 89
imp 28026 89
imp 28013 28027
imp 28028 89
imp 28029 89
imp 24770 28030
imp 28031 89
imp 28032 89
imp 24817 28033
imp 28034 89
imp 28035 89
imp 27054 28036
imp 28037 89
imp 28038 89
all 28039
imp 28040 89
spec 2820 51 3885
imp 24252 27256
imp 28043 89
imp 28044 89
imp 23136 28045
imp 28046 89
spec 28039 0 3885
mp 27224 3885 3885
mp 27236 3885 3885
mp 27249 28050 3885
intro 28051
mp 27252 28049 28052
intro 28053
mp 27255 24877 28054
intro 28055
mp 28044 27101 28056
intro 28057
mp 28047 28048 28058
intro 28059
mp 28041 28042 28060
intro 28061
mp 2822 28001 28062
intro 28063
mp 27999 28000 28064
intro 28065
mp 27946 27947 28066
intro 28067
mp 27910 27911 28068
intro 28069
mp 27864 27865 28070
intro 28071
mp 27825 27826 28072
intro 28073
intro 28074
mp 27249 3885 3885
intro 28076
intro 28077
mp 27251 3885 28078
intro 28079
dne 28080
mp 27249 28075 28081
intro 28082
intro 28050
intro 28084
mp 27251 3885 28085
intro 28086
dne 28087
mp 27236 28083 28088
intro 28089
mp 27252 3885 3885
intro 28091
intro 28092
mp 27254 3885 28093
intro 28094
dne 28095
mp 27252 28090 28096
intro 28097
intro 28049
intro 28099
mp 27254 3885 28100
intro 28101
dne 28102
mp 27224 28098 28103
intro 28104
mp 27255 3885 3885
intro 28106
intro 28107
mp 27257 3885 28108
intro 28109
dne 28110
mp 27255 28105 28111
intro 28112
mp 27257 3885 27165
intro 28114
dne 28115
mp 23136 28113 28116
intro 28117
mp 27258 28118 3885
mp 27789 3885 28119
intro 28120
gen 28121
mp 27260 3885 28122
intro 28123
dne 28124
mp 27741 3885 28125
intro 28126
gen 28127
mp 27263 3885 28128
intro 28129
dne 28130
mp 27693 3885 28131
intro 28132
gen 28133
mp 27266 3885 28134
intro 28135
dne 28136
mp 27645 3885 28137
intro 28138
gen 28139
mp 27269 3885 28140
intro 28141
dne 28142
mp 27597 3885 28143
intro 28144
gen 28145
mp 27272 3885 28146
intro 28147
dne 28148
mp 27549 3885 28149
intro 28150
gen 28151
mp 27275 27501 28152
intro 28153
dne 28154
intro 28155
gen 28156
gen 28157
mp 2843 27212 28158
intro 28159
imp 683 2626
all 28161
all 28162
+ 512 17
s 28164
* 28165 112
s 28166
= 7 28167
imp 28168 89
all 28169
imp 28170 89
* 1 28167
+ 28172 5
= 127 28173
imp 28174 89
all 28175
imp 28176 89
imp 28177 89
imp 28171 28178
imp 28179 89
imp 1522 28180
imp 511 28181
all 28182
all 28183
imp 28184 89
imp 28163 28185
imp 28186 89
imp 28187 89
all 28188
imp 28189 89
imp 28190 89
all 28191
imp 15003 325
imp 919 28193
all 28194
all 28195
+ 519 17
s 28197
* 28198 112
s 28199
= 7 28200
imp 28201 89
all 28202
imp 28203 89
* 1 28200
+ 28205 5
= 127 28206
imp 28207 89
all 28208
imp 28209 89
imp 28210 89
imp 28204 28211
imp 28212 89
imp 14384 28213
imp 511 28214
all 28215
all 28216
imp 28217 89
imp 28196 28218
imp 28219 89
imp 28220 89
all 28221
imp 28222 89
imp 28223 89
all 28224
imp 28225 89
imp 2061 13832
all 28227
all 28228
= 944 521
imp 28230 89
all 28231
imp 28232 89
imp 28233 89
imp 518 28234
imp 28235 89
imp 28236 2080
imp 511 28237
all 28238
all 28239
imp 28240 89
imp 28229 28241
imp 28242 89
imp 28243 89
all 28244
imp 28245 89
imp 28246 89
all 28247
imp 28248 89
all 28249
imp 761 14305
all 28251
all 28252
+ 757 17
s 28254
* 28255 112
s 28256
= 7 28257
imp 28258 89
all 28259
imp 28260 89
* 1 28257
+ 28262 5
= 127 28263
imp 28264 89
all 28265
imp 28266 89
imp 28267 89
imp 28261 28268
imp 28269 89
imp 528 28270
imp 511 28271
all 28272
all 28273
imp 28274 89
imp 28253 28275
imp 28276 89
imp 28277 89
all 28278
imp 28279 89
imp 28280 89
all 28281
imp 28282 89
all 28283
all 28284
imp 2061 14650
all 28286
all 28287
imp 28288 2085
imp 28289 89
imp 28290 89
all 28291
imp 28292 89
imp 28293 89
all 28294
imp 28295 89
all 28296
all 28297
all 28298
= 775 1534
imp 28300 89
all 28301
imp 28302 89
imp 28303 89
imp 1532 28304
imp 28305 89
imp 28306 325
imp 2061 28307
all 28308
all 28309
imp 28310 2085
imp 28311 89
imp 28312 89
all 28313
imp 28314 89
imp 28315 89
all 28316
imp 28317 89
all 28318
all 28319
all 28320
all 28321
spec 2098 937 3885
spec 28322 981 28323
spec 28299 5 28324
spec 28285 519 28325
spec 28250 512 28326
spec 28226 1 28327
+ 937 981
= 562 28329
imp 28330 89
all 28331
imp 28332 89
imp 7312 1944
imp 28334 89
imp 28335 89
imp 735 28336
imp 28337 89
imp 1609 28338
imp 1594 28339
imp 1579 28340
imp 28333 28341
all 28342
all 28343
all 28344
all 28345
= 169 974
imp 28347 89
all 28348
imp 28349 89
imp 14288 699
imp 28350 28351
all 28352
all 28353
imp 14304 2401
imp 28350 28355
all 28356
all 28357
imp 28350 28193
all 28359
all 28360
* 20278 519
s 28362
= 7 28363
imp 28364 89
all 28365
imp 28366 89
* 1 28363
+ 28368 5
= 690 28369
imp 28370 89
all 28371
imp 28372 89
imp 28373 89
imp 28367 28374
imp 28375 89
imp 14320 28376
imp 2617 28377
all 28378
all 28379
* 20278 364
s 28381
= 7 28382
imp 28383 89
all 28384
imp 28385 89
* 1 28382
+ 28387 5
= 512 28388
imp 28389 89
all 28390
imp 28391 89
imp 28392 89
imp 28386 28393
imp 28394 89
imp 14353 28395
imp 2617 28396
all 28397
all 28398
* 20278 112
s 28400
= 7 28401
imp 28402 89
all 28403
imp 28404 89
* 1 28401
+ 28406 5
= 127 28407
imp 28408 89
all 28409
imp 28410 89
imp 28411 89
imp 28405 28412
imp 28413 89
imp 14384 28414
imp 2617 28415
all 28416
all 28417
imp 28418 89
imp 28399 28419
imp 28420 89
imp 28421 89
imp 28380 28422
imp 28423 89
imp 28424 89
imp 28361 28425
imp 28426 89
imp 28427 89
imp 28358 28428
imp 28429 89
imp 28430 89
imp 28354 28431
imp 28432 89
imp 28433 89
imp 28346 28434
imp 28435 89
imp 28436 89
all 28437
imp 28438 89
imp 28439 89
all 28440
imp 28441 89
imp 28442 89
all 28443
imp 28444 89
imp 28445 89
all 28446
imp 28447 89
imp 28448 89
all 28449
imp 28450 89
imp 28451 89
all 28452
imp 28453 89
+ 944 937
= 562 28455
imp 28456 89
all 28457
imp 28458 89
imp 7457 1944
imp 28460 89
imp 28461 89
imp 735 28462
imp 28463 89
imp 1609 28464
imp 1594 28465
imp 1579 28466
imp 28459 28467
all 28468
all 28469
all 28470
all 28471
imp 20661 13824
all 28473
all 28474
imp 20661 13828
all 28476
all 28477
imp 20661 13832
all 28479
all 28480
* 20293 519
s 28482
= 7 28483
imp 28484 89
all 28485
imp 28486 89
* 1 28483
+ 28488 5
= 690 28489
imp 28490 89
all 28491
imp 28492 89
imp 28493 89
imp 28487 28494
imp 28495 89
imp 973 28496
imp 28350 28497
all 28498
all 28499
* 20293 364
s 28501
= 7 28502
imp 28503 89
all 28504
imp 28505 89
* 1 28502
+ 28507 5
= 512 28508
imp 28509 89
all 28510
imp 28511 89
imp 28512 89
imp 28506 28513
imp 28514 89
imp 1011 28515
imp 28350 28516
all 28517
all 28518
* 20293 112
s 28520
= 7 28521
imp 28522 89
all 28523
imp 28524 89
* 1 28521
+ 28526 5
= 127 28527
imp 28528 89
all 28529
imp 28530 89
imp 28531 89
imp 28525 28532
imp 28533 89
imp 1560 28534
imp 28350 28535
all 28536
all 28537
imp 28538 89
imp 28519 28539
imp 28540 89
imp 28541 89
imp 28500 28542
imp 28543 89
imp 28544 89
imp 28481 28545
imp 28546 89
imp 28547 89
imp 28478 28548
imp 28549 89
imp 28550 89
imp 28475 28551
imp 28552 89
imp 28553 89
imp 28472 28554
imp 28555 89
imp 28556 89
all 28557
imp 28558 89
imp 28559 89
all 28560
imp 28561 89
imp 28562 89
all 28563
imp 28564 89
imp 28565 89
all 28566
imp 28567 89
imp 28568 89
all 28569
imp 28570 89
imp 28571 89
all 28572
imp 28573 89
imp 2061 2626
all 28575
all 28576
imp 1522 2080
imp 919 28578
all 28579
all 28580
imp 28581 89
imp 28577 28582
imp 28583 89
imp 28584 89
all 28585
imp 28586 89
imp 28587 89
all 28588
imp 761 28193
all 28590
all 28591
imp 14384 28270
imp 511 28593
all 28594
all 28595
imp 28596 89
imp 28592 28597
imp 28598 89
imp 28599 89
all 28600
imp 28601 89
imp 28602 89
all 28603
imp 28604 89
imp 2617 13832
all 28606
all 28607
imp 28236 2684
imp 511 28609
all 28610
all 28611
imp 28612 89
imp 28608 28613
imp 28614 89
imp 28615 89
all 28616
imp 28617 89
imp 28618 89
all 28619
imp 28620 89
all 28621
imp 28350 14305
all 28623
all 28624
imp 528 28414
imp 511 28626
all 28627
all 28628
imp 28629 89
imp 28625 28630
imp 28631 89
imp 28632 89
all 28633
imp 28634 89
imp 28635 89
all 28636
imp 28637 89
all 28638
all 28639
spec 28299 112 28324
spec 28640 519 28641
spec 28622 512 28642
spec 28605 17 28643
+ 995 944
= 562 28645
imp 28646 89
all 28647
imp 28648 89
imp 7602 1944
imp 28650 89
imp 28651 89
imp 735 28652
imp 28653 89
imp 1609 28654
imp 1594 28655
imp 1579 28656
imp 28649 28657
all 28658
all 28659
all 28660
all 28661
= 169 937
imp 28663 89
all 28664
imp 28665 89
imp 28666 14273
all 28667
all 28668
imp 28666 14289
all 28670
all 28671
imp 28666 14305
all 28673
all 28674
+ 937 17
s 28676
* 28677 519
s 28678
= 7 28679
imp 28680 89
all 28681
imp 28682 89
* 1 28679
+ 28684 5
= 690 28685
imp 28686 89
all 28687
imp 28688 89
imp 28689 89
imp 28683 28690
imp 28691 89
imp 15003 28692
imp 20661 28693
all 28694
all 28695
* 28677 364
s 28697
= 7 28698
imp 28699 89
all 28700
imp 28701 89
* 1 28698
+ 28703 5
= 512 28704
imp 28705 89
all 28706
imp 28707 89
imp 28708 89
imp 28702 28709
imp 28710 89
imp 14320 28711
imp 20661 28712
all 28713
all 28714
* 28677 112
s 28716
= 7 28717
imp 28718 89
all 28719
imp 28720 89
* 1 28717
+ 28722 5
= 127 28723
imp 28724 89
all 28725
imp 28726 89
imp 28727 89
imp 28721 28728
imp 28729 89
imp 14353 28730
imp 20661 28731
all 28732
all 28733
imp 28734 89
imp 28715 28735
imp 28736 89
imp 28737 89
imp 28696 28738
imp 28739 89
imp 28740 89
imp 28675 28741
imp 28742 89
imp 28743 89
imp 28672 28744
imp 28745 89
imp 28746 89
imp 28669 28747
imp 28748 89
imp 28749 89
imp 28662 28750
imp 28751 89
imp 28752 89
all 28753
imp 28754 89
imp 28755 89
all 28756
imp 28757 89
imp 28758 89
all 28759
imp 28760 89
imp 28761 89
all 28762
imp 28763 89
imp 28764 89
all 28765
imp 28766 89
imp 28767 89
all 28768
imp 28769 89
+ 1002 995
= 562 28771
imp 28772 89
all 28773
imp 28774 89
imp 13345 1944
imp 28776 89
imp 28777 89
imp 735 28778
imp 28779 89
imp 1609 28780
imp 1594 28781
imp 1579 28782
imp 28775 28783
all 28784
all 28785
all 28786
all 28787
= 169 944
imp 28789 89
all 28790
imp 28791 89
imp 28792 14642
all 28793
all 28794
imp 28792 14646
all 28796
all 28797
imp 28792 14650
all 28799
all 28800
+ 944 17
s 28802
* 28803 519
s 28804
= 7 28805
imp 28806 89
all 28807
imp 28808 89
* 1 28805
+ 28810 5
= 690 28811
imp 28812 89
all 28813
imp 28814 89
imp 28815 89
imp 28809 28816
imp 28817 89
imp 934 28818
imp 28666 28819
all 28820
all 28821
* 28803 364
s 28823
= 7 28824
imp 28825 89
all 28826
imp 28827 89
* 1 28824
+ 28829 5
= 512 28830
imp 28831 89
all 28832
imp 28833 89
imp 28834 89
imp 28828 28835
imp 28836 89
imp 973 28837
imp 28666 28838
all 28839
all 28840
* 28803 112
s 28842
= 7 28843
imp 28844 89
all 28845
imp 28846 89
* 1 28843
+ 28848 5
= 127 28849
imp 28850 89
all 28851
imp 28852 89
imp 28853 89
imp 28847 28854
imp 28855 89
imp 1011 28856
imp 28666 28857
all 28858
all 28859
imp 28860 89
imp 28841 28861
imp 28862 89
imp 28863 89
imp 28822 28864
imp 28865 89
imp 28866 89
imp 28801 28867
imp 28868 89
imp 28869 89
imp 28798 28870
imp 28871 89
imp 28872 89
imp 28795 28873
imp 28874 89
imp 28875 89
imp 28788 28876
imp 28877 89
imp 28878 89
all 28879
imp 28880 89
imp 28881 89
all 28882
imp 28883 89
imp 28884 89
all 28885
imp 28886 89
imp 28887 89
all 28888
imp 28889 89
imp 28890 89
all 28891
imp 28892 89
imp 28893 89
all 28894
imp 28895 89
imp 2629 2689
imp 28897 89
imp 28898 89
all 28899
imp 28900 89
imp 28901 89
all 28902
imp 511 28415
all 28904
all 28905
imp 28906 89
imp 28361 28907
imp 28908 89
imp 28909 89
all 28910
imp 28911 89
imp 28912 89
all 28913
imp 28914 89
imp 28236 28534
imp 511 28916
all 28917
all 28918
imp 28919 89
imp 28481 28920
imp 28921 89
imp 28922 89
all 28923
imp 28924 89
imp 28925 89
all 28926
imp 28927 89
all 28928
imp 528 28730
imp 511 28930
all 28931
all 28932
imp 28933 89
imp 28675 28934
imp 28935 89
imp 28936 89
all 28937
imp 28938 89
imp 28939 89
all 28940
imp 28941 89
all 28942
all 28943
spec 28299 364 28324
spec 28944 519 28945
spec 28929 512 28946
spec 28915 127 28947
+ 958 1002
= 562 28949
imp 28950 89
all 28951
imp 28952 89
imp 13423 1944
imp 28954 89
imp 28955 89
imp 735 28956
imp 28957 89
imp 1609 28958
imp 1594 28959
imp 1579 28960
imp 28953 28961
all 28962
all 28963
all 28964
all 28965
= 169 995
imp 28967 89
all 28968
imp 28969 89
imp 28970 14980
all 28971
all 28972
imp 28970 14984
all 28974
all 28975
imp 28970 14988
all 28977
all 28978
+ 995 17
s 28980
* 28981 519
s 28982
= 7 28983
imp 28984 89
all 28985
imp 28986 89
* 1 28983
+ 28988 5
= 690 28989
imp 28990 89
all 28991
imp 28992 89
imp 28993 89
imp 28987 28994
imp 28995 89
imp 14304 28996
imp 28792 28997
all 28998
all 28999
* 28981 364
s 29001
= 7 29002
imp 29003 89
all 29004
imp 29005 89
* 1 29002
+ 29007 5
= 512 29008
imp 29009 89
all 29010
imp 29011 89
imp 29012 89
imp 29006 29013
imp 29014 89
imp 15003 29015
imp 28792 29016
all 29017
all 29018
* 28981 112
s 29020
= 7 29021
imp 29022 89
all 29023
imp 29024 89
* 1 29021
+ 29026 5
= 127 29027
imp 29028 89
all 29029
imp 29030 89
imp 29031 89
imp 29025 29032
imp 29033 89
imp 14320 29034
imp 28792 29035
all 29036
all 29037
imp 29038 89
imp 29019 29039
imp 29040 89
imp 29041 89
imp 29000 29042
imp 29043 89
imp 29044 89
imp 28979 29045
imp 29046 89
imp 29047 89
imp 28976 29048
imp 29049 89
imp 29050 89
imp 28973 29051
imp 29052 89
imp 29053 89
imp 28966 29054
imp 29055 89
imp 29056 89
all 29057
imp 29058 89
imp 29059 89
all 29060
imp 29061 89
imp 29062 89
all 29063
imp 29064 89
imp 29065 89
all 29066
imp 29067 89
imp 29068 89
all 29069
imp 29070 89
imp 29071 89
all 29072
imp 29073 89
+ 738 958
= 562 29075
imp 29076 89
all 29077
imp 29078 89
imp 29079 13802
all 29080
all 29081
all 29082
all 29083
= 169 1002
imp 29085 89
all 29086
imp 29087 89
imp 29088 15158
all 29089
all 29090
imp 29088 15162
all 29092
all 29093
imp 29088 15166
all 29095
all 29096
+ 1002 17
s 29098
* 29099 519
s 29100
= 7 29101
imp 29102 89
all 29103
imp 29104 89
* 1 29101
+ 29106 5
= 690 29107
imp 29108 89
all 29109
imp 29110 89
imp 29111 89
imp 29105 29112
imp 29113 89
imp 2380 29114
imp 28970 29115
all 29116
all 29117
* 29099 364
s 29119
= 7 29120
imp 29121 89
all 29122
imp 29123 89
* 1 29120
+ 29125 5
= 512 29126
imp 29127 89
all 29128
imp 29129 89
imp 29130 89
imp 29124 29131
imp 29132 89
imp 934 29133
imp 28970 29134
all 29135
all 29136
* 29099 112
s 29138
= 7 29139
imp 29140 89
all 29141
imp 29142 89
* 1 29139
+ 29144 5
= 127 29145
imp 29146 89
all 29147
imp 29148 89
imp 29149 89
imp 29143 29150
imp 29151 89
imp 973 29152
imp 28970 29153
all 29154
all 29155
imp 29156 89
imp 29137 29157
imp 29158 89
imp 29159 89
imp 29118 29160
imp 29161 89
imp 29162 89
imp 29097 29163
imp 29164 89
imp 29165 89
imp 29094 29166
imp 29167 89
imp 29168 89
imp 29091 29169
imp 29170 89
imp 29171 89
imp 29084 29172
imp 29173 89
imp 29174 89
all 29175
imp 29176 89
imp 29177 89
all 29178
imp 29179 89
imp 29180 89
all 29181
imp 29182 89
imp 29183 89
all 29184
imp 29185 89
imp 29186 89
all 29187
imp 29188 89
imp 29189 89
all 29190
imp 29191 89
= 995 1572
imp 29193 89
all 29194
imp 29195 89
imp 29196 89
imp 1570 29197
imp 29198 89
imp 13423 19558
imp 29200 89
imp 29201 89
imp 735 29202
imp 29203 89
imp 1609 29204
imp 1594 29205
imp 29199 29206
imp 28953 29207
all 29208
all 29209
all 29210
all 29211
= 937 692
imp 29213 89
all 29214
imp 29215 89
imp 29216 89
imp 689 29217
imp 29218 89
imp 14979 29219
imp 28970 29220
all 29221
all 29222
= 937 28989
imp 29224 89
all 29225
imp 29226 89
imp 29227 89
imp 28987 29228
imp 29229 89
imp 14304 29230
imp 28792 29231
all 29232
all 29233
imp 29234 29042
imp 29235 89
imp 29236 89
imp 28979 29237
imp 29238 89
imp 29239 89
imp 28976 29240
imp 29241 89
imp 29242 89
imp 29223 29243
imp 29244 89
imp 29245 89
imp 29212 29246
imp 29247 89
imp 29248 89
all 29249
imp 29250 89
imp 29251 89
all 29252
imp 29253 89
imp 29254 89
all 29255
imp 29256 89
imp 29257 89
all 29258
imp 29259 89
imp 29260 89
all 29261
imp 29262 89
spec 29190 364 3885
imp 13345 19397
imp 29265 89
imp 29266 89
imp 735 29267
imp 29268 89
imp 1609 29269
imp 1594 29270
imp 1628 29271
imp 28775 29272
all 29273
all 29274
all 29275
all 29276
imp 14641 1522
imp 28792 29278
all 29279
all 29280
* 28803 974
s 29282
= 7 29283
imp 29284 89
all 29285
imp 29286 89
* 1 29283
+ 29288 5
= 981 29289
imp 29290 89
all 29291
imp 29292 89
imp 29293 89
imp 29287 29294
imp 29295 89
imp 934 29296
imp 28666 29297
all 29298
all 29299
imp 29300 28864
imp 29301 89
imp 29302 89
imp 28801 29303
imp 29304 89
imp 29305 89
imp 28798 29306
imp 29307 89
imp 29308 89
imp 29281 29309
imp 29310 89
imp 29311 89
imp 29277 29312
imp 29313 89
imp 29314 89
all 29315
imp 29316 89
imp 29317 89
all 29318
imp 29319 89
imp 29320 89
all 29321
imp 29322 89
imp 29323 89
all 29324
imp 29325 89
spec 29261 127 3885
= 974 1587
imp 29328 89
all 29329
imp 29330 89
imp 29331 89
imp 1585 29332
imp 29333 89
imp 7602 19272
imp 29335 89
imp 29336 89
imp 735 29337
imp 29338 89
imp 1609 29339
imp 29334 29340
imp 14088 29341
imp 28649 29342
all 29343
all 29344
all 29345
all 29346
= 7 1851
imp 29348 89
all 29349
imp 29350 89
+ 1856 5
= 974 29352
imp 29353 89
all 29354
imp 29355 89
imp 29356 89
imp 29351 29357
imp 29358 89
imp 14272 29359
imp 28666 29360
all 29361
all 29362
= 757 2394
imp 29364 89
all 29365
imp 29366 89
imp 29367 89
imp 2392 29368
imp 29369 89
imp 14288 29370
imp 28666 29371
all 29372
all 29373
* 28677 1018
s 29375
= 7 29376
imp 29377 89
all 29378
imp 29379 89
* 1 29376
+ 29381 5
= 974 29382
imp 29383 89
all 29384
imp 29385 89
imp 29386 89
imp 29380 29387
imp 29388 89
imp 15003 29389
imp 20661 29390
all 29391
all 29392
= 757 28704
imp 29394 89
all 29395
imp 29396 89
imp 29397 89
imp 28702 29398
imp 29399 89
imp 14320 29400
imp 20661 29401
all 29402
all 29403
imp 29404 28735
imp 29405 89
imp 29406 89
imp 29393 29407
imp 29408 89
imp 29409 89
imp 28675 29410
imp 29411 89
imp 29412 89
imp 29374 29413
imp 29414 89
imp 29415 89
imp 29363 29416
imp 29417 89
imp 29418 89
imp 29347 29419
imp 29420 89
imp 29421 89
all 29422
imp 29423 89
imp 29424 89
all 29425
imp 29426 89
imp 29427 89
all 29428
imp 29429 89
spec 29324 112 3885
imp 7457 19107
imp 29432 89
imp 29433 89
imp 735 29434
imp 29435 89
imp 1609 29436
imp 2495 29437
imp 2483 29438
imp 28459 29439
all 29440
all 29441
all 29442
all 29443
imp 13823 1541
imp 20661 29445
all 29446
all 29447
imp 20661 2618
all 29449
all 29450
* 20293 757
s 29452
= 7 29453
imp 29454 89
all 29455
imp 29456 89
* 1 29453
+ 29458 5
= 1018 29459
imp 29460 89
all 29461
imp 29462 89
imp 29463 89
imp 29457 29464
imp 29465 89
imp 973 29466
imp 28350 29467
all 29468
all 29469
imp 1011 28496
imp 28350 29471
all 29472
all 29473
imp 29474 28539
imp 29475 89
imp 29476 89
imp 29470 29477
imp 29478 89
imp 29479 89
imp 28481 29480
imp 29481 89
imp 29482 89
imp 29451 29483
imp 29484 89
imp 29485 89
imp 29448 29486
imp 29487 89
imp 29488 89
imp 29444 29489
imp 29490 89
imp 29491 89
all 29492
imp 29493 89
imp 29494 89
all 29495
imp 29496 89
spec 29428 17 3885
= 519 1602
imp 29499 89
all 29500
imp 29501 89
imp 29502 89
imp 1600 29503
imp 29504 89
imp 7312 18978
imp 29506 89
imp 29507 89
imp 735 29508
imp 29509 89
imp 29505 29510
imp 10006 29511
imp 9991 29512
imp 28333 29513
all 29514
all 29515
all 29516
all 29517
= 7 6993
imp 29519 89
all 29520
imp 29521 89
+ 6998 5
= 757 29523
imp 29524 89
all 29525
imp 29526 89
imp 29527 89
imp 29522 29528
imp 29529 89
imp 14288 29530
imp 28350 29531
all 29532
all 29533
imp 14304 528
imp 28350 29535
all 29536
all 29537
= 364 318
imp 29539 89
all 29540
imp 29541 89
imp 29542 89
imp 307 29543
imp 29544 89
imp 15003 29545
imp 28350 29546
all 29547
all 29548
* 20278 690
s 29550
= 7 29551
imp 29552 89
all 29553
imp 29554 89
* 1 29551
+ 29556 5
= 757 29557
imp 29558 89
all 29559
imp 29560 89
imp 29561 89
imp 29555 29562
imp 29563 89
imp 14320 29564
imp 2617 29565
all 29566
all 29567
* 20278 512
s 29569
= 7 29570
imp 29571 89
all 29572
imp 29573 89
* 1 29570
+ 29575 5
= 519 29576
imp 29577 89
all 29578
imp 29579 89
imp 29580 89
imp 29574 29581
imp 29582 89
imp 14353 29583
imp 2617 29584
all 29585
all 29586
= 364 28407
imp 29588 89
all 29589
imp 29590 89
imp 29591 89
imp 28405 29592
imp 29593 89
imp 14384 29594
imp 2617 29595
all 29596
all 29597
imp 29598 89
imp 29587 29599
imp 29600 89
imp 29601 89
imp 29568 29602
imp 29603 89
imp 29604 89
imp 29549 29605
imp 29606 89
imp 29607 89
imp 29538 29608
imp 29609 89
imp 29610 89
imp 29534 29611
imp 29612 89
imp 29613 89
imp 29518 29614
imp 29615 89
imp 29616 89
all 29617
imp 29618 89
spec 29495 5 3885
spec 29617 1 3885
= 562 974
imp 29622 89
all 29623
imp 29624 89
imp 29625 2356
all 29626
all 29627
all 29628
all 29629
= 562 981
imp 29631 89
all 29632
imp 29633 89
imp 29634 2303
all 29635
all 29636
all 29637
all 29638
= 562 937
imp 29640 89
all 29641
imp 29642 89
imp 7312 15375
imp 29644 89
imp 29645 89
imp 735 29646
imp 29647 89
imp 15256 29648
imp 15244 29649
imp 15232 29650
imp 29643 29651
all 29652
all 29653
all 29654
all 29655
= 7 8550
imp 29657 89
all 29658
imp 29659 89
+ 8555 5
= 995 29661
imp 29662 89
all 29663
imp 29664 89
imp 29665 89
imp 29660 29666
imp 29667 89
= 665 921
imp 29669 89
all 29670
imp 29671 89
+ 926 112
= 785 29673
imp 29674 89
all 29675
imp 29676 89
imp 29677 89
imp 29672 29678
imp 29679 89
= 850 8628
imp 29681 89
all 29682
imp 29683 89
+ 8633 512
= 785 29685
imp 29686 89
all 29687
imp 29688 89
imp 29689 89
imp 29684 29690
imp 29691 89
imp 29692 89
imp 8286 29693
imp 29694 89
imp 29695 89
imp 8271 29696
imp 29697 89
imp 29698 89
imp 29680 29699
imp 29700 89
imp 29701 89
imp 8256 29702
imp 29703 89
imp 29704 89
imp 8244 29705
imp 29706 89
imp 29707 89
imp 765 29708
imp 29709 89
imp 29710 89
imp 761 29711
imp 29712 89
imp 29713 89
all 29714
imp 29715 89
imp 29716 89
all 29717
imp 29718 89
imp 29719 89
all 29720
imp 29721 89
imp 756 29722
imp 755 29723
all 29724
all 29725
imp 29726 89
imp 754 29727
imp 29728 89
imp 29729 89
imp 745 29730
imp 29731 89
imp 29732 89
imp 7312 29733
imp 29734 89
imp 29735 89
imp 735 29736
imp 29737 89
imp 29668 29738
imp 8229 29739
imp 8214 29740
imp 2312 29741
all 29742
all 29743
all 29744
all 29745
imp 15003 9723
imp 28350 29747
all 29748
all 29749
imp 2409 29565
all 29751
all 29752
imp 2409 29584
all 29754
all 29755
* 20278 127
s 29757
= 7 29758
imp 29759 89
all 29760
imp 29761 89
* 1 29758
+ 29763 5
= 364 29764
imp 29765 89
all 29766
imp 29767 89
imp 29768 89
imp 29762 29769
imp 29770 89
imp 14384 29771
imp 2409 29772
all 29773
all 29774
+ 937 364
= 562 29776
imp 29777 89
all 29778
imp 29779 89
imp 7312 10122
imp 29781 89
imp 29782 89
imp 735 29783
imp 29784 89
imp 10021 29785
imp 10006 29786
imp 9991 29787
imp 29780 29788
all 29789
all 29790
all 29791
all 29792
imp 29775 29793
imp 29756 29794
imp 29753 29795
imp 29750 29796
imp 29538 29797
imp 29534 29798
imp 29746 29799
imp 29656 29800
imp 7457 15717
imp 29802 89
imp 29803 89
imp 735 29804
imp 29805 89
imp 15598 29806
imp 15586 29807
imp 15574 29808
imp 2121 29809
all 29810
all 29811
all 29812
all 29813
imp 7457 1373
imp 29815 89
imp 29816 89
imp 735 29817
imp 29818 89
imp 1249 29819
imp 1234 29820
imp 1219 29821
imp 2312 29822
all 29823
all 29824
all 29825
all 29826
imp 2365 29445
all 29828
all 29829
imp 2365 2618
all 29831
all 29832
imp 2365 2622
all 29834
all 29835
imp 973 2424
imp 2409 29837
all 29838
all 29839
imp 1011 2443
imp 2409 29841
all 29842
all 29843
imp 1560 2462
imp 2409 29845
all 29846
all 29847
imp 2471 7465
all 29849
all 29850
all 29851
all 29852
imp 29848 29853
imp 29844 29854
imp 29840 29855
imp 29836 29856
imp 29833 29857
imp 29830 29858
imp 29827 29859
imp 29814 29860
all 29861
imp 7602 16022
imp 29863 89
imp 29864 89
imp 735 29865
imp 29866 89
imp 15903 29867
imp 15891 29868
imp 15879 29869
imp 2121 29870
all 29871
all 29872
all 29873
all 29874
imp 7602 14063
imp 29876 89
imp 29877 89
imp 735 29878
imp 29879 89
imp 13974 29880
imp 13962 29881
imp 7944 29882
imp 2312 29883
all 29884
all 29885
all 29886
all 29887
imp 2365 29360
all 29889
all 29890
imp 2365 29531
all 29892
all 29893
= 519 2394
imp 29895 89
all 29896
imp 29897 89
imp 29898 89
imp 2392 29899
imp 29900 89
imp 14304 29901
imp 2365 29902
all 29903
all 29904
* 721 1018
s 29906
= 7 29907
imp 29908 89
all 29909
imp 29910 89
* 1 29907
+ 29912 5
= 974 29913
imp 29914 89
all 29915
imp 29916 89
imp 29917 89
imp 29911 29918
imp 29919 89
imp 15003 29920
imp 2409 29921
all 29922
all 29923
* 721 690
s 29925
= 7 29926
imp 29927 89
all 29928
imp 29929 89
* 1 29926
+ 29931 5
= 757 29932
imp 29933 89
all 29934
imp 29935 89
imp 29936 89
imp 29930 29937
imp 29938 89
imp 14320 29939
imp 2409 29940
all 29941
all 29942
= 519 2455
imp 29944 89
all 29945
imp 29946 89
imp 29947 89
imp 2453 29948
imp 29949 89
imp 14353 29950
imp 2409 29951
all 29952
all 29953
imp 7602 21861
imp 29955 89
imp 29956 89
imp 735 29957
imp 29958 89
imp 21806 29959
imp 14100 29960
imp 14088 29961
imp 2471 29962
all 29963
all 29964
all 29965
all 29966
imp 29954 29967
imp 29943 29968
imp 29924 29969
imp 29905 29970
imp 29894 29971
imp 29891 29972
imp 29888 29973
imp 29875 29974
all 29975
all 29976
imp 13345 16356
imp 29978 89
imp 29979 89
imp 735 29980
imp 29981 89
imp 16237 29982
imp 16225 29983
imp 16213 29984
imp 2121 29985
all 29986
all 29987
all 29988
all 29989
imp 13345 14590
imp 29991 89
imp 29992 89
imp 735 29993
imp 29994 89
imp 14477 29995
imp 14465 29996
imp 14453 29997
imp 2312 29998
all 29999
all 30000
all 30001
all 30002
imp 2365 29278
all 30004
all 30005
imp 2365 13828
all 30007
all 30008
* 721 974
s 30010
= 7 30011
imp 30012 89
all 30013
imp 30014 89
* 1 30011
+ 30016 5
= 981 30017
imp 30018 89
all 30019
imp 30020 89
imp 30021 89
imp 30015 30022
imp 30023 89
imp 934 30024
imp 2409 30025
all 30026
all 30027
imp 1011 2462
imp 2409 30029
all 30030
all 30031
imp 13345 21750
imp 30033 89
imp 30034 89
imp 735 30035
imp 30036 89
imp 2507 30037
imp 1643 30038
imp 1628 30039
imp 2471 30040
all 30041
all 30042
all 30043
all 30044
imp 30032 30045
imp 29840 30046
imp 30028 30047
imp 30009 30048
imp 29830 30049
imp 30006 30050
imp 30003 30051
imp 29990 30052
all 30053
all 30054
all 30055
= 7 15219
imp 30057 89
all 30058
imp 30059 89
+ 15224 5
= 1260 30061
imp 30062 89
all 30063
imp 30064 89
imp 30065 89
imp 30060 30066
imp 30067 89
= 665 15258
imp 30069 89
all 30070
imp 30071 89
+ 15263 112
= 13512 30073
imp 30074 89
all 30075
imp 30076 89
imp 30077 89
imp 30072 30078
imp 30079 89
= 850 15297
imp 30081 89
all 30082
imp 30083 89
+ 15302 512
= 13512 30085
imp 30086 89
all 30087
imp 30088 89
imp 30089 89
imp 30084 30090
imp 30091 89
imp 30092 89
imp 16548 30093
imp 30094 89
imp 30095 89
imp 16536 30096
imp 30097 89
imp 30098 89
imp 30080 30099
imp 30100 89
imp 30101 89
imp 16514 30102
imp 30103 89
imp 30104 89
imp 16502 30105
imp 30106 89
imp 30107 89
imp 765 30108
imp 30109 89
imp 30110 89
imp 761 30111
imp 30112 89
imp 30113 89
all 30114
imp 30115 89
imp 30116 89
all 30117
imp 30118 89
imp 30119 89
all 30120
imp 30121 89
imp 756 30122
imp 755 30123
all 30124
all 30125
imp 30126 89
imp 754 30127
imp 30128 89
imp 30129 89
imp 745 30130
imp 30131 89
imp 30132 89
imp 13423 30133
imp 30134 89
imp 30135 89
imp 735 30136
imp 30137 89
imp 30068 30138
imp 16480 30139
imp 16468 30140
imp 2121 30141
all 30142
all 30143
all 30144
all 30145
imp 13423 14862
imp 30147 89
imp 30148 89
imp 735 30149
imp 30150 89
imp 14743 30151
imp 14731 30152
imp 14719 30153
imp 2312 30154
all 30155
all 30156
all 30157
all 30158
imp 14979 14384
imp 2365 30160
all 30161
all 30162
= 974 692
imp 30164 89
all 30165
imp 30166 89
imp 30167 89
imp 689 30168
imp 30169 89
imp 14272 30170
imp 2365 30171
all 30172
all 30173
imp 2365 14289
all 30175
all 30176
* 721 981
s 30178
= 7 30179
imp 30180 89
all 30181
imp 30182 89
* 1 30179
+ 30184 5
= 937 30185
imp 30186 89
all 30187
imp 30188 89
imp 30189 89
imp 30183 30190
imp 30191 89
imp 14304 30192
imp 2409 30193
all 30194
all 30195
= 974 2436
imp 30197 89
all 30198
imp 30199 89
imp 30200 89
imp 2434 30201
imp 30202 89
imp 15003 30203
imp 2409 30204
all 30205
all 30206
imp 14320 2462
imp 2409 30208
all 30209
all 30210
imp 13423 21651
imp 30212 89
imp 30213 89
imp 735 30214
imp 30215 89
imp 2507 30216
imp 21597 30217
imp 8886 30218
imp 2471 30219
all 30220
all 30221
all 30222
all 30223
imp 30211 30224
imp 30207 30225
imp 30196 30226
imp 30177 30227
imp 30174 30228
imp 30163 30229
imp 30159 30230
imp 30146 30231
all 30232
all 30233
all 30234
all 30235
= 7 15561
imp 30237 89
all 30238
imp 30239 89
+ 15566 5
= 2184 30241
imp 30242 89
all 30243
imp 30244 89
imp 30245 89
imp 30240 30246
imp 30247 89
= 665 15600
imp 30249 89
all 30250
imp 30251 89
+ 15605 112
= 13604 30253
imp 30254 89
all 30255
imp 30256 89
imp 30257 89
imp 30252 30258
imp 30259 89
= 850 15639
imp 30261 89
all 30262
imp 30263 89
+ 15644 512
= 13604 30265
imp 30266 89
all 30267
imp 30268 89
imp 30269 89
imp 30264 30270
imp 30271 89
imp 30272 89
imp 16790 30273
imp 30274 89
imp 30275 89
imp 16778 30276
imp 30277 89
imp 30278 89
imp 30260 30279
imp 30280 89
imp 30281 89
imp 16763 30282
imp 30283 89
imp 30284 89
imp 16751 30285
imp 30286 89
imp 30287 89
imp 765 30288
imp 30289 89
imp 30290 89
imp 761 30291
imp 30292 89
imp 30293 89
all 30294
imp 30295 89
imp 30296 89
all 30297
imp 30298 89
imp 30299 89
all 30300
imp 30301 89
imp 756 30302
imp 755 30303
all 30304
all 30305
imp 30306 89
imp 754 30307
imp 30308 89
imp 30309 89
imp 745 30310
imp 30311 89
imp 30312 89
imp 13515 30313
imp 30314 89
imp 30315 89
imp 735 30316
imp 30317 89
imp 30248 30318
imp 16736 30319
imp 16724 30320
imp 2121 30321
all 30322
all 30323
all 30324
all 30325
imp 13515 2295
imp 30327 89
imp 30328 89
imp 735 30329
imp 30330 89
imp 2163 30331
imp 2151 30332
imp 2136 30333
imp 2312 30334
all 30335
all 30336
all 30337
all 30338
imp 15157 1560
imp 2365 30340
all 30341
all 30342
imp 2365 14642
all 30344
all 30345
imp 2365 14646
all 30347
all 30348
* 721 937
s 30350
= 7 30351
imp 30352 89
all 30353
imp 30354 89
* 1 30351
+ 30356 5
= 944 30357
imp 30358 89
all 30359
imp 30360 89
imp 30361 89
imp 30355 30362
imp 30363 89
imp 2380 30364
imp 2409 30365
all 30366
all 30367
imp 934 2443
imp 2409 30369
all 30370
all 30371
imp 973 2462
imp 2409 30373
all 30374
all 30375
imp 13515 21538
imp 30377 89
imp 30378 89
imp 735 30379
imp 30380 89
imp 2507 30381
imp 2495 30382
imp 8781 30383
imp 2471 30384
all 30385
all 30386
all 30387
all 30388
imp 30376 30389
imp 30372 30390
imp 30368 30391
imp 30349 30392
imp 30346 30393
imp 30343 30394
imp 30339 30395
imp 30326 30396
all 30397
all 30398
all 30399
all 30400
all 30401
= 169 16455
imp 30403 89
all 30404
imp 30405 89
+ 16460 17
= 2174 30407
imp 30408 89
all 30409
imp 30410 89
imp 30411 89
imp 30406 30412
imp 30413 89
= 7 15866
imp 30415 89
all 30416
imp 30417 89
+ 15871 5
= 2191 30419
imp 30420 89
all 30421
imp 30422 89
imp 30423 89
imp 30418 30424
imp 30425 89
= 562 16489
imp 30427 89
all 30428
imp 30429 89
+ 16494 127
= 15129 30431
imp 30432 89
all 30433
imp 30434 89
imp 30435 89
imp 30430 30436
imp 30437 89
= 665 15905
imp 30439 89
all 30440
imp 30441 89
+ 15910 112
= 13697 30443
imp 30444 89
all 30445
imp 30446 89
imp 30447 89
imp 30442 30448
imp 30449 89
= 665 16523
imp 30451 89
all 30452
imp 30453 89
+ 16528 112
= 15129 30455
imp 30456 89
all 30457
imp 30458 89
imp 30459 89
imp 30454 30460
imp 30461 89
= 850 15944
imp 30463 89
all 30464
imp 30465 89
+ 15949 512
= 13697 30467
imp 30468 89
all 30469
imp 30470 89
imp 30471 89
imp 30466 30472
imp 30473 89
imp 30474 89
imp 30462 30475
imp 30476 89
imp 30477 89
imp 16989 30478
imp 30479 89
imp 30480 89
imp 30450 30481
imp 30482 89
imp 30483 89
imp 30438 30484
imp 30485 89
imp 30486 89
imp 16967 30487
imp 30488 89
imp 30489 89
imp 765 30490
imp 30491 89
imp 30492 89
imp 761 30493
imp 30494 89
imp 30495 89
all 30496
imp 30497 89
imp 30498 89
all 30499
imp 30500 89
imp 30501 89
all 30502
imp 30503 89
imp 756 30504
imp 755 30505
all 30506
all 30507
imp 30508 89
imp 754 30509
imp 30510 89
imp 30511 89
imp 745 30512
imp 30513 89
imp 30514 89
imp 13607 30515
imp 30516 89
imp 30517 89
imp 735 30518
imp 30519 89
imp 30426 30520
imp 30414 30521
imp 16945 30522
imp 2121 30523
all 30524
all 30525
all 30526
all 30527
imp 13607 15375
imp 30529 89
imp 30530 89
imp 735 30531
imp 30532 89
imp 15256 30533
imp 15244 30534
imp 15232 30535
imp 2312 30536
all 30537
all 30538
all 30539
all 30540
= 995 1534
imp 30542 89
all 30543
imp 30544 89
imp 30545 89
imp 1532 30546
imp 30547 89
imp 15491 30548
imp 2365 30549
all 30550
all 30551
imp 2365 14980
all 30553
all 30554
imp 2365 14984
all 30556
all 30557
= 995 2417
imp 30559 89
all 30560
imp 30561 89
imp 30562 89
imp 2415 30563
imp 30564 89
imp 14288 30565
imp 2409 30566
all 30567
all 30568
imp 14304 2443
imp 2409 30570
all 30571
all 30572
imp 15003 2462
imp 2409 30574
all 30575
all 30576
imp 13607 21451
imp 30578 89
imp 30579 89
imp 735 30580
imp 30581 89
imp 2507 30582
imp 2495 30583
imp 21400 30584
imp 2471 30585
all 30586
all 30587
all 30588
all 30589
imp 30577 30590
imp 30573 30591
imp 30569 30592
imp 30558 30593
imp 30555 30594
imp 30552 30595
imp 30541 30596
imp 30528 30597
all 30598
all 30599
all 30600
all 30601
all 30602
all 30603
= 169 16711
imp 30605 89
all 30606
imp 30607 89
+ 16716 17
= 13512 30609
imp 30610 89
all 30611
imp 30612 89
imp 30613 89
imp 30608 30614
imp 30615 89
= 7 16200
imp 30617 89
all 30618
imp 30619 89
+ 16205 5
= 2167 30621
imp 30622 89
all 30623
imp 30624 89
imp 30625 89
imp 30620 30626
imp 30627 89
= 562 16738
imp 30629 89
all 30630
imp 30631 89
+ 16743 127
= 15463 30633
imp 30634 89
all 30635
imp 30636 89
imp 30637 89
imp 30632 30638
imp 30639 89
= 665 16239
imp 30641 89
all 30642
imp 30643 89
+ 16244 112
= 14951 30645
imp 30646 89
all 30647
imp 30648 89
imp 30649 89
imp 30644 30650
imp 30651 89
= 665 16765
imp 30653 89
all 30654
imp 30655 89
+ 16770 112
= 15463 30657
imp 30658 89
all 30659
imp 30660 89
imp 30661 89
imp 30656 30662
imp 30663 89
= 850 16278
imp 30665 89
all 30666
imp 30667 89
+ 16283 512
= 14951 30669
imp 30670 89
all 30671
imp 30672 89
imp 30673 89
imp 30668 30674
imp 30675 89
imp 30676 89
imp 30664 30677
imp 30678 89
imp 30679 89
imp 17189 30680
imp 30681 89
imp 30682 89
imp 30652 30683
imp 30684 89
imp 30685 89
imp 30640 30686
imp 30687 89
imp 30688 89
imp 17174 30689
imp 30690 89
imp 30691 89
imp 765 30692
imp 30693 89
imp 30694 89
imp 761 30695
imp 30696 89
imp 30697 89
all 30698
imp 30699 89
imp 30700 89
all 30701
imp 30702 89
imp 30703 89
all 30704
imp 30705 89
imp 756 30706
imp 755 30707
all 30708
all 30709
imp 30710 89
imp 754 30711
imp 30712 89
imp 30713 89
imp 745 30714
imp 30715 89
imp 30716 89
imp 13700 30717
imp 30718 89
imp 30719 89
imp 735 30720
imp 30721 89
imp 30628 30722
imp 30616 30723
imp 17159 30724
imp 2121 30725
all 30726
all 30727
all 30728
all 30729
imp 13700 15717
imp 30731 89
imp 30732 89
imp 735 30733
imp 30734 89
imp 15598 30735
imp 15586 30736
imp 15574 30737
imp 2312 30738
all 30739
all 30740
all 30741
all 30742
imp 15809 1541
imp 2365 30744
all 30745
all 30746
imp 2365 15158
all 30748
all 30749
imp 2365 15162
all 30751
all 30752
imp 13823 2424
imp 2409 30754
all 30755
all 30756
imp 2380 2443
imp 2409 30758
all 30759
all 30760
imp 934 2462
imp 2409 30762
all 30763
all 30764
imp 2471 13708
all 30766
all 30767
all 30768
all 30769
imp 30765 30770
imp 30761 30771
imp 30757 30772
imp 30753 30773
imp 30750 30774
imp 30747 30775
imp 30743 30776
imp 30730 30777
all 30778
all 30779
all 30780
all 30781
all 30782
all 30783
all 30784
* 561 13697
s 30786
= 665 30787
imp 30788 89
all 30789
imp 30790 89
* 1 30787
+ 30792 112
= 14951 30793
imp 30794 89
all 30795
imp 30796 89
imp 30797 89
imp 30791 30798
imp 30799 89
= 169 16932
imp 30801 89
all 30802
imp 30803 89
+ 16937 17
= 13604 30805
imp 30806 89
all 30807
imp 30808 89
imp 30809 89
imp 30804 30810
imp 30811 89
= 7 16455
imp 30813 89
all 30814
imp 30815 89
+ 16460 5
= 2174 30817
imp 30818 89
all 30819
imp 30820 89
imp 30821 89
imp 30816 30822
imp 30823 89
* 168 16107
s 30825
= 767 30826
imp 30827 89
all 30828
imp 30829 89
* 1 30826
+ 30831 690
= 16375 30832
imp 30833 89
all 30834
imp 30835 89
imp 30836 89
imp 30830 30837
imp 30838 89
= 562 16954
imp 30840 89
all 30841
imp 30842 89
+ 16959 127
= 15781 30844
imp 30845 89
all 30846
imp 30847 89
imp 30848 89
imp 30843 30849
imp 30850 89
= 665 16489
imp 30852 89
all 30853
imp 30854 89
+ 16494 112
= 15129 30856
imp 30857 89
all 30858
imp 30859 89
imp 30860 89
imp 30855 30861
imp 30862 89
* 6 16107
s 30864
= 818 30865
imp 30866 89
all 30867
imp 30868 89
* 1 30865
+ 30870 364
= 16375 30871
imp 30872 89
all 30873
imp 30874 89
imp 30875 89
imp 30869 30876
imp 30877 89
= 665 16976
imp 30879 89
all 30880
imp 30881 89
+ 16981 112
= 15781 30883
imp 30884 89
all 30885
imp 30886 89
imp 30887 89
imp 30882 30888
imp 30889 89
= 850 16523
imp 30891 89
all 30892
imp 30893 89
+ 16528 512
= 15129 30895
imp 30896 89
all 30897
imp 30898 89
imp 30899 89
imp 30894 30900
imp 30901 89
imp 30902 89
imp 30890 30903
imp 30904 89
imp 30905 89
imp 30878 30906
imp 30907 89
imp 30908 89
imp 30863 30909
imp 30910 89
imp 30911 89
imp 30851 30912
imp 30913 89
imp 30914 89
imp 30839 30915
imp 30916 89
imp 30917 89
imp 765 30918
imp 30919 89
imp 30920 89
imp 761 30921
imp 30922 89
imp 30923 89
all 30924
imp 30925 89
imp 30926 89
all 30927
imp 30928 89
imp 30929 89
all 30930
imp 30931 89
imp 756 30932
imp 755 30933
all 30934
all 30935
imp 30936 89
imp 754 30937
imp 30938 89
imp 30939 89
imp 745 30940
imp 30941 89
imp 30942 89
imp 14954 30943
imp 30944 89
imp 30945 89
imp 735 30946
imp 30947 89
imp 30824 30948
imp 30812 30949
imp 30800 30950
imp 2121 30951
all 30952
all 30953
all 30954
all 30955
= 775 2341
imp 30957 89
all 30958
imp 30959 89
imp 30960 89
imp 2340 30961
imp 30962 89
= 2167 810
imp 30964 89
all 30965
imp 30966 89
imp 30967 89
imp 807 30968
imp 30969 89
= 2167 858
imp 30971 89
all 30972
imp 30973 89
imp 30974 89
imp 856 30975
imp 30976 89
imp 30977 89
imp 15969 30978
imp 30979 89
imp 30980 89
imp 15957 30981
imp 30982 89
imp 30983 89
imp 30970 30984
imp 30985 89
imp 30986 89
imp 15930 30987
imp 30988 89
imp 30989 89
imp 15918 30990
imp 30991 89
imp 30992 89
imp 765 30993
imp 30994 89
imp 30995 89
imp 761 30996
imp 30997 89
imp 30998 89
all 30999
imp 31000 89
imp 31001 89
all 31002
imp 31003 89
imp 31004 89
all 31005
imp 31006 89
imp 756 31007
imp 755 31008
all 31009
all 31010
imp 31011 89
imp 754 31012
imp 31013 89
imp 31014 89
imp 745 31015
imp 31016 89
imp 31017 89
imp 14954 31018
imp 31019 89
imp 31020 89
imp 735 31021
imp 31022 89
imp 30963 31023
imp 15891 31024
imp 15879 31025
imp 2312 31026
all 31027
all 31028
all 31029
all 31030
imp 16135 1541
imp 2365 31032
all 31033
all 31034
imp 2365 15492
all 31036
all 31037
imp 2365 15496
all 31039
all 31040
imp 14272 2424
imp 2409 31042
all 31043
all 31044
imp 14288 2443
imp 2409 31046
all 31047
all 31048
= 792 1515
imp 31050 89
all 31051
imp 31052 89
imp 31053 89
imp 1513 31054
imp 31055 89
imp 31056 2462
imp 2409 31057
all 31058
all 31059
imp 2471 16617
all 31061
all 31062
all 31063
all 31064
imp 31060 31065
imp 31049 31066
imp 31045 31067
imp 31041 31068
imp 31038 31069
imp 31035 31070
imp 31031 31071
imp 30956 31072
all 31073
all 31074
all 31075
all 31076
all 31077
all 31078
all 31079
all 31080
* 561 14951
s 31082
= 665 31083
imp 31084 89
all 31085
imp 31086 89
* 1 31083
+ 31088 112
= 15129 31089
imp 31090 89
all 31091
imp 31092 89
imp 31093 89
imp 31087 31094
imp 31095 89
= 169 17146
imp 31097 89
all 31098
imp 31099 89
+ 17151 17
= 13697 31101
imp 31102 89
all 31103
imp 31104 89
imp 31105 89
imp 31100 31106
imp 31107 89
= 7 16711
imp 31109 89
all 31110
imp 31111 89
+ 16716 5
= 13512 31113
imp 31114 89
all 31115
imp 31116 89
imp 31117 89
imp 31112 31118
imp 31119 89
* 168 16375
s 31121
= 767 31122
imp 31123 89
all 31124
imp 31125 89
* 1 31122
+ 31127 690
= 16623 31128
imp 31129 89
all 31130
imp 31131 89
imp 31132 89
imp 31126 31133
imp 31134 89
= 562 17161
imp 31136 89
all 31137
imp 31138 89
+ 17166 127
= 16107 31140
imp 31141 89
all 31142
imp 31143 89
imp 31144 89
imp 31139 31145
imp 31146 89
= 665 16738
imp 31148 89
all 31149
imp 31150 89
+ 16743 112
= 15463 31152
imp 31153 89
all 31154
imp 31155 89
imp 31156 89
imp 31151 31157
imp 31158 89
* 6 16375
s 31160
= 818 31161
imp 31162 89
all 31163
imp 31164 89
* 1 31161
+ 31166 364
= 16623 31167
imp 31168 89
all 31169
imp 31170 89
imp 31171 89
imp 31165 31172
imp 31173 89
= 665 17176
imp 31175 89
all 31176
imp 31177 89
+ 17181 112
= 16107 31179
imp 31180 89
all 31181
imp 31182 89
imp 31183 89
imp 31178 31184
imp 31185 89
= 850 16765
imp 31187 89
all 31188
imp 31189 89
+ 16770 512
= 15463 31191
imp 31192 89
all 31193
imp 31194 89
imp 31195 89
imp 31190 31196
imp 31197 89
imp 31198 89
imp 31186 31199
imp 31200 89
imp 31201 89
imp 31174 31202
imp 31203 89
imp 31204 89
imp 31159 31205
imp 31206 89
imp 31207 89
imp 31147 31208
imp 31209 89
imp 31210 89
imp 31135 31211
imp 31212 89
imp 31213 89
imp 765 31214
imp 31215 89
imp 31216 89
imp 761 31217
imp 31218 89
imp 31219 89
all 31220
imp 31221 89
imp 31222 89
all 31223
imp 31224 89
imp 31225 89
all 31226
imp 31227 89
imp 756 31228
imp 755 31229
all 31230
all 31231
imp 31232 89
imp 754 31233
imp 31234 89
imp 31235 89
imp 745 31236
imp 31237 89
imp 31238 89
imp 15132 31239
imp 31240 89
imp 31241 89
imp 735 31242
imp 31243 89
imp 31120 31244
imp 31108 31245
imp 31096 31246
imp 2121 31247
all 31248
all 31249
all 31250
all 31251
imp 16303 866
imp 31253 89
imp 31254 89
imp 16291 31255
imp 31256 89
imp 31257 89
imp 817 31258
imp 31259 89
imp 31260 89
imp 16264 31261
imp 31262 89
imp 31263 89
imp 16252 31264
imp 31265 89
imp 31266 89
imp 765 31267
imp 31268 89
imp 31269 89
imp 761 31270
imp 31271 89
imp 31272 89
all 31273
imp 31274 89
imp 31275 89
all 31276
imp 31277 89
imp 31278 89
all 31279
imp 31280 89
imp 756 31281
imp 755 31282
all 31283
all 31284
imp 31285 89
imp 754 31286
imp 31287 89
imp 31288 89
imp 745 31289
imp 31290 89
imp 31291 89
imp 15132 31292
imp 31293 89
imp 31294 89
imp 735 31295
imp 31296 89
imp 2348 31297
imp 16225 31298
imp 16213 31299
imp 2312 31300
all 31301
all 31302
all 31303
all 31304
imp 16403 1541
imp 2365 31306
all 31307
all 31308
imp 2365 15810
all 31310
all 31311
imp 2365 15814
all 31313
all 31314
imp 14641 2424
imp 2409 31316
all 31317
all 31318
imp 13823 2443
imp 2409 31320
all 31321
all 31322
imp 2471 16851
all 31324
all 31325
all 31326
all 31327
imp 2466 31328
imp 31323 31329
imp 31319 31330
imp 31315 31331
imp 31312 31332
imp 31309 31333
imp 31305 31334
imp 31252 31335
all 31336
all 31337
all 31338
all 31339
all 31340
all 31341
all 31342
all 31343
all 31344
* 561 15129
s 31346
= 665 31347
imp 31348 89
all 31349
imp 31350 89
* 1 31347
+ 31352 112
= 15463 31353
imp 31354 89
all 31355
imp 31356 89
imp 31357 89
imp 31351 31358
imp 31359 89
= 169 30787
imp 31361 89
all 31362
imp 31363 89
+ 30792 17
= 14951 31365
imp 31366 89
all 31367
imp 31368 89
imp 31369 89
imp 31364 31370
imp 31371 89
= 7 16932
imp 31373 89
all 31374
imp 31375 89
+ 16937 5
= 13604 31377
imp 31378 89
all 31379
imp 31380 89
imp 31381 89
imp 31376 31382
imp 31383 89
* 168 16623
s 31385
= 767 31386
imp 31387 89
all 31388
imp 31389 89
* 1 31386
+ 31391 690
= 16857 31392
imp 31393 89
all 31394
imp 31395 89
imp 31396 89
imp 31390 31397
imp 31398 89
= 562 30826
imp 31400 89
all 31401
imp 31402 89
+ 30831 127
= 16375 31404
imp 31405 89
all 31406
imp 31407 89
imp 31408 89
imp 31403 31409
imp 31410 89
= 665 16954
imp 31412 89
all 31413
imp 31414 89
+ 16959 112
= 15781 31416
imp 31417 89
all 31418
imp 31419 89
imp 31420 89
imp 31415 31421
imp 31422 89
* 6 16623
s 31424
= 818 31425
imp 31426 89
all 31427
imp 31428 89
* 1 31425
+ 31430 364
= 16857 31431
imp 31432 89
all 31433
imp 31434 89
imp 31435 89
imp 31429 31436
imp 31437 89
= 665 30865
imp 31439 89
all 31440
imp 31441 89
+ 30870 112
= 16375 31443
imp 31444 89
all 31445
imp 31446 89
imp 31447 89
imp 31442 31448
imp 31449 89
= 850 16976
imp 31451 89
all 31452
imp 31453 89
+ 16981 512
= 15781 31455
imp 31456 89
all 31457
imp 31458 89
imp 31459 89
imp 31454 31460
imp 31461 89
imp 31462 89
imp 31450 31463
imp 31464 89
imp 31465 89
imp 31438 31466
imp 31467 89
imp 31468 89
imp 31423 31469
imp 31470 89
imp 31471 89
imp 31411 31472
imp 31473 89
imp 31474 89
imp 31399 31475
imp 31476 89
imp 31477 89
imp 765 31478
imp 31479 89
imp 31480 89
imp 761 31481
imp 31482 89
imp 31483 89
all 31484
imp 31485 89
imp 31486 89
all 31487
imp 31488 89
imp 31489 89
all 31490
imp 31491 89
imp 756 31492
imp 755 31493
all 31494
all 31495
imp 31496 89
imp 754 31497
imp 31498 89
imp 31499 89
imp 745 31500
imp 31501 89
imp 31502 89
imp 15466 31503
imp 31504 89
imp 31505 89
imp 735 31506
imp 31507 89
imp 31384 31508
imp 31372 31509
imp 31360 31510
imp 2121 31511
all 31512
all 31513
all 31514
all 31515
= 2191 2329
imp 31517 89
all 31518
imp 31519 89
imp 31520 89
imp 2328 31521
imp 31522 89
= 13697 794
imp 31524 89
all 31525
imp 31526 89
imp 31527 89
imp 791 31528
imp 31529 89
= 13697 841
imp 31531 89
all 31532
imp 31533 89
imp 31534 89
imp 839 31535
imp 31536 89
imp 31537 866
imp 31538 89
imp 31539 89
imp 16536 31540
imp 31541 89
imp 31542 89
imp 817 31543
imp 31544 89
imp 31545 89
imp 31530 31546
imp 31547 89
imp 31548 89
imp 16502 31549
imp 31550 89
imp 31551 89
imp 765 31552
imp 31553 89
imp 31554 89
imp 761 31555
imp 31556 89
imp 31557 89
all 31558
imp 31559 89
imp 31560 89
all 31561
imp 31562 89
imp 31563 89
all 31564
imp 31565 89
imp 756 31566
imp 755 31567
all 31568
all 31569
imp 31570 89
imp 754 31571
imp 31572 89
imp 31573 89
imp 745 31574
imp 31575 89
imp 31576 89
imp 15466 31577
imp 31578 89
imp 31579 89
imp 735 31580
imp 31581 89
imp 2348 31582
imp 31523 31583
imp 16468 31584
imp 2312 31585
all 31586
all 31587
all 31588
all 31589
imp 16651 1541
imp 2365 31591
all 31592
all 31593
imp 2365 16136
all 31595
all 31596
imp 2365 16140
all 31598
all 31599
imp 14979 2424
imp 2409 31601
all 31602
all 31603
= 1260 1553
imp 31605 89
all 31606
imp 31607 89
imp 31608 89
imp 1551 31609
imp 31610 89
imp 31611 2443
imp 2409 31612
all 31613
all 31614
imp 2471 17057
all 31616
all 31617
all 31618
all 31619
imp 2466 31620
imp 31615 31621
imp 31604 31622
imp 31600 31623
imp 31597 31624
imp 31594 31625
imp 31590 31626
imp 31516 31627
all 31628
all 31629
all 31630
all 31631
all 31632
all 31633
all 31634
all 31635
all 31636
all 31637
* 561 15463
s 31639
= 665 31640
imp 31641 89
all 31642
imp 31643 89
* 1 31640
+ 31645 112
= 15781 31646
imp 31647 89
all 31648
imp 31649 89
imp 31650 89
imp 31644 31651
imp 31652 89
= 169 31083
imp 31654 89
all 31655
imp 31656 89
+ 31088 17
= 15129 31658
imp 31659 89
all 31660
imp 31661 89
imp 31662 89
imp 31657 31663
imp 31664 89
= 7 17146
imp 31666 89
all 31667
imp 31668 89
+ 17151 5
= 13697 31670
imp 31671 89
all 31672
imp 31673 89
imp 31674 89
imp 31669 31675
imp 31676 89
* 168 16857
s 31678
= 767 31679
imp 31680 89
all 31681
imp 31682 89
* 1 31679
+ 31684 690
= 17063 31685
imp 31686 89
all 31687
imp 31688 89
imp 31689 89
imp 31683 31690
imp 31691 89
= 562 31122
imp 31693 89
all 31694
imp 31695 89
+ 31127 127
= 16623 31697
imp 31698 89
all 31699
imp 31700 89
imp 31701 89
imp 31696 31702
imp 31703 89
= 665 17161
imp 31705 89
all 31706
imp 31707 89
+ 17166 112
= 16107 31709
imp 31710 89
all 31711
imp 31712 89
imp 31713 89
imp 31708 31714
imp 31715 89
* 6 16857
s 31717
= 818 31718
imp 31719 89
all 31720
imp 31721 89
* 1 31718
+ 31723 364
= 17063 31724
imp 31725 89
all 31726
imp 31727 89
imp 31728 89
imp 31722 31729
imp 31730 89
= 665 31161
imp 31732 89
all 31733
imp 31734 89
+ 31166 112
= 16623 31736
imp 31737 89
all 31738
imp 31739 89
imp 31740 89
imp 31735 31741
imp 31742 89
= 850 17176
imp 31744 89
all 31745
imp 31746 89
+ 17181 512
= 16107 31748
imp 31749 89
all 31750
imp 31751 89
imp 31752 89
imp 31747 31753
imp 31754 89
imp 31755 89
imp 31743 31756
imp 31757 89
imp 31758 89
imp 31731 31759
imp 31760 89
imp 31761 89
imp 31716 31762
imp 31763 89
imp 31764 89
imp 31704 31765
imp 31766 89
imp 31767 89
imp 31692 31768
imp 31769 89
imp 31770 89
imp 765 31771
imp 31772 89
imp 31773 89
imp 761 31774
imp 31775 89
imp 31776 89
all 31777
imp 31778 89
imp 31779 89
all 31780
imp 31781 89
imp 31782 89
all 31783
imp 31784 89
imp 756 31785
imp 755 31786
all 31787
all 31788
imp 31789 89
imp 754 31790
imp 31791 89
imp 31792 89
imp 745 31793
imp 31794 89
imp 31795 89
imp 15784 31796
imp 31797 89
imp 31798 89
imp 735 31799
imp 31800 89
imp 31677 31801
imp 31665 31802
imp 31653 31803
imp 2121 31804
all 31805
all 31806
all 31807
all 31808
imp 16778 869
imp 31810 89
imp 31811 89
imp 817 31812
imp 31813 89
imp 31814 89
imp 801 31815
imp 31816 89
imp 31817 89
imp 16751 31818
imp 31819 89
imp 31820 89
imp 765 31821
imp 31822 89
imp 31823 89
imp 761 31824
imp 31825 89
imp 31826 89
all 31827
imp 31828 89
imp 31829 89
all 31830
imp 31831 89
imp 31832 89
all 31833
imp 31834 89
imp 756 31835
imp 755 31836
all 31837
all 31838
imp 31839 89
imp 754 31840
imp 31841 89
imp 31842 89
imp 745 31843
imp 31844 89
imp 31845 89
imp 15784 31846
imp 31847 89
imp 31848 89
imp 735 31849
imp 31850 89
imp 2348 31851
imp 2336 31852
imp 16724 31853
imp 2312 31854
all 31855
all 31856
all 31857
all 31858
imp 16885 1541
imp 2365 31860
all 31861
all 31862
imp 2365 16404
all 31864
all 31865
imp 2365 16408
all 31867
all 31868
imp 15157 2424
imp 2409 31870
all 31871
all 31872
imp 2471 17247
all 31874
all 31875
all 31876
all 31877
imp 2466 31878
imp 2447 31879
imp 31873 31880
imp 31869 31881
imp 31866 31882
imp 31863 31883
imp 31859 31884
imp 31809 31885
all 31886
all 31887
all 31888
all 31889
all 31890
all 31891
all 31892
all 31893
all 31894
all 31895
all 31896
* 561 15781
s 31898
= 665 31899
imp 31900 89
all 31901
imp 31902 89
* 1 31899
+ 31904 112
= 16107 31905
imp 31906 89
all 31907
imp 31908 89
imp 31909 89
imp 31903 31910
imp 31911 89
= 169 31347
imp 31913 89
all 31914
imp 31915 89
+ 31352 17
= 15463 31917
imp 31918 89
all 31919
imp 31920 89
imp 31921 89
imp 31916 31922
imp 31923 89
= 7 30787
imp 31925 89
all 31926
imp 31927 89
+ 30792 5
= 14951 31929
imp 31930 89
all 31931
imp 31932 89
imp 31933 89
imp 31928 31934
imp 31935 89
* 168 17063
s 31937
= 767 31938
imp 31939 89
all 31940
imp 31941 89
* 1 31938
+ 31943 690
= 17253 31944
imp 31945 89
all 31946
imp 31947 89
imp 31948 89
imp 31942 31949
imp 31950 89
= 562 31386
imp 31952 89
all 31953
imp 31954 89
+ 31391 127
= 16857 31956
imp 31957 89
all 31958
imp 31959 89
imp 31960 89
imp 31955 31961
imp 31962 89
= 665 30826
imp 31964 89
all 31965
imp 31966 89
+ 30831 112
= 16375 31968
imp 31969 89
all 31970
imp 31971 89
imp 31972 89
imp 31967 31973
imp 31974 89
* 6 17063
s 31976
= 818 31977
imp 31978 89
all 31979
imp 31980 89
* 1 31977
+ 31982 364
= 17253 31983
imp 31984 89
all 31985
imp 31986 89
imp 31987 89
imp 31981 31988
imp 31989 89
= 665 31425
imp 31991 89
all 31992
imp 31993 89
+ 31430 112
= 16857 31995
imp 31996 89
all 31997
imp 31998 89
imp 31999 89
imp 31994 32000
imp 32001 89
= 850 30865
imp 32003 89
all 32004
imp 32005 89
+ 30870 512
= 16375 32007
imp 32008 89
all 32009
imp 32010 89
imp 32011 89
imp 32006 32012
imp 32013 89
imp 32014 89
imp 32002 32015
imp 32016 89
imp 32017 89
imp 31990 32018
imp 32019 89
imp 32020 89
imp 31975 32021
imp 32022 89
imp 32023 89
imp 31963 32024
imp 32025 89
imp 32026 89
imp 31951 32027
imp 32028 89
imp 32029 89
imp 765 32030
imp 32031 89
imp 32032 89
imp 761 32033
imp 32034 89
imp 32035 89
all 32036
imp 32037 89
imp 32038 89
all 32039
imp 32040 89
imp 32041 89
all 32042
imp 32043 89
imp 756 32044
imp 755 32045
all 32046
all 32047
imp 32048 89
imp 754 32049
imp 32050 89
imp 32051 89
imp 745 32052
imp 32053 89
imp 32054 89
imp 16110 32055
imp 32056 89
imp 32057 89
imp 735 32058
imp 32059 89
imp 31936 32060
imp 31924 32061
imp 31912 32062
imp 2121 32063
all 32064
all 32065
all 32066
all 32067
= 13604 2317
imp 32069 89
all 32070
imp 32071 89
imp 32072 89
imp 2316 32073
imp 32074 89
= 15781 777
imp 32076 89
all 32077
imp 32078 89
imp 32079 89
imp 774 32080
imp 32081 89
= 15781 826
imp 32083 89
all 32084
imp 32085 89
imp 32086 89
imp 824 32087
imp 32088 89
imp 32089 869
imp 32090 89
imp 32091 89
imp 817 32092
imp 32093 89
imp 32094 89
imp 801 32095
imp 32096 89
imp 32097 89
imp 32082 32098
imp 32099 89
imp 32100 89
imp 765 32101
imp 32102 89
imp 32103 89
imp 761 32104
imp 32105 89
imp 32106 89
all 32107
imp 32108 89
imp 32109 89
all 32110
imp 32111 89
imp 32112 89
all 32113
imp 32114 89
imp 756 32115
imp 755 32116
all 32117
all 32118
imp 32119 89
imp 754 32120
imp 32121 89
imp 32122 89
imp 745 32123
imp 32124 89
imp 32125 89
imp 16110 32126
imp 32127 89
imp 32128 89
imp 735 32129
imp 32130 89
imp 2348 32131
imp 2336 32132
imp 32075 32133
imp 2312 32134
all 32135
all 32136
all 32137
all 32138
imp 17091 1541
imp 2365 32140
all 32141
all 32142
imp 2365 16652
all 32144
all 32145
imp 2365 16656
all 32147
all 32148
= 2174 1004
imp 32150 89
all 32151
imp 32152 89
imp 32153 89
imp 1001 32154
imp 32155 89
imp 32156 2424
imp 2409 32157
all 32158
all 32159
imp 2471 17400
all 32161
all 32162
all 32163
all 32164
imp 2466 32165
imp 2447 32166
imp 32160 32167
imp 32149 32168
imp 32146 32169
imp 32143 32170
imp 32139 32171
imp 32068 32172
all 32173
all 32174
all 32175
all 32176
all 32177
all 32178
all 32179
all 32180
all 32181
all 32182
all 32183
all 32184
* 561 16107
s 32186
= 665 32187
imp 32188 89
all 32189
imp 32190 89
* 1 32187
+ 32192 112
= 16375 32193
imp 32194 89
all 32195
imp 32196 89
imp 32197 89
imp 32191 32198
imp 32199 89
= 169 31640
imp 32201 89
all 32202
imp 32203 89
+ 31645 17
= 15781 32205
imp 32206 89
all 32207
imp 32208 89
imp 32209 89
imp 32204 32210
imp 32211 89
= 7 31083
imp 32213 89
all 32214
imp 32215 89
+ 31088 5
= 15129 32217
imp 32218 89
all 32219
imp 32220 89
imp 32221 89
imp 32216 32222
imp 32223 89
* 168 17253
s 32225
= 767 32226
imp 32227 89
all 32228
imp 32229 89
* 1 32226
+ 32231 690
= 17406 32232
imp 32233 89
all 32234
imp 32235 89
imp 32236 89
imp 32230 32237
imp 32238 89
= 562 31679
imp 32240 89
all 32241
imp 32242 89
+ 31684 127
= 17063 32244
imp 32245 89
all 32246
imp 32247 89
imp 32248 89
imp 32243 32249
imp 32250 89
= 665 31122
imp 32252 89
all 32253
imp 32254 89
+ 31127 112
= 16623 32256
imp 32257 89
all 32258
imp 32259 89
imp 32260 89
imp 32255 32261
imp 32262 89
* 6 17253
s 32264
= 818 32265
imp 32266 89
all 32267
imp 32268 89
* 1 32265
+ 32270 364
= 17406 32271
imp 32272 89
all 32273
imp 32274 89
imp 32275 89
imp 32269 32276
imp 32277 89
= 665 31718
imp 32279 89
all 32280
imp 32281 89
+ 31723 112
= 17063 32283
imp 32284 89
all 32285
imp 32286 89
imp 32287 89
imp 32282 32288
imp 32289 89
= 850 31161
imp 32291 89
all 32292
imp 32293 89
+ 31166 512
= 16623 32295
imp 32296 89
all 32297
imp 32298 89
imp 32299 89
imp 32294 32300
imp 32301 89
imp 32302 89
imp 32290 32303
imp 32304 89
imp 32305 89
imp 32278 32306
imp 32307 89
imp 32308 89
imp 32263 32309
imp 32310 89
imp 32311 89
imp 32251 32312
imp 32313 89
imp 32314 89
imp 32239 32315
imp 32316 89
imp 32317 89
imp 765 32318
imp 32319 89
imp 32320 89
imp 761 32321
imp 32322 89
imp 32323 89
all 32324
imp 32325 89
imp 32326 89
all 32327
imp 32328 89
imp 32329 89
all 32330
imp 32331 89
imp 756 32332
imp 755 32333
all 32334
all 32335
imp 32336 89
imp 754 32337
imp 32338 89
imp 32339 89
imp 745 32340
imp 32341 89
imp 32342 89
imp 16378 32343
imp 32344 89
imp 32345 89
imp 735 32346
imp 32347 89
imp 32224 32348
imp 32212 32349
imp 32200 32350
imp 2121 32351
all 32352
all 32353
all 32354
all 32355
imp 2312 17478
all 32357
all 32358
all 32359
all 32360
imp 17281 1541
imp 2365 32362
all 32363
all 32364
imp 2365 16886
all 32366
all 32367
imp 2365 16890
all 32369
all 32370
imp 2471 17491
all 32372
all 32373
all 32374
all 32375
imp 2466 32376
imp 2447 32377
imp 2428 32378
imp 32371 32379
imp 32368 32380
imp 32365 32381
imp 32361 32382
imp 32356 32383
all 32384
all 32385
all 32386
all 32387
all 32388
all 32389
all 32390
all 32391
all 32392
all 32393
all 32394
all 32395
all 32396
* 561 16375
s 32398
= 665 32399
imp 32400 89
all 32401
imp 32402 89
* 1 32399
+ 32404 112
= 16623 32405
imp 32406 89
all 32407
imp 32408 89
imp 32409 89
imp 32403 32410
imp 32411 89
= 169 31899
imp 32413 89
all 32414
imp 32415 89
+ 31904 17
= 16107 32417
imp 32418 89
all 32419
imp 32420 89
imp 32421 89
imp 32416 32422
imp 32423 89
= 15463 2156
imp 32425 89
all 32426
imp 32427 89
imp 32428 89
imp 2155 32429
imp 32430 89
* 168 17406
s 32432
= 767 32433
imp 32434 89
all 32435
imp 32436 89
* 1 32433
+ 32438 690
= 17497 32439
imp 32440 89
all 32441
imp 32442 89
imp 32443 89
imp 32437 32444
imp 32445 89
= 562 31938
imp 32447 89
all 32448
imp 32449 89
+ 31943 127
= 17253 32451
imp 32452 89
all 32453
imp 32454 89
imp 32455 89
imp 32450 32456
imp 32457 89
= 16857 2205
imp 32459 89
all 32460
imp 32461 89
imp 32462 89
imp 2204 32463
imp 32464 89
* 6 17406
s 32466
= 818 32467
imp 32468 89
all 32469
imp 32470 89
* 1 32467
+ 32472 364
= 17497 32473
imp 32474 89
all 32475
imp 32476 89
imp 32477 89
imp 32471 32478
imp 32479 89
= 665 31977
imp 32481 89
all 32482
imp 32483 89
+ 31982 112
= 17253 32485
imp 32486 89
all 32487
imp 32488 89
imp 32489 89
imp 32484 32490
imp 32491 89
= 16857 2247
imp 32493 89
all 32494
imp 32495 89
imp 32496 89
imp 2246 32497
imp 32498 89
imp 32499 89
imp 32492 32500
imp 32501 89
imp 32502 89
imp 32480 32503
imp 32504 89
imp 32505 89
imp 32465 32506
imp 32507 89
imp 32508 89
imp 32458 32509
imp 32510 89
imp 32511 89
imp 32446 32512
imp 32513 89
imp 32514 89
imp 765 32515
imp 32516 89
imp 32517 89
imp 761 32518
imp 32519 89
imp 32520 89
all 32521
imp 32522 89
imp 32523 89
all 32524
imp 32525 89
imp 32526 89
all 32527
imp 32528 89
imp 756 32529
imp 755 32530
all 32531
all 32532
imp 32533 89
imp 754 32534
imp 32535 89
imp 32536 89
imp 745 32537
imp 32538 89
imp 32539 89
imp 16626 32540
imp 32541 89
imp 32542 89
imp 735 32543
imp 32544 89
imp 32431 32545
imp 32424 32546
imp 32412 32547
imp 2121 32548
all 32549
all 32550
all 32551
all 32552
imp 16626 906
imp 32554 89
imp 32555 89
imp 735 32556
imp 32557 89
imp 2348 32558
imp 2336 32559
imp 2324 32560
imp 2312 32561
all 32562
all 32563
all 32564
all 32565
= 7 17161
imp 32567 89
all 32568
imp 32569 89
+ 17166 5
= 16107 32571
imp 32572 89
all 32573
imp 32574 89
imp 32575 89
imp 32570 32576
imp 32577 89
imp 32578 1541
imp 2365 32579
all 32580
all 32581
imp 2365 17092
all 32583
all 32584
= 14951 966
imp 32586 89
all 32587
imp 32588 89
imp 32589 89
imp 964 32590
imp 32591 89
imp 32592 2401
imp 2365 32593
all 32594
all 32595
imp 2471 20867
all 32597
all 32598
all 32599
all 32600
imp 2466 32601
imp 2447 32602
imp 2428 32603
imp 32596 32604
imp 32585 32605
imp 32582 32606
imp 32566 32607
imp 32553 32608
all 32609
all 32610
all 32611
all 32612
all 32613
all 32614
all 32615
all 32616
all 32617
all 32618
all 32619
all 32620
all 32621
all 32622
* 561 16623
s 32624
= 665 32625
imp 32626 89
all 32627
imp 32628 89
* 1 32625
+ 32630 112
= 16857 32631
imp 32632 89
all 32633
imp 32634 89
imp 32635 89
imp 32629 32636
imp 32637 89
= 169 32187
imp 32639 89
all 32640
imp 32641 89
+ 32192 17
= 16375 32643
imp 32644 89
all 32645
imp 32646 89
imp 32647 89
imp 32642 32648
imp 32649 89
* 168 17497
s 32651
= 767 32652
imp 32653 89
all 32654
imp 32655 89
* 1 32652
+ 32657 690
= 19564 32658
imp 32659 89
all 32660
imp 32661 89
imp 32662 89
imp 32656 32663
imp 32664 89
= 562 32226
imp 32666 89
all 32667
imp 32668 89
+ 32231 127
= 17406 32670
imp 32671 89
all 32672
imp 32673 89
imp 32674 89
imp 32669 32675
imp 32676 89
* 6 17497
s 32678
= 818 32679
imp 32680 89
all 32681
imp 32682 89
* 1 32679
+ 32684 364
= 19564 32685
imp 32686 89
all 32687
imp 32688 89
imp 32689 89
imp 32683 32690
imp 32691 89
= 665 32265
imp 32693 89
all 32694
imp 32695 89
+ 32270 112
= 17406 32697
imp 32698 89
all 32699
imp 32700 89
imp 32701 89
imp 32696 32702
imp 32703 89
imp 32704 2255
imp 32705 89
imp 32706 89
imp 32692 32707
imp 32708 89
imp 32709 89
imp 2212 32710
imp 32711 89
imp 32712 89
imp 32677 32713
imp 32714 89
imp 32715 89
imp 32665 32716
imp 32717 89
imp 32718 89
imp 765 32719
imp 32720 89
imp 32721 89
imp 761 32722
imp 32723 89
imp 32724 89
all 32725
imp 32726 89
imp 32727 89
all 32728
imp 32729 89
imp 32730 89
all 32731
imp 32732 89
imp 756 32733
imp 755 32734
all 32735
all 32736
imp 32737 89
imp 754 32738
imp 32739 89
imp 32740 89
imp 745 32741
imp 32742 89
imp 32743 89
imp 16860 32744
imp 32745 89
imp 32746 89
imp 735 32747
imp 32748 89
imp 2163 32749
imp 32650 32750
imp 32638 32751
imp 2121 32752
all 32753
all 32754
all 32755
all 32756
imp 16860 906
imp 32758 89
imp 32759 89
imp 735 32760
imp 32761 89
imp 2348 32762
imp 2336 32763
imp 2324 32764
imp 2312 32765
all 32766
all 32767
all 32768
all 32769
= 7 30826
imp 32771 89
all 32772
imp 32773 89
+ 30831 5
= 16375 32775
imp 32776 89
all 32777
imp 32778 89
imp 32779 89
imp 32774 32780
imp 32781 89
imp 32782 1541
imp 2365 32783
all 32784
all 32785
imp 2365 17282
all 32787
all 32788
imp 2471 20956
all 32790
all 32791
all 32792
all 32793
imp 2466 32794
imp 2447 32795
imp 2428 32796
imp 2405 32797
imp 32789 32798
imp 32786 32799
imp 32770 32800
imp 32757 32801
all 32802
all 32803
all 32804
all 32805
all 32806
all 32807
all 32808
all 32809
all 32810
all 32811
all 32812
all 32813
all 32814
all 32815
all 32816
* 561 16857
s 32818
= 665 32819
imp 32820 89
all 32821
imp 32822 89
* 1 32819
+ 32824 112
= 17063 32825
imp 32826 89
all 32827
imp 32828 89
imp 32829 89
imp 32823 32830
imp 32831 89
= 16623 2144
imp 32833 89
all 32834
imp 32835 89
imp 32836 89
imp 2142 32837
imp 32838 89
* 168 19564
s 32840
= 767 32841
imp 32842 89
all 32843
imp 32844 89
* 1 32841
+ 32846 690
= 19624 32847
imp 32848 89
all 32849
imp 32850 89
imp 32851 89
imp 32845 32852
imp 32853 89
= 17497 2193
imp 32855 89
all 32856
imp 32857 89
imp 32858 89
imp 2190 32859
imp 32860 89
* 6 19564
s 32862
= 818 32863
imp 32864 89
all 32865
imp 32866 89
* 1 32863
+ 32868 364
= 19624 32869
imp 32870 89
all 32871
imp 32872 89
imp 32873 89
imp 32867 32874
imp 32875 89
= 17497 2235
imp 32877 89
all 32878
imp 32879 89
imp 32880 89
imp 2233 32881
imp 32882 89
imp 32883 2255
imp 32884 89
imp 32885 89
imp 32876 32886
imp 32887 89
imp 32888 89
imp 2212 32889
imp 32890 89
imp 32891 89
imp 32861 32892
imp 32893 89
imp 32894 89
imp 32854 32895
imp 32896 89
imp 32897 89
imp 765 32898
imp 32899 89
imp 32900 89
imp 761 32901
imp 32902 89
imp 32903 89
all 32904
imp 32905 89
imp 32906 89
all 32907
imp 32908 89
imp 32909 89
all 32910
imp 32911 89
imp 756 32912
imp 755 32913
all 32914
all 32915
imp 32916 89
imp 754 32917
imp 32918 89
imp 32919 89
imp 745 32920
imp 32921 89
imp 32922 89
imp 17066 32923
imp 32924 89
imp 32925 89
imp 735 32926
imp 32927 89
imp 2163 32928
imp 32839 32929
imp 32832 32930
imp 2121 32931
all 32932
all 32933
all 32934
all 32935
imp 17066 906
imp 32937 89
imp 32938 89
imp 735 32939
imp 32940 89
imp 2348 32941
imp 2336 32942
imp 2324 32943
imp 2312 32944
all 32945
all 32946
all 32947
all 32948
= 7 31122
imp 32950 89
all 32951
imp 32952 89
+ 31127 5
= 16623 32954
imp 32955 89
all 32956
imp 32957 89
imp 32958 89
imp 32953 32959
imp 32960 89
imp 32961 1541
imp 2365 32962
all 32963
all 32964
= 16107 927
imp 32966 89
all 32967
imp 32968 89
imp 32969 89
imp 925 32970
imp 32971 89
imp 32972 699
imp 2365 32973
all 32974
all 32975
imp 2471 21045
all 32977
all 32978
all 32979
all 32980
imp 2466 32981
imp 2447 32982
imp 2428 32983
imp 2405 32984
imp 32976 32985
imp 32965 32986
imp 32949 32987
imp 32936 32988
all 32989
all 32990
all 32991
all 32992
all 32993
all 32994
all 32995
all 32996
all 32997
all 32998
all 32999
all 33000
all 33001
all 33002
all 33003
all 33004
* 561 17063
s 33006
= 665 33007
imp 33008 89
all 33009
imp 33010 89
* 1 33007
+ 33012 112
= 17253 33013
imp 33014 89
all 33015
imp 33016 89
imp 33017 89
imp 33011 33018
imp 33019 89
* 168 19624
s 33021
= 767 33022
imp 33023 89
all 33024
imp 33025 89
v n47
* 1 33022
+ 33028 690
= 33027 33029
imp 33030 89
all 33031
imp 33032 89
imp 33033 89
imp 33026 33034
imp 33035 89
* 6 19624
s 33037
= 818 33038
imp 33039 89
all 33040
imp 33041 89
* 1 33038
+ 33043 364
= 33027 33044
imp 33045 89
all 33046
imp 33047 89
imp 33048 89
imp 33042 33049
imp 33050 89
imp 33051 2258
imp 33052 89
imp 33053 89
imp 2212 33054
imp 33055 89
imp 33056 89
imp 2200 33057
imp 33058 89
imp 33059 89
imp 33036 33060
imp 33061 89
imp 33062 89
imp 765 33063
imp 33064 89
imp 33065 89
imp 761 33066
imp 33067 89
imp 33068 89
all 33069
imp 33070 89
imp 33071 89
all 33072
imp 33073 89
imp 33074 89
all 33075
imp 33076 89
imp 756 33077
imp 755 33078
all 33079
all 33080
imp 33081 89
imp 754 33082
imp 33083 89
imp 33084 89
imp 745 33085
imp 33086 89
imp 33087 89
imp 17256 33088
imp 33089 89
imp 33090 89
imp 735 33091
imp 33092 89
imp 2163 33093
imp 2151 33094
imp 33020 33095
imp 2121 33096
all 33097
all 33098
all 33099
all 33100
imp 17256 906
imp 33102 89
imp 33103 89
imp 735 33104
imp 33105 89
imp 2348 33106
imp 2336 33107
imp 2324 33108
imp 2312 33109
all 33110
all 33111
all 33112
all 33113
= 7 31386
imp 33115 89
all 33116
imp 33117 89
+ 31391 5
= 16857 33119
imp 33120 89
all 33121
imp 33122 89
imp 33123 89
imp 33118 33124
imp 33125 89
imp 33126 1541
imp 2365 33127
all 33128
all 33129
imp 2471 21134
all 33131
all 33132
all 33133
all 33134
imp 2466 33135
imp 2447 33136
imp 2428 33137
imp 2405 33138
imp 2388 33139
imp 33130 33140
imp 33114 33141
imp 33101 33142
all 33143
all 33144
all 33145
all 33146
all 33147
all 33148
all 33149
all 33150
all 33151
all 33152
all 33153
all 33154
all 33155
all 33156
all 33157
all 33158
all 33159
= 17406 2129
imp 33161 89
all 33162
imp 33163 89
imp 33164 89
imp 2127 33165
imp 33166 89
v n48
= 33168 2176
imp 33169 89
all 33170
imp 33171 89
imp 33172 89
imp 2173 33173
imp 33174 89
= 33168 2220
imp 33176 89
all 33177
imp 33178 89
imp 33179 89
imp 2218 33180
imp 33181 89
imp 33182 2258
imp 33183 89
imp 33184 89
imp 2212 33185
imp 33186 89
imp 33187 89
imp 2200 33188
imp 33189 89
imp 33190 89
imp 33175 33191
imp 33192 89
imp 33193 89
imp 765 33194
imp 33195 89
imp 33196 89
imp 761 33197
imp 33198 89
imp 33199 89
all 33200
imp 33201 89
imp 33202 89
all 33203
imp 33204 89
imp 33205 89
all 33206
imp 33207 89
imp 756 33208
imp 755 33209
all 33210
all 33211
imp 33212 89
imp 754 33213
imp 33214 89
imp 33215 89
imp 745 33216
imp 33217 89
imp 33218 89
imp 17409 33219
imp 33220 89
imp 33221 89
imp 735 33222
imp 33223 89
imp 2163 33224
imp 2151 33225
imp 33167 33226
imp 2121 33227
all 33228
all 33229
all 33230
all 33231
imp 17409 906
imp 33233 89
imp 33234 89
imp 735 33235
imp 33236 89
imp 2348 33237
imp 2336 33238
imp 2324 33239
imp 2312 33240
all 33241
all 33242
all 33243
all 33244
= 17063 2373
imp 33246 89
all 33247
imp 33248 89
imp 33249 89
imp 2371 33250
imp 33251 89
imp 33252 1541
imp 2365 33253
all 33254
all 33255
imp 2471 21223
all 33257
all 33258
all 33259
all 33260
imp 2466 33261
imp 2447 33262
imp 2428 33263
imp 2405 33264
imp 2388 33265
imp 33256 33266
imp 33245 33267
imp 33232 33268
all 33269
all 33270
all 33271
all 33272
all 33273
all 33274
all 33275
all 33276
all 33277
all 33278
all 33279
all 33280
all 33281
all 33282
all 33283
all 33284
all 33285
all 33286
imp 17500 2295
imp 33288 89
imp 33289 89
imp 735 33290
imp 33291 89
imp 2163 33292
imp 2151 33293
imp 2136 33294
imp 2121 33295
all 33296
all 33297
all 33298
all 33299
imp 17500 906
imp 33301 89
imp 33302 89
imp 735 33303
imp 33304 89
imp 2348 33305
imp 2336 33306
imp 2324 33307
imp 2312 33308
all 33309
all 33310
all 33311
all 33312
imp 2471 21312
all 33314
all 33315
all 33316
all 33317
imp 2466 33318
imp 2447 33319
imp 2428 33320
imp 2405 33321
imp 2388 33322
imp 2384 33323
imp 33313 33324
imp 33300 33325
all 33326
all 33327
all 33328
all 33329
all 33330
all 33331
all 33332
all 33333
all 33334
all 33335
all 33336
all 33337
all 33338
all 33339
all 33340
all 33341
all 33342
all 33343
all 33344
spec 2573 785 3885
spec 33345 808 33346
spec 33287 738 33347
spec 33160 958 33348
spec 33005 1002 33349
spec 32817 995 33350
spec 32623 944 33351
spec 32397 937 33352
spec 32185 981 33353
spec 31897 974 33354
spec 31638 1018 33355
spec 31345 757 33356
spec 31081 690 33357
spec 30785 364 33358
spec 30604 127 33359
spec 30402 112 33360
spec 30236 17 33361
spec 30056 5 33362
spec 29977 1 33363
spec 29862 519 33364
spec 29801 512 33365
mp 29639 33366 3885
mp 29630 33367 3885
mp 2621 33368 3885
mp 2625 33369 3885
mp 2629 33370 3885
mp 2650 33371 3885
mp 2669 33372 3885
mp 2688 33373 3885
mp 2613 3885 33374
mp 2621 3885 3885
mp 2625 3885 3885
mp 2629 3885 3885
mp 2650 3885 3885
mp 2669 3885 3885
mp 2688 33380 3885
intro 33381
mp 2691 33379 33382
intro 33383
mp 2694 33378 33384
intro 33385
mp 2697 33377 33386
intro 33387
mp 2700 33376 33388
intro 33389
mp 2703 33375 33390
intro 33391
mp 2706 29621 33392
intro 33393
mp 29619 29620 33394
intro 33395
mp 29497 29498 33396
intro 33397
mp 29430 29431 33398
intro 33399
mp 29326 29327 33400
intro 33401
mp 29263 29264 33402
intro 33403
intro 33404
mp 2688 3885 3885
intro 33406
intro 33407
mp 28897 3885 33408
intro 33409
dne 33410
mp 2688 33405 33411
intro 33412
intro 33378
intro 33414
mp 28897 3885 33415
intro 33416
dne 33417
mp 2629 33413 33418
intro 33419
mp 28898 33420 3885
mp 29192 3885 33421
intro 33422
gen 33423
mp 28900 3885 33424
intro 33425
dne 33426
mp 29074 3885 33427
intro 33428
gen 33429
mp 28903 28948 33430
intro 33431
dne 33432
intro 33433
mp 28581 3885 3885
intro 33435
intro 33436
mp 28583 3885 33437
intro 33438
dne 33439
mp 28581 33434 33440
intro 33441
mp 28577 3885 3885
intro 33443
intro 33444
mp 28583 3885 33445
intro 33446
dne 33447
mp 28577 33442 33448
intro 33449
mp 28584 33450 3885
mp 28896 3885 33451
intro 33452
gen 33453
mp 28586 3885 33454
intro 33455
dne 33456
mp 28770 3885 33457
intro 33458
gen 33459
mp 28589 28644 33460
intro 33461
dne 33462
intro 33463
mp 28184 3885 3885
intro 33465
intro 33466
mp 28186 3885 33467
intro 33468
dne 33469
mp 28184 33464 33470
intro 33471
mp 28163 3885 3885
intro 33473
intro 33474
mp 28186 3885 33475
intro 33476
dne 33477
mp 28163 33472 33478
intro 33479
mp 28187 33480 3885
mp 28574 3885 33481
intro 33482
gen 33483
mp 28189 3885 33484
intro 33485
dne 33486
mp 28454 3885 33487
intro 33488
gen 33489
mp 28192 28328 33490
intro 33491
dne 33492
intro 33493
intro 33494
gen 33495
gen 33496
gen 33497
gen 33498
gen 33499
gen 33500
gen 33501
gen 33502
gen 33503
gen 33504
gen 33505
gen 33506
gen 33507
gen 33508
gen 33509
mp 2741 28160 33510
intro 33511
imp 2121 89
= 9098 127
imp 33514 89
all 33515
imp 9095 89
= 8 364
imp 33518 89
all 33519
imp 33520 89
imp 33517 33521
spec 2102 112 3885
spec 33522 364 33523
mp 33513 33524 3885
imp 11334 12290
= 5 1260
imp 733 33527
imp 11701 33528
= 112 742
imp 733 737
imp 33530 33531
= 747 127
imp 33533 89
all 33534
imp 33535 89
imp 733 11700
imp 33536 33537
= 364 6
= 127 193
= 7 1018
imp 33541 89
all 33542
imp 33543 89
= 1969 960
imp 33545 89
all 33546
imp 33547 89
+ 965 757
= 738 33549
imp 33550 89
all 33551
imp 33552 89
imp 33553 89
imp 33548 33554
imp 33555 89
= 2002 8477
imp 33557 89
all 33558
imp 33559 89
+ 8482 519
= 944 33561
imp 33562 89
all 33563
imp 33564 89
imp 33565 89
imp 33560 33566
imp 33567 89
imp 33568 89
imp 14172 33569
imp 33570 89
imp 33571 89
imp 14160 33572
imp 33573 89
imp 33574 89
imp 14148 33575
imp 33576 89
imp 33577 89
imp 14136 33578
imp 33579 89
imp 33580 89
imp 33556 33581
imp 33582 89
imp 33583 89
imp 33544 33584
imp 33585 89
imp 33586 89
imp 2617 33587
imp 33588 89
imp 33589 89
all 33590
imp 33591 89
imp 33592 89
all 33593
imp 33594 89
imp 33595 89
all 33596
imp 33597 89
imp 33540 33598
imp 33539 33599
all 33600
all 33601
imp 33602 89
imp 33538 33603
imp 33604 89
imp 33605 89
imp 33532 33606
imp 33607 89
imp 33608 89
imp 33529 33609
imp 33610 89
imp 33611 89
imp 33526 33612
imp 33613 89
imp 934 89
all 33615
imp 14304 89
all 33617
imp 33618 89
= 768 318
imp 33620 89
all 33621
imp 33622 89
imp 33623 89
imp 307 33624
imp 33625 89
imp 33626 89
all 33627
imp 33628 89
all 33629
spec 335 738 3885
spec 33630 958 33631
spec 33619 1 33632
imp 11335 12291
= 17 2184
imp 11334 33635
imp 11702 33636
= 127 742
imp 11334 733
imp 33638 33639
= 747 364
imp 33641 89
all 33642
imp 33643 89
imp 11334 736
imp 33644 33645
= 512 6
= 364 193
= 7 974
imp 33649 89
all 33650
imp 33651 89
= 3170 803
imp 33653 89
all 33654
imp 33655 89
+ 809 1018
= 808 33657
imp 33658 89
all 33659
imp 33660 89
imp 33661 89
imp 33656 33662
imp 33663 89
= 767 1102
imp 33665 89
all 33666
imp 33667 89
+ 1107 690
= 995 33669
imp 33670 89
all 33671
imp 33672 89
imp 33673 89
imp 33668 33674
imp 33675 89
imp 33676 89
imp 1715 33677
imp 33678 89
imp 33679 89
imp 1703 33680
imp 33681 89
imp 33682 89
imp 1691 33683
imp 33684 89
imp 33685 89
imp 1679 33686
imp 33687 89
imp 33688 89
imp 33664 33689
imp 33690 89
imp 33691 89
imp 33652 33692
imp 33693 89
imp 33694 89
imp 28350 33695
imp 33696 89
imp 33697 89
all 33698
imp 33699 89
imp 33700 89
all 33701
imp 33702 89
imp 33703 89
all 33704
imp 33705 89
imp 33648 33706
imp 33647 33707
all 33708
all 33709
imp 33710 89
imp 33646 33711
imp 33712 89
imp 33713 89
imp 33640 33714
imp 33715 89
imp 33716 89
imp 33637 33717
imp 33718 89
imp 33719 89
imp 33634 33720
imp 33721 89
* 283 738
s 33723
= 7 33724
imp 33725 89
all 33726
imp 33727 89
* 1 33724
+ 33729 5
= 808 33730
imp 33731 89
all 33732
imp 33733 89
imp 33734 89
imp 33728 33735
imp 33736 89
imp 33737 89
all 33738
imp 33616 89
= 792 318
imp 33741 89
all 33742
imp 33743 89
imp 33744 89
imp 307 33745
imp 33746 89
imp 33747 89
all 33748
imp 33749 89
all 33750
spec 335 958 3885
spec 33751 1002 33752
spec 33740 5 33753
imp 11336 12292
= 112 2191
imp 11335 33756
imp 11703 33757
= 364 742
imp 11335 11334
imp 33759 33760
= 747 512
imp 33762 89
all 33763
imp 33764 89
imp 11335 11701
imp 33765 33766
= 519 6
= 512 193
= 7 981
imp 33770 89
all 33771
imp 33772 89
= 3157 921
imp 33774 89
all 33775
imp 33776 89
+ 926 974
= 785 33778
imp 33779 89
all 33780
imp 33781 89
imp 33782 89
imp 33777 33783
imp 33784 89
= 1969 8139
imp 33786 89
all 33787
imp 33788 89
+ 8144 757
= 1002 33790
imp 33791 89
all 33792
imp 33793 89
imp 33794 89
imp 33789 33795
imp 33796 89
imp 33797 89
imp 8973 33798
imp 33799 89
imp 33800 89
imp 8961 33801
imp 33802 89
imp 33803 89
imp 8949 33804
imp 33805 89
imp 33806 89
imp 8937 33807
imp 33808 89
imp 33809 89
imp 33785 33810
imp 33811 89
imp 33812 89
imp 33773 33813
imp 33814 89
imp 33815 89
imp 20661 33816
imp 33817 89
imp 33818 89
all 33819
imp 33820 89
imp 33821 89
all 33822
imp 33823 89
imp 33824 89
all 33825
imp 33826 89
imp 33769 33827
imp 33768 33828
all 33829
all 33830
imp 33831 89
imp 33767 33832
imp 33833 89
imp 33834 89
imp 33761 33835
imp 33836 89
imp 33837 89
imp 33758 33838
imp 33839 89
imp 33840 89
imp 33755 33841
imp 33842 89
imp 14477 89
all 33844
imp 15003 89
all 33846
imp 33847 89
= 785 318
imp 33849 89
all 33850
imp 33851 89
imp 33852 89
imp 307 33853
imp 33854 89
imp 33855 89
all 33856
imp 33857 89
all 33858
spec 335 1002 3885
spec 33859 995 33860
spec 33848 17 33861
imp 11337 12293
= 127 2167
imp 11336 33864
imp 11704 33865
= 512 742
imp 11336 11335
imp 33867 33868
= 747 519
imp 33870 89
all 33871
imp 33872 89
imp 11336 11702
imp 33873 33874
= 690 6
= 519 193
= 7 937
imp 33878 89
all 33879
imp 33880 89
= 3219 787
imp 33882 89
all 33883
imp 33884 89
+ 793 981
= 792 33886
imp 33887 89
all 33888
imp 33889 89
imp 33890 89
imp 33885 33891
imp 33892 89
= 3170 1087
imp 33894 89
all 33895
imp 33896 89
+ 1092 1018
= 958 33898
imp 33899 89
all 33900
imp 33901 89
imp 33902 89
imp 33897 33903
imp 33904 89
imp 33905 89
imp 1449 33906
imp 33907 89
imp 33908 89
imp 1437 33909
imp 33910 89
imp 33911 89
imp 1425 33912
imp 33913 89
imp 33914 89
imp 1413 33915
imp 33916 89
imp 33917 89
imp 33893 33918
imp 33919 89
imp 33920 89
imp 33881 33921
imp 33922 89
imp 33923 89
imp 28666 33924
imp 33925 89
imp 33926 89
all 33927
imp 33928 89
imp 33929 89
all 33930
imp 33931 89
imp 33932 89
all 33933
imp 33934 89
imp 33877 33935
imp 33876 33936
all 33937
all 33938
imp 33939 89
imp 33875 33940
imp 33941 89
imp 33942 89
imp 33869 33943
imp 33944 89
imp 33945 89
imp 33866 33946
imp 33947 89
imp 33948 89
imp 33863 33949
imp 33950 89
= 2002 2138
imp 33952 89
all 33953
imp 33954 89
+ 2143 519
= 768 33956
imp 33957 89
all 33958
imp 33959 89
imp 33960 89
imp 33955 33961
imp 33962 89
= 850 1206
imp 33964 89
all 33965
imp 33966 89
+ 1211 512
= 785 33968
imp 33969 89
all 33970
imp 33971 89
imp 33972 89
imp 33967 33973
imp 33974 89
= 818 1221
imp 33976 89
all 33977
imp 33978 89
+ 1226 364
= 738 33980
imp 33981 89
all 33982
imp 33983 89
imp 33984 89
imp 33979 33985
imp 33986 89
imp 11338 12294
= 364 2174
imp 11337 33989
imp 11705 33990
= 519 742
imp 11337 11336
imp 33992 33993
= 747 690
imp 33995 89
all 33996
imp 33997 89
imp 11337 11703
imp 33998 33999
= 757 6
= 690 193
= 4057 2367
imp 34003 89
all 34004
imp 34005 89
+ 2372 937
= 768 34007
imp 34008 89
all 34009
imp 34010 89
imp 34011 89
imp 34006 34012
imp 34013 89
= 3157 8643
imp 34015 89
all 34016
imp 34017 89
+ 8648 974
= 738 34019
imp 34020 89
all 34021
imp 34022 89
imp 34023 89
imp 34018 34024
imp 34025 89
imp 34026 89
imp 8641 34027
imp 34028 89
imp 34029 89
imp 8626 34030
imp 34031 89
imp 34032 89
imp 8614 34033
imp 34034 89
imp 34035 89
imp 8602 34036
imp 34037 89
imp 34038 89
imp 34014 34039
imp 34040 89
imp 34041 89
imp 6967 34042
imp 34043 89
imp 34044 89
imp 683 34045
imp 34046 89
imp 34047 89
all 34048
imp 34049 89
imp 34050 89
all 34051
imp 34052 89
imp 34053 89
all 34054
imp 34055 89
imp 34002 34056
imp 34001 34057
all 34058
all 34059
imp 34060 89
imp 34000 34061
imp 34062 89
imp 34063 89
imp 33994 34064
imp 34065 89
imp 34066 89
imp 33991 34067
imp 34068 89
imp 34069 89
imp 33988 34070
imp 34071 89
+ 757 112
* 20293 937
s 34074
= 7 34075
imp 34076 89
all 34077
imp 34078 89
* 1 34075
+ 34080 5
= 944 34081
imp 34082 89
all 34083
imp 34084 89
imp 34085 89
imp 34079 34086
imp 34087 89
imp 934 34088
imp 28350 34089
all 34090
all 34091
* 20293 995
s 34093
= 7 34094
imp 34095 89
all 34096
imp 34097 89
* 1 34094
+ 34099 5
= 1002 34100
imp 34101 89
all 34102
imp 34103 89
imp 34104 89
imp 34098 34105
imp 34106 89
imp 2380 34107
imp 28350 34108
all 34109
all 34110
* 20293 958
s 34112
= 7 34113
imp 34114 89
all 34115
imp 34116 89
* 1 34113
+ 34118 5
= 738 34119
imp 34120 89
all 34121
imp 34122 89
imp 34123 89
imp 34117 34124
imp 34125 89
imp 13823 34126
imp 28350 34127
all 34128
all 34129
= 128 757
imp 34131 89
all 34132
imp 34133 89
= 3219 2186
imp 34135 89
all 34136
imp 34137 89
+ 2192 981
= 2191 34139
imp 34140 89
all 34141
imp 34142 89
imp 34143 89
imp 34138 34144
imp 34145 89
= 3170 820
imp 34147 89
all 34148
imp 34149 89
+ 825 1018
= 775 34151
imp 34152 89
all 34153
imp 34154 89
imp 34155 89
imp 34150 34156
imp 34157 89
imp 34158 89
imp 14537 34159
imp 34160 89
imp 34161 89
imp 14525 34162
imp 34163 89
imp 34164 89
imp 14513 34165
imp 34166 89
imp 34167 89
imp 14501 34168
imp 34169 89
imp 34170 89
imp 34146 34171
imp 34172 89
imp 34173 89
imp 765 34174
imp 34175 89
imp 34176 89
imp 761 34177
imp 34178 89
imp 34179 89
all 34180
imp 34181 89
imp 34182 89
all 34183
imp 34184 89
imp 34185 89
all 34186
imp 34187 89
imp 33877 34188
imp 33876 34189
all 34190
all 34191
imp 34192 89
imp 33875 34193
imp 34194 89
imp 34195 89
imp 33869 34196
imp 34197 89
imp 34198 89
imp 33866 34199
imp 34200 89
imp 34201 89
imp 33863 34202
imp 34203 89
= 1 849
imp 11338 34205
imp 11337 13421
imp 11705 34207
imp 11337 191
imp 33992 34209
imp 11337 752
imp 33998 34211
= 4057 14745
imp 34213 89
all 34214
imp 34215 89
+ 14750 937
= 2167 34217
imp 34218 89
all 34219
imp 34220 89
imp 34221 89
imp 34216 34222
imp 34223 89
imp 34224 14834
imp 34225 89
imp 34226 89
imp 33544 34227
imp 34228 89
imp 34229 89
imp 2617 34230
imp 34231 89
imp 34232 89
all 34233
imp 34234 89
imp 34235 89
all 34236
imp 34237 89
imp 34238 89
all 34239
imp 34240 89
imp 34002 34241
imp 34001 34242
all 34243
all 34244
imp 34245 89
imp 34212 34246
imp 34247 89
imp 34248 89
imp 34210 34249
imp 34250 89
imp 34251 89
imp 34208 34252
imp 34253 89
imp 34254 89
imp 34206 34255
imp 34256 89
= 9058 1018
imp 34258 89
all 34259
imp 34260 89
* 28677 738
s 34262
= 7 34263
imp 34264 89
all 34265
imp 34266 89
* 1 34263
+ 34268 5
= 808 34269
imp 34270 89
all 34271
imp 34272 89
imp 34273 89
imp 34267 34274
imp 34275 89
imp 14272 34276
imp 20661 34277
all 34278
all 34279
* 28677 1002
s 34281
= 7 34282
imp 34283 89
all 34284
imp 34285 89
* 1 34282
+ 34287 5
= 958 34288
imp 34289 89
all 34290
imp 34291 89
imp 34292 89
imp 34286 34293
imp 34294 89
imp 14288 34295
imp 20661 34296
all 34297
all 34298
* 28677 944
s 34300
= 7 34301
imp 34302 89
all 34303
imp 34304 89
* 1 34301
+ 34306 5
= 995 34307
imp 34308 89
all 34309
imp 34310 89
imp 34311 89
imp 34305 34312
imp 34313 89
imp 14304 34314
imp 20661 34315
all 34316
all 34317
+ 1002 1018
= 169 34319
imp 34320 89
all 34321
imp 34322 89
= 7 34319
imp 34324 89
all 34325
imp 34326 89
imp 34014 8669
imp 34328 89
imp 34329 89
imp 34327 34330
imp 34331 89
imp 34332 89
imp 34323 34333
imp 34334 89
imp 34335 89
all 34336
imp 34337 89
imp 34338 89
all 34339
imp 34340 89
imp 34341 89
all 34342
imp 34343 89
imp 34002 34344
imp 34001 34345
all 34346
all 34347
imp 34348 89
imp 34212 34349
imp 34350 89
imp 34351 89
imp 34210 34352
imp 34353 89
imp 34354 89
imp 34208 34355
imp 34356 89
imp 34357 89
imp 34206 34358
imp 34359 89
imp 34318 34360
imp 34299 34361
imp 34280 34362
imp 34261 34363
imp 34257 34364
imp 6952 734
imp 6959 13514
= 690 742
imp 34368 744
= 747 757
imp 34370 89
all 34371
imp 34372 89
imp 34373 753
= 1018 6
= 4219 2169
imp 34376 89
all 34377
imp 34378 89
+ 2175 944
= 2174 34380
imp 34381 89
all 34382
imp 34383 89
imp 34384 89
imp 34379 34385
imp 34386 89
imp 34387 2267
imp 34388 89
imp 34389 89
imp 33652 34390
imp 34391 89
imp 34392 89
imp 28350 34393
imp 34394 89
imp 34395 89
all 34396
imp 34397 89
imp 34398 89
all 34399
imp 34400 89
imp 34401 89
all 34402
imp 34403 89
imp 756 34404
imp 34375 34405
all 34406
all 34407
imp 34408 89
imp 34374 34409
imp 34410 89
imp 34411 89
imp 34369 34412
imp 34413 89
imp 34414 89
imp 34367 34415
imp 34416 89
imp 34417 89
imp 34366 34418
imp 34419 89
= 9098 974
imp 34421 89
all 34422
imp 34423 89
* 28803 808
s 34425
= 7 34426
imp 34427 89
all 34428
imp 34429 89
* 1 34426
+ 34431 5
= 785 34432
imp 34433 89
all 34434
imp 34435 89
imp 34436 89
imp 34430 34437
imp 34438 89
imp 14641 34439
imp 28666 34440
all 34441
all 34442
* 28803 958
s 34444
= 7 34445
imp 34446 89
all 34447
imp 34448 89
* 1 34445
+ 34450 5
= 738 34451
imp 34452 89
all 34453
imp 34454 89
imp 34455 89
imp 34449 34456
imp 34457 89
imp 13823 34458
imp 28666 34459
all 34460
all 34461
* 28803 995
s 34463
= 7 34464
imp 34465 89
all 34466
imp 34467 89
* 1 34464
+ 34469 5
= 1002 34470
imp 34471 89
all 34472
imp 34473 89
imp 34474 89
imp 34468 34475
imp 34476 89
imp 2380 34477
imp 28666 34478
all 34479
all 34480
+ 958 974
= 169 34482
imp 34483 89
all 34484
imp 34485 89
= 7 34482
imp 34487 89
all 34488
imp 34489 89
= 4219 770
imp 34491 89
all 34492
imp 34493 89
+ 776 944
= 775 34495
imp 34496 89
all 34497
imp 34498 89
imp 34499 89
imp 34494 34500
imp 34501 89
imp 34502 878
imp 34503 89
imp 34504 89
imp 34490 34505
imp 34506 89
imp 34507 89
imp 34486 34508
imp 34509 89
imp 34510 89
all 34511
imp 34512 89
imp 34513 89
all 34514
imp 34515 89
imp 34516 89
all 34517
imp 34518 89
imp 756 34519
imp 34375 34520
all 34521
all 34522
imp 34523 89
imp 34374 34524
imp 34525 89
imp 34526 89
imp 34369 34527
imp 34528 89
imp 34529 89
imp 34367 34530
imp 34531 89
imp 34532 89
imp 34366 34533
imp 34534 89
imp 34481 34535
imp 34462 34536
imp 34443 34537
imp 34424 34538
imp 34420 34539
all 34540
imp 33773 15350
imp 34542 89
imp 34543 89
imp 20661 34544
imp 34545 89
imp 34546 89
all 34547
imp 34548 89
imp 34549 89
all 34550
imp 34551 89
imp 34552 89
all 34553
imp 34554 89
imp 756 34555
imp 755 34556
all 34557
all 34558
imp 34559 89
imp 754 34560
imp 34561 89
imp 34562 89
imp 745 34563
imp 34564 89
imp 34565 89
imp 13607 34566
imp 34567 89
imp 34568 89
imp 735 34569
imp 34570 89
+ 519 1
= 34572 981
imp 34573 89
all 34574
imp 34575 89
* 28981 785
s 34577
= 7 34578
imp 34579 89
all 34580
imp 34581 89
* 1 34578
+ 34583 5
= 792 34584
imp 34585 89
all 34586
imp 34587 89
imp 34588 89
imp 34582 34589
imp 34590 89
imp 14979 34591
imp 28792 34592
all 34593
all 34594
* 28981 738
s 34596
= 7 34597
imp 34598 89
all 34599
imp 34600 89
* 1 34597
+ 34602 5
= 808 34603
imp 34604 89
all 34605
imp 34606 89
imp 34607 89
imp 34601 34608
imp 34609 89
imp 14272 34610
imp 28792 34611
all 34612
all 34613
* 28981 1002
s 34615
= 7 34616
imp 34617 89
all 34618
imp 34619 89
* 1 34616
+ 34621 5
= 958 34622
imp 34623 89
all 34624
imp 34625 89
imp 34626 89
imp 34620 34627
imp 34628 89
imp 14288 34629
imp 28792 34630
all 34631
all 34632
+ 738 981
= 169 34634
imp 34635 89
all 34636
imp 34637 89
= 7 34634
imp 34639 89
all 34640
imp 34641 89
imp 34642 29708
imp 34643 89
imp 34644 89
imp 34638 34645
imp 34646 89
imp 34647 89
all 34648
imp 34649 89
imp 34650 89
all 34651
imp 34652 89
imp 34653 89
all 34654
imp 34655 89
imp 756 34656
imp 755 34657
all 34658
all 34659
imp 34660 89
imp 754 34661
imp 34662 89
imp 34663 89
imp 745 34664
imp 34665 89
imp 34666 89
imp 13607 34667
imp 34668 89
imp 34669 89
imp 735 34670
imp 34671 89
imp 34633 34672
imp 34614 34673
imp 34595 34674
imp 34576 34675
imp 34571 34676
all 34677
all 34678
= 128 937
imp 34680 89
all 34681
imp 34682 89
* 29099 792
s 34684
= 7 34685
imp 34686 89
all 34687
imp 34688 89
* 1 34685
+ 34690 5
= 768 34691
imp 34692 89
all 34693
imp 34694 89
imp 34695 89
imp 34689 34696
imp 34697 89
imp 15157 34698
imp 28970 34699
all 34700
all 34701
* 29099 808
s 34703
= 7 34704
imp 34705 89
all 34706
imp 34707 89
* 1 34704
+ 34709 5
= 785 34710
imp 34711 89
all 34712
imp 34713 89
imp 34714 89
imp 34708 34715
imp 34716 89
imp 14641 34717
imp 28970 34718
all 34719
all 34720
* 29099 958
s 34722
= 7 34723
imp 34724 89
all 34725
imp 34726 89
* 1 34723
+ 34728 5
= 738 34729
imp 34730 89
all 34731
imp 34732 89
imp 34733 89
imp 34727 34734
imp 34735 89
imp 13823 34736
imp 28970 34737
all 34738
all 34739
+ 808 757
= 169 34741
imp 34742 89
all 34743
imp 34744 89
= 7 34741
imp 34746 89
all 34747
imp 34748 89
imp 34749 1348
imp 34750 89
imp 34751 89
imp 34745 34752
imp 34753 89
imp 34754 89
all 34755
imp 34756 89
imp 34757 89
all 34758
imp 34759 89
imp 34760 89
all 34761
imp 34762 89
imp 756 34763
imp 755 34764
all 34765
all 34766
imp 34767 89
imp 754 34768
imp 34769 89
imp 34770 89
imp 745 34771
imp 34772 89
imp 34773 89
imp 13700 34774
imp 34775 89
imp 34776 89
imp 735 34777
imp 34778 89
imp 34740 34779
imp 34721 34780
imp 34702 34781
imp 34683 34782
imp 30735 34783
all 34784
all 34785
all 34786
imp 14954 16022
imp 34788 89
imp 34789 89
imp 735 34790
imp 34791 89
+ 958 17
s 34793
* 34794 768
s 34795
= 7 34796
imp 34797 89
all 34798
imp 34799 89
* 1 34796
+ 34801 5
= 775 34802
imp 34803 89
all 34804
imp 34805 89
imp 34806 89
imp 34800 34807
imp 34808 89
imp 15491 34809
imp 919 34810
all 34811
all 34812
* 34794 785
s 34814
= 7 34815
imp 34816 89
all 34817
imp 34818 89
* 1 34815
+ 34820 5
= 792 34821
imp 34822 89
all 34823
imp 34824 89
imp 34825 89
imp 34819 34826
imp 34827 89
imp 14979 34828
imp 919 34829
all 34830
all 34831
* 34794 738
s 34833
= 7 34834
imp 34835 89
all 34836
imp 34837 89
* 1 34834
+ 34839 5
= 808 34840
imp 34841 89
all 34842
imp 34843 89
imp 34844 89
imp 34838 34845
imp 34846 89
imp 14272 34847
imp 919 34848
all 34849
all 34850
+ 785 757
= 169 34852
imp 34853 89
all 34854
imp 34855 89
= 7 34852
imp 34857 89
all 34858
imp 34859 89
imp 34860 14038
imp 34861 89
imp 34862 89
imp 34856 34863
imp 34864 89
imp 34865 89
all 34866
imp 34867 89
imp 34868 89
all 34869
imp 34870 89
imp 34871 89
all 34872
imp 34873 89
imp 756 34874
imp 755 34875
all 34876
all 34877
imp 34878 89
imp 754 34879
imp 34880 89
imp 34881 89
imp 745 34882
imp 34883 89
imp 34884 89
imp 14954 34885
imp 34886 89
imp 34887 89
imp 735 34888
imp 34889 89
imp 34851 34890
imp 34832 34891
imp 34813 34892
imp 915 34893
imp 34792 34894
all 34895
all 34896
all 34897
all 34898
imp 15132 16356
imp 34900 89
imp 34901 89
imp 735 34902
imp 34903 89
* 936 775
s 34905
= 7 34906
imp 34907 89
all 34908
imp 34909 89
* 1 34906
+ 34911 5
= 1253 34912
imp 34913 89
all 34914
imp 34915 89
imp 34916 89
imp 34910 34917
imp 34918 89
imp 15809 34919
imp 919 34920
all 34921
all 34922
* 936 792
s 34924
= 7 34925
imp 34926 89
all 34927
imp 34928 89
* 1 34925
+ 34930 5
= 768 34931
imp 34932 89
all 34933
imp 34934 89
imp 34935 89
imp 34929 34936
imp 34937 89
imp 15157 34938
imp 919 34939
all 34940
all 34941
* 936 808
s 34943
= 7 34944
imp 34945 89
all 34946
imp 34947 89
* 1 34944
+ 34949 5
= 785 34950
imp 34951 89
all 34952
imp 34953 89
imp 34954 89
imp 34948 34955
imp 34956 89
imp 14641 34957
imp 919 34958
all 34959
all 34960
imp 1040 14565
imp 34962 89
imp 34963 89
imp 1036 34964
imp 34965 89
imp 34966 89
all 34967
imp 34968 89
imp 34969 89
all 34970
imp 34971 89
imp 34972 89
all 34973
imp 34974 89
imp 756 34975
imp 755 34976
all 34977
all 34978
imp 34979 89
imp 754 34980
imp 34981 89
imp 34982 89
imp 745 34983
imp 34984 89
imp 34985 89
imp 15132 34986
imp 34987 89
imp 34988 89
imp 735 34989
imp 34990 89
imp 34961 34991
imp 34942 34992
imp 34923 34993
imp 915 34994
imp 34904 34995
all 34996
all 34997
all 34998
all 34999
all 35000
imp 15466 30133
imp 35002 89
imp 35003 89
imp 735 35004
imp 35005 89
* 936 1253
s 35007
= 7 35008
imp 35009 89
all 35010
imp 35011 89
* 1 35008
+ 35013 5
= 1260 35014
imp 35015 89
all 35016
imp 35017 89
imp 35018 89
imp 35012 35019
imp 35020 89
imp 16135 35021
imp 919 35022
all 35023
all 35024
* 936 768
s 35026
= 7 35027
imp 35028 89
all 35029
imp 35030 89
* 1 35027
+ 35032 5
= 775 35033
imp 35034 89
all 35035
imp 35036 89
imp 35037 89
imp 35031 35038
imp 35039 89
imp 15491 35040
imp 919 35041
all 35042
all 35043
= 792 1020
imp 35045 89
all 35046
imp 35047 89
imp 35048 89
imp 1017 35049
imp 35050 89
imp 14979 35051
imp 919 35052
all 35053
all 35054
= 1253 1078
imp 35056 89
all 35057
imp 35058 89
imp 35059 89
imp 1076 35060
imp 35061 89
= 1253 1123
imp 35063 89
all 35064
imp 35065 89
imp 35066 89
imp 1121 35067
imp 35068 89
imp 35069 89
imp 14809 35070
imp 35071 89
imp 35072 89
imp 14797 35073
imp 35074 89
imp 35075 89
imp 35062 35076
imp 35077 89
imp 35078 89
imp 14770 35079
imp 35080 89
imp 35081 89
imp 14758 35082
imp 35083 89
imp 35084 89
imp 1040 35085
imp 35086 89
imp 35087 89
imp 1036 35088
imp 35089 89
imp 35090 89
all 35091
imp 35092 89
imp 35093 89
all 35094
imp 35095 89
imp 35096 89
all 35097
imp 35098 89
imp 756 35099
imp 755 35100
all 35101
all 35102
imp 35103 89
imp 754 35104
imp 35105 89
imp 35106 89
imp 745 35107
imp 35108 89
imp 35109 89
imp 15466 35110
imp 35111 89
imp 35112 89
imp 735 35113
imp 35114 89
imp 35055 35115
imp 35044 35116
imp 35025 35117
imp 915 35118
imp 35006 35119
all 35120
all 35121
all 35122
all 35123
all 35124
all 35125
imp 15784 30313
imp 35127 89
imp 35128 89
imp 735 35129
imp 35130 89
* 936 1260
s 35132
= 7 35133
imp 35134 89
all 35135
imp 35136 89
* 1 35133
+ 35138 5
= 2184 35139
imp 35140 89
all 35141
imp 35142 89
imp 35143 89
imp 35137 35144
imp 35145 89
imp 16403 35146
imp 919 35147
all 35148
all 35149
imp 15157 1027
imp 919 35151
all 35152
all 35153
imp 2242 1131
imp 35155 89
imp 35156 89
imp 2227 35157
imp 35158 89
imp 35159 89
imp 1085 35160
imp 35161 89
imp 35162 89
imp 2200 35163
imp 35164 89
imp 35165 89
imp 2183 35166
imp 35167 89
imp 35168 89
imp 1040 35169
imp 35170 89
imp 35171 89
imp 1036 35172
imp 35173 89
imp 35174 89
all 35175
imp 35176 89
imp 35177 89
all 35178
imp 35179 89
imp 35180 89
all 35181
imp 35182 89
imp 756 35183
imp 755 35184
all 35185
all 35186
imp 35187 89
imp 754 35188
imp 35189 89
imp 35190 89
imp 745 35191
imp 35192 89
imp 35193 89
imp 15784 35194
imp 35195 89
imp 35196 89
imp 735 35197
imp 35198 89
imp 35154 35199
imp 34923 35200
imp 35150 35201
imp 915 35202
imp 35131 35203
all 35204
all 35205
all 35206
all 35207
all 35208
all 35209
all 35210
imp 16110 30515
imp 35212 89
imp 35213 89
imp 735 35214
imp 35215 89
* 936 2184
s 35217
= 7 35218
imp 35219 89
all 35220
imp 35221 89
* 1 35218
+ 35223 5
= 2191 35224
imp 35225 89
all 35226
imp 35227 89
imp 35228 89
imp 35222 35229
imp 35230 89
imp 16651 35231
imp 919 35232
all 35233
all 35234
= 1260 983
imp 35236 89
all 35237
imp 35238 89
imp 35239 89
imp 980 35240
imp 35241 89
imp 16135 35242
imp 919 35243
all 35244
all 35245
imp 15491 1027
imp 919 35247
all 35248
all 35249
= 2167 1063
imp 35251 89
all 35252
imp 35253 89
imp 35254 89
imp 1061 35255
imp 35256 89
= 2167 1108
imp 35258 89
all 35259
imp 35260 89
imp 35261 89
imp 1106 35262
imp 35263 89
imp 35264 1131
imp 35265 89
imp 35266 89
imp 15310 35267
imp 35268 89
imp 35269 89
imp 1085 35270
imp 35271 89
imp 35272 89
imp 35257 35273
imp 35274 89
imp 35275 89
imp 15271 35276
imp 35277 89
imp 35278 89
imp 1040 35279
imp 35280 89
imp 35281 89
imp 1036 35282
imp 35283 89
imp 35284 89
all 35285
imp 35286 89
imp 35287 89
all 35288
imp 35289 89
imp 35290 89
all 35291
imp 35292 89
imp 756 35293
imp 755 35294
all 35295
all 35296
imp 35297 89
imp 754 35298
imp 35299 89
imp 35300 89
imp 745 35301
imp 35302 89
imp 35303 89
imp 16110 35304
imp 35305 89
imp 35306 89
imp 735 35307
imp 35308 89
imp 35250 35309
imp 35246 35310
imp 35235 35311
imp 915 35312
imp 35216 35313
all 35314
all 35315
all 35316
all 35317
all 35318
all 35319
all 35320
all 35321
imp 16378 30717
imp 35323 89
imp 35324 89
imp 735 35325
imp 35326 89
* 936 2191
s 35328
= 7 35329
imp 35330 89
all 35331
imp 35332 89
* 1 35329
+ 35334 5
= 2167 35335
imp 35336 89
all 35337
imp 35338 89
imp 35339 89
imp 35333 35340
imp 35341 89
imp 16885 35342
imp 919 35343
all 35344
all 35345
imp 16403 990
imp 919 35347
all 35348
all 35349
imp 15809 1027
imp 919 35351
all 35352
all 35353
imp 15652 1134
imp 35355 89
imp 35356 89
imp 1085 35357
imp 35358 89
imp 35359 89
imp 1070 35360
imp 35361 89
imp 35362 89
imp 15613 35363
imp 35364 89
imp 35365 89
imp 1040 35366
imp 35367 89
imp 35368 89
imp 1036 35369
imp 35370 89
imp 35371 89
all 35372
imp 35373 89
imp 35374 89
all 35375
imp 35376 89
imp 35377 89
all 35378
imp 35379 89
imp 756 35380
imp 755 35381
all 35382
all 35383
imp 35384 89
imp 754 35385
imp 35386 89
imp 35387 89
imp 745 35388
imp 35389 89
imp 35390 89
imp 16378 35391
imp 35392 89
imp 35393 89
imp 735 35394
imp 35395 89
imp 35354 35396
imp 35350 35397
imp 35346 35398
imp 915 35399
imp 35327 35400
all 35401
all 35402
all 35403
all 35404
all 35405
all 35406
all 35407
all 35408
all 35409
imp 16626 30943
imp 35411 89
imp 35412 89
imp 735 35413
imp 35414 89
= 2174 946
imp 35416 89
all 35417
imp 35418 89
imp 35419 89
imp 943 35420
imp 35421 89
imp 17091 35422
imp 919 35423
all 35424
all 35425
imp 16651 990
imp 919 35427
all 35428
all 35429
imp 16135 1027
imp 919 35431
all 35432
all 35433
= 13697 1048
imp 35435 89
all 35436
imp 35437 89
imp 35438 89
imp 1046 35439
imp 35440 89
= 13697 1093
imp 35442 89
all 35443
imp 35444 89
imp 35445 89
imp 1091 35446
imp 35447 89
imp 35448 1134
imp 35449 89
imp 35450 89
imp 1085 35451
imp 35452 89
imp 35453 89
imp 1070 35454
imp 35455 89
imp 35456 89
imp 35441 35457
imp 35458 89
imp 35459 89
imp 1040 35460
imp 35461 89
imp 35462 89
imp 1036 35463
imp 35464 89
imp 35465 89
all 35466
imp 35467 89
imp 35468 89
all 35469
imp 35470 89
imp 35471 89
all 35472
imp 35473 89
imp 756 35474
imp 755 35475
all 35476
all 35477
imp 35478 89
imp 754 35479
imp 35480 89
imp 35481 89
imp 745 35482
imp 35483 89
imp 35484 89
imp 16626 35485
imp 35486 89
imp 35487 89
imp 735 35488
imp 35489 89
imp 35434 35490
imp 35430 35491
imp 35426 35492
imp 915 35493
imp 35415 35494
all 35495
all 35496
all 35497
all 35498
all 35499
all 35500
all 35501
all 35502
all 35503
all 35504
imp 16860 31239
imp 35506 89
imp 35507 89
imp 735 35508
imp 35509 89
imp 17281 953
imp 919 35511
all 35512
all 35513
imp 16885 990
imp 919 35515
all 35516
all 35517
imp 16403 1027
imp 919 35519
all 35520
all 35521
imp 16860 1171
imp 35523 89
imp 35524 89
imp 735 35525
imp 35526 89
imp 35522 35527
imp 35518 35528
imp 35514 35529
imp 915 35530
imp 35510 35531
all 35532
all 35533
all 35534
all 35535
all 35536
all 35537
all 35538
all 35539
all 35540
all 35541
all 35542
= 15781 810
imp 35544 89
all 35545
imp 35546 89
imp 35547 89
imp 807 35548
imp 35549 89
= 15781 858
imp 35551 89
all 35552
imp 35553 89
imp 35554 89
imp 856 35555
imp 35556 89
imp 35557 89
imp 31450 35558
imp 35559 89
imp 35560 89
imp 31438 35561
imp 35562 89
imp 35563 89
imp 35550 35564
imp 35565 89
imp 35566 89
imp 31411 35567
imp 35568 89
imp 35569 89
imp 31399 35570
imp 35571 89
imp 35572 89
imp 765 35573
imp 35574 89
imp 35575 89
imp 761 35576
imp 35577 89
imp 35578 89
all 35579
imp 35580 89
imp 35581 89
all 35582
imp 35583 89
imp 35584 89
all 35585
imp 35586 89
imp 756 35587
imp 755 35588
all 35589
all 35590
imp 35591 89
imp 754 35592
imp 35593 89
imp 35594 89
imp 745 35595
imp 35596 89
imp 35597 89
imp 17066 35598
imp 35599 89
imp 35600 89
imp 735 35601
imp 35602 89
imp 32578 953
imp 919 35604
all 35605
all 35606
imp 17091 990
imp 919 35608
all 35609
all 35610
= 14951 1004
imp 35612 89
all 35613
imp 35614 89
imp 35615 89
imp 1001 35616
imp 35617 89
imp 35618 1027
imp 919 35619
all 35620
all 35621
imp 17066 1171
imp 35623 89
imp 35624 89
imp 735 35625
imp 35626 89
imp 35622 35627
imp 35611 35628
imp 35607 35629
imp 915 35630
imp 35603 35631
all 35632
all 35633
all 35634
all 35635
all 35636
all 35637
all 35638
all 35639
all 35640
all 35641
all 35642
all 35643
imp 31743 866
imp 35645 89
imp 35646 89
imp 31731 35647
imp 35648 89
imp 35649 89
imp 817 35650
imp 35651 89
imp 35652 89
imp 31704 35653
imp 35654 89
imp 35655 89
imp 31692 35656
imp 35657 89
imp 35658 89
imp 765 35659
imp 35660 89
imp 35661 89
imp 761 35662
imp 35663 89
imp 35664 89
all 35665
imp 35666 89
imp 35667 89
all 35668
imp 35669 89
imp 35670 89
all 35671
imp 35672 89
imp 756 35673
imp 755 35674
all 35675
all 35676
imp 35677 89
imp 754 35678
imp 35679 89
imp 35680 89
imp 745 35681
imp 35682 89
imp 35683 89
imp 17256 35684
imp 35685 89
imp 35686 89
imp 735 35687
imp 35688 89
imp 32782 953
imp 919 35690
all 35691
all 35692
imp 17281 990
imp 919 35694
all 35695
all 35696
imp 17256 1171
imp 35698 89
imp 35699 89
imp 735 35700
imp 35701 89
imp 1031 35702
imp 35697 35703
imp 35693 35704
imp 915 35705
imp 35689 35706
all 35707
all 35708
all 35709
all 35710
all 35711
all 35712
all 35713
all 35714
all 35715
all 35716
all 35717
all 35718
all 35719
= 16857 794
imp 35721 89
all 35722
imp 35723 89
imp 35724 89
imp 791 35725
imp 35726 89
= 16857 841
imp 35728 89
all 35729
imp 35730 89
imp 35731 89
imp 839 35732
imp 35733 89
imp 35734 866
imp 35735 89
imp 35736 89
imp 31990 35737
imp 35738 89
imp 35739 89
imp 817 35740
imp 35741 89
imp 35742 89
imp 35727 35743
imp 35744 89
imp 35745 89
imp 31951 35746
imp 35747 89
imp 35748 89
imp 765 35749
imp 35750 89
imp 35751 89
imp 761 35752
imp 35753 89
imp 35754 89
all 35755
imp 35756 89
imp 35757 89
all 35758
imp 35759 89
imp 35760 89
all 35761
imp 35762 89
imp 756 35763
imp 755 35764
all 35765
all 35766
imp 35767 89
imp 754 35768
imp 35769 89
imp 35770 89
imp 745 35771
imp 35772 89
imp 35773 89
imp 17409 35774
imp 35775 89
imp 35776 89
imp 735 35777
imp 35778 89
imp 32961 953
imp 919 35780
all 35781
all 35782
= 16107 966
imp 35784 89
all 35785
imp 35786 89
imp 35787 89
imp 964 35788
imp 35789 89
imp 35790 990
imp 919 35791
all 35792
all 35793
imp 17409 1171
imp 35795 89
imp 35796 89
imp 735 35797
imp 35798 89
imp 1031 35799
imp 35794 35800
imp 35783 35801
imp 915 35802
imp 35779 35803
all 35804
all 35805
all 35806
all 35807
all 35808
all 35809
all 35810
all 35811
all 35812
all 35813
all 35814
all 35815
all 35816
all 35817
imp 32278 869
imp 35819 89
imp 35820 89
imp 817 35821
imp 35822 89
imp 35823 89
imp 801 35824
imp 35825 89
imp 35826 89
imp 32239 35827
imp 35828 89
imp 35829 89
imp 765 35830
imp 35831 89
imp 35832 89
imp 761 35833
imp 35834 89
imp 35835 89
all 35836
imp 35837 89
imp 35838 89
all 35839
imp 35840 89
imp 35841 89
all 35842
imp 35843 89
imp 756 35844
imp 755 35845
all 35846
all 35847
imp 35848 89
imp 754 35849
imp 35850 89
imp 35851 89
imp 745 35852
imp 35853 89
imp 35854 89
imp 17500 35855
imp 35856 89
imp 35857 89
imp 735 35858
imp 35859 89
imp 33126 953
imp 919 35861
all 35862
all 35863
imp 17500 1171
imp 35865 89
imp 35866 89
imp 735 35867
imp 35868 89
imp 1031 35869
imp 994 35870
imp 35864 35871
imp 915 35872
imp 35860 35873
all 35874
all 35875
all 35876
all 35877
all 35878
all 35879
all 35880
all 35881
all 35882
all 35883
all 35884
all 35885
all 35886
all 35887
all 35888
= 17497 777
imp 35890 89
all 35891
imp 35892 89
imp 35893 89
imp 774 35894
imp 35895 89
= 17497 826
imp 35897 89
all 35898
imp 35899 89
imp 35900 89
imp 824 35901
imp 35902 89
imp 35903 869
imp 35904 89
imp 35905 89
imp 817 35906
imp 35907 89
imp 35908 89
imp 801 35909
imp 35910 89
imp 35911 89
imp 35896 35912
imp 35913 89
imp 35914 89
imp 765 35915
imp 35916 89
imp 35917 89
imp 761 35918
imp 35919 89
imp 35920 89
all 35921
imp 35922 89
imp 35923 89
all 35924
imp 35925 89
imp 35926 89
all 35927
imp 35928 89
imp 756 35929
imp 755 35930
all 35931
all 35932
imp 35933 89
imp 754 35934
imp 35935 89
imp 35936 89
imp 745 35937
imp 35938 89
imp 35939 89
imp 19567 35940
imp 35941 89
imp 35942 89
imp 735 35943
imp 35944 89
= 17063 927
imp 35946 89
all 35947
imp 35948 89
imp 35949 89
imp 925 35950
imp 35951 89
imp 35952 953
imp 919 35953
all 35954
all 35955
imp 19567 1171
imp 35957 89
imp 35958 89
imp 735 35959
imp 35960 89
imp 1031 35961
imp 994 35962
imp 35956 35963
imp 915 35964
imp 35945 35965
all 35966
all 35967
all 35968
all 35969
all 35970
all 35971
all 35972
all 35973
all 35974
all 35975
all 35976
all 35977
all 35978
all 35979
all 35980
all 35981
imp 19627 906
imp 35983 89
imp 35984 89
imp 735 35985
imp 35986 89
imp 19627 1171
imp 35988 89
imp 35989 89
imp 735 35990
imp 35991 89
imp 1031 35992
imp 994 35993
imp 957 35994
imp 915 35995
imp 35987 35996
all 35997
all 35998
all 35999
all 36000
all 36001
all 36002
all 36003
all 36004
all 36005
all 36006
all 36007
all 36008
all 36009
all 36010
all 36011
all 36012
all 36013
spec 1199 2167 3885
spec 36014 792 36015
spec 35982 785 36016
spec 35889 808 36017
spec 35818 738 36018
spec 35720 958 36019
spec 35644 1002 36020
spec 35543 995 36021
spec 35505 944 36022
spec 35410 937 36023
spec 35322 981 36024
spec 35211 974 36025
spec 35126 1018 36026
spec 35001 757 36027
spec 34899 690 36028
spec 34787 112 36029
spec 34679 512 36030
spec 34541 364 36031
spec 34365 127 36032
= 818 1018
imp 36034 89
all 36035
imp 36036 89
* 563 768
s 36038
= 767 36039
imp 36040 89
all 36041
imp 36042 89
* 1 36039
+ 36044 690
= 775 36045
imp 36046 89
all 36047
imp 36048 89
imp 36049 89
imp 36043 36050
imp 36051 89
* 563 785
s 36053
= 2002 36054
imp 36055 89
all 36056
imp 36057 89
* 1 36054
+ 36059 519
= 792 36060
imp 36061 89
all 36062
imp 36063 89
imp 36064 89
imp 36058 36065
imp 36066 89
* 563 738
s 36068
= 7 36069
imp 36070 89
all 36071
imp 36072 89
* 1 36069
+ 36074 5
= 808 36075
imp 36076 89
all 36077
imp 36078 89
imp 36079 89
imp 36073 36080
imp 36081 89
imp 36082 34257
imp 36067 36083
imp 36052 36084
imp 36037 36085
= 850 974
imp 36087 89
all 36088
imp 36089 89
* 849 775
s 36091
= 1969 36092
imp 36093 89
all 36094
imp 36095 89
* 1 36092
+ 36097 757
= 1253 36098
imp 36099 89
all 36100
imp 36101 89
imp 36102 89
imp 36096 36103
imp 36104 89
* 849 792
s 36106
= 169 36107
imp 36108 89
all 36109
imp 36110 89
* 1 36107
+ 36112 17
= 768 36113
imp 36114 89
all 36115
imp 36116 89
imp 36117 89
imp 36111 36118
imp 36119 89
* 849 808
s 36121
= 7 36122
imp 36123 89
all 36124
imp 36125 89
* 1 36122
+ 36127 5
= 785 36128
imp 36129 89
all 36130
imp 36131 89
imp 36132 89
imp 36126 36133
imp 36134 89
imp 36135 34420
imp 36120 36136
imp 36105 36137
imp 36090 36138
all 36139
= 2002 981
imp 36141 89
all 36142
imp 36143 89
* 2001 1253
s 36145
= 665 36146
imp 36147 89
all 36148
imp 36149 89
* 1 36146
+ 36151 112
= 1260 36152
imp 36153 89
all 36154
imp 36155 89
imp 36156 89
imp 36150 36157
imp 36158 89
* 2001 768
s 36160
= 169 36161
imp 36162 89
all 36163
imp 36164 89
* 1 36161
+ 36166 17
= 775 36167
imp 36168 89
all 36169
imp 36170 89
imp 36171 89
imp 36165 36172
imp 36173 89
* 2001 785
s 36175
= 7 36176
imp 36177 89
all 36178
imp 36179 89
* 1 36176
+ 36181 5
= 792 36182
imp 36183 89
all 36184
imp 36185 89
imp 36186 89
imp 36180 36187
imp 36188 89
imp 36189 34571
imp 36174 36190
imp 36159 36191
imp 36144 36192
all 36193
all 36194
imp 29643 30738
all 36196
all 36197
all 36198
spec 36199 112 3885
spec 36195 512 36200
spec 36140 364 36201
spec 36086 127 36202
+ 127 1018
s 36204
+ 36205 1
+ 757 1018
= 36206 36207
imp 36208 89
all 36209
imp 36210 89
s 475
+ 36212 1
= 36213 20174
imp 36214 89
all 36215
imp 36216 89
imp 36217 36037
+ 512 5
s 36219
+ 36220 1
= 36221 18
imp 36222 89
all 36223
imp 36224 89
imp 36225 24223
all 36226
spec 2116 112 3885
spec 36227 690 36228
spec 36218 757 36229
= 767 36207
imp 36231 89
all 36232
imp 36233 89
= 36206 766
imp 36235 89
all 36236
imp 36237 89
+ 364 974
s 36239
+ 36240 1
= 36241 1968
imp 36242 89
all 36243
imp 36244 89
= 1969 5
imp 36246 89
all 36247
imp 36248 89
= 36241 5
imp 36250 89
all 36251
imp 36252 89
imp 36249 36253
imp 36245 36254
+ 690 757
+ 512 981
s 36257
+ 36258 1
= 36259 17
imp 36260 89
all 36261
imp 36262 89
= 36259 5
imp 36264 89
all 36265
imp 36266 89
imp 108 36267
imp 36263 36268
all 36269
+ 112 757
s 36271
spec 125 36272 3885
spec 36270 2001 36273
spec 36255 36256 36274
= 36272 2001
= 36205 1
imp 36277 36253
spec 110 36272 3885
spec 36278 2001 36279
= 36205 193
= 36204 1
+ 1018 127
= 1 36283
spec 11797 112 11798
refl 34073
law 36286
subst 36284 34073 36271 36285 36287
subst 36282 34073 519 3885 36288
refl 36272
law 36290
subst 36281 36271 519 36289 36291
mp 36276 36280 36292
mp 36238 36275 36293
+ 1018 757
+ 36295 1
= 36296 36207
imp 36297 89
all 36298
imp 36299 89
= 767 36295
imp 36301 89
all 36302
imp 36303 89
+ 974 1018
= 1969 36305
imp 36306 89
all 36307
imp 36308 89
+ 36305 1
= 36310 5
imp 36311 89
all 36312
imp 36313 89
imp 36314 36249
imp 36309 36315
= 3170 17
imp 36317 89
all 36318
imp 36319 89
= 3170 5
imp 36321 89
all 36322
imp 36323 89
imp 108 36324
imp 36320 36325
all 36326
+ 757 690
spec 125 2001 3885
spec 36327 36328 36329
spec 36316 36256 36330
mp 36304 36331 3885
= 36328 36256
= 36295 1
imp 36334 36314
spec 110 36328 3885
spec 36335 36256 36336
spec 11797 690 11798
mp 36333 36337 36338
mp 36300 36332 36339
mp 36234 36294 36340
mp 36211 36230 36341
mp 8874 36203 36342
mp 33963 36343 3885
mp 33975 36344 3885
mp 33987 36345 3885
mp 34204 36033 36346
spec 9097 690 9111
mp 9087 36348 9113
mp 8874 36349 36342
mp 34134 36347 36350
mp 34130 36351 3885
mp 34111 36352 3885
mp 34092 36353 3885
subst 34072 34073 519 3885 36354
intro 36355
* 766 974
s 36357
= 818 36358
imp 36359 89
all 36360
imp 36361 89
* 1 36358
+ 36363 364
= 981 36364
imp 36365 89
all 36366
imp 36367 89
imp 36368 89
imp 36362 36369
imp 36370 89
= 7 36358
imp 36372 89
all 36373
imp 36374 89
+ 36363 5
= 981 36376
imp 36377 89
all 36378
imp 36379 89
imp 36380 89
imp 36375 36381
imp 36382 89
* 1968 981
s 36384
= 169 36385
imp 36386 89
all 36387
imp 36388 89
* 1 36385
+ 36390 17
= 937 36391
imp 36392 89
all 36393
imp 36394 89
imp 36395 89
imp 36389 36396
imp 36397 89
= 7 36385
imp 36399 89
all 36400
imp 36401 89
+ 36390 5
= 937 36403
imp 36404 89
all 36405
imp 36406 89
imp 36407 89
imp 36402 36408
imp 36409 89
imp 36410 104
imp 36398 36411
* 1970 937
s 36413
= 169 36414
imp 36415 89
all 36416
imp 36417 89
* 1 36414
+ 36419 17
= 944 36420
imp 36421 89
all 36422
imp 36423 89
imp 36424 89
imp 36418 36425
imp 36426 89
= 7 36414
imp 36428 89
all 36429
imp 36430 89
+ 36419 5
= 944 36432
imp 36433 89
all 36434
imp 36435 89
imp 36436 89
imp 36431 36437
imp 36438 89
imp 36439 104
imp 36427 36440
all 36441
* 283 944
s 36443
= 169 36444
imp 36445 89
all 36446
imp 36447 89
* 1 36444
+ 36449 17
= 995 36450
imp 36451 89
all 36452
imp 36453 89
imp 36454 89
imp 36448 36455
imp 36456 89
= 7 36444
imp 36458 89
all 36459
imp 36460 89
+ 36449 5
= 995 36462
imp 36463 89
all 36464
imp 36465 89
imp 36466 89
imp 36461 36467
imp 36468 89
imp 36469 104
imp 36457 36470
all 36471
all 36472
= 1002 462
imp 36474 89
all 36475
imp 36476 89
imp 36477 89
imp 460 36478
imp 36479 89
= 1002 617
imp 36481 89
all 36482
imp 36483 89
imp 36484 89
imp 616 36485
imp 36486 89
imp 36487 104
imp 36480 36488
all 36489
all 36490
all 36491
spec 630 974 3885
spec 36492 1018 36493
spec 36473 519 36494
spec 36442 1 36495
spec 36412 127 36496
= 169 1117
imp 36498 89
all 36499
imp 36500 89
+ 1122 17
= 937 36502
imp 36503 89
all 36504
imp 36505 89
imp 36506 89
imp 36501 36507
imp 36508 89
+ 974 364
s 36510
* 36511 981
s 36512
= 7 36513
imp 36514 89
all 36515
imp 36516 89
* 1 36513
+ 36518 5
= 937 36519
imp 36520 89
all 36521
imp 36522 89
imp 36523 89
imp 36517 36524
imp 36525 89
imp 36082 36526
imp 36037 36527
spec 34091 112 3885
spec 36528 1 36529
mp 8874 36530 36342
mp 14477 36531 3885
subst 36509 34073 519 3885 36532
mp 36383 36497 36533
mp 36371 36534 3885
subst 36082 1 127 36535 3885
mp 33987 36356 36536
intro 36537
= 7 36054
imp 36539 89
all 36540
imp 36541 89
+ 36059 5
= 792 36543
imp 36544 89
all 36545
imp 36546 89
imp 36547 89
imp 36542 36548
imp 36549 89
* 766 937
s 36551
= 850 36552
imp 36553 89
all 36554
imp 36555 89
* 1 36552
+ 36557 512
= 944 36558
imp 36559 89
all 36560
imp 36561 89
imp 36562 89
imp 36556 36563
imp 36564 89
= 169 36552
imp 36566 89
all 36567
imp 36568 89
+ 36557 17
= 944 36570
imp 36571 89
all 36572
imp 36573 89
imp 36574 89
imp 36569 36575
imp 36576 89
* 1968 944
s 36578
= 665 36579
imp 36580 89
all 36581
imp 36582 89
* 1 36579
+ 36584 112
= 995 36585
imp 36586 89
all 36587
imp 36588 89
imp 36589 89
imp 36583 36590
imp 36591 89
= 7 36579
imp 36593 89
all 36594
imp 36595 89
+ 36584 5
= 995 36597
imp 36598 89
all 36599
imp 36600 89
imp 36601 89
imp 36596 36602
imp 36603 89
imp 36604 4685
imp 36592 36605
* 1970 995
s 36607
= 169 36608
imp 36609 89
all 36610
imp 36611 89
* 1 36608
+ 36613 17
= 1002 36614
imp 36615 89
all 36616
imp 36617 89
imp 36618 89
imp 36612 36619
imp 36620 89
= 7 36608
imp 36622 89
all 36623
imp 36624 89
+ 36613 5
= 1002 36626
imp 36627 89
all 36628
imp 36629 89
imp 36630 89
imp 36625 36631
imp 36632 89
imp 36633 104
imp 36621 36634
all 36635
* 283 1002
s 36637
= 169 36638
imp 36639 89
all 36640
imp 36641 89
* 1 36638
+ 36643 17
= 958 36644
imp 36645 89
all 36646
imp 36647 89
imp 36648 89
imp 36642 36649
imp 36650 89
= 7 36638
imp 36652 89
all 36653
imp 36654 89
+ 36643 5
= 958 36656
imp 36657 89
all 36658
imp 36659 89
imp 36660 89
imp 36655 36661
imp 36662 89
imp 36663 104
imp 36651 36664
all 36665
all 36666
= 738 462
imp 36668 89
all 36669
imp 36670 89
imp 36671 89
imp 460 36672
imp 36673 89
= 738 617
imp 36675 89
all 36676
imp 36677 89
imp 36678 89
imp 616 36679
imp 36680 89
imp 36681 104
imp 36674 36682
all 36683
all 36684
all 36685
spec 630 937 3885
spec 36686 981 36687
spec 36667 519 36688
spec 36636 5 36689
spec 36606 364 36690
* 36511 944
s 36692
= 7 36693
imp 36694 89
all 36695
imp 36696 89
* 1 36693
+ 36698 5
= 995 36699
imp 36700 89
all 36701
imp 36702 89
imp 36703 89
imp 36697 36704
imp 36705 89
imp 36550 36706
imp 36037 36707
spec 34110 112 3885
spec 36708 5 36709
mp 8874 36710 36342
mp 14465 36711 3885
subst 1115 34073 519 3885 36712
mp 36577 36691 36713
mp 36565 36714 3885
subst 36550 5 364 36715 3885
mp 33975 36538 36716
intro 36717
= 7 36039
imp 36719 89
all 36720
imp 36721 89
+ 36044 5
= 775 36723
imp 36724 89
all 36725
imp 36726 89
imp 36727 89
imp 36722 36728
imp 36729 89
* 766 995
s 36731
= 2002 36732
imp 36733 89
all 36734
imp 36735 89
* 1 36732
+ 36737 519
= 1002 36738
imp 36739 89
all 36740
imp 36741 89
imp 36742 89
imp 36736 36743
imp 36744 89
= 665 36732
imp 36746 89
all 36747
imp 36748 89
+ 36737 112
= 1002 36750
imp 36751 89
all 36752
imp 36753 89
imp 36754 89
imp 36749 36755
imp 36756 89
* 1968 1002
s 36758
= 562 36759
imp 36760 89
all 36761
imp 36762 89
* 1 36759
+ 36764 127
= 958 36765
imp 36766 89
all 36767
imp 36768 89
imp 36769 89
imp 36763 36770
imp 36771 89
= 7 36759
imp 36773 89
all 36774
imp 36775 89
+ 36764 5
= 958 36777
imp 36778 89
all 36779
imp 36780 89
imp 36781 89
imp 36776 36782
imp 36783 89
imp 36784 10308
imp 36772 36785
* 1970 958
s 36787
= 169 36788
imp 36789 89
all 36790
imp 36791 89
* 1 36788
+ 36793 17
= 738 36794
imp 36795 89
all 36796
imp 36797 89
imp 36798 89
imp 36792 36799
imp 36800 89
= 7 36788
imp 36802 89
all 36803
imp 36804 89
+ 36793 5
= 738 36806
imp 36807 89
all 36808
imp 36809 89
imp 36810 89
imp 36805 36811
imp 36812 89
imp 36813 104
imp 36801 36814
all 36815
= 169 33724
imp 36817 89
all 36818
imp 36819 89
+ 33729 17
= 808 36821
imp 36822 89
all 36823
imp 36824 89
imp 36825 89
imp 36820 36826
imp 36827 89
imp 33737 104
imp 36828 36829
all 36830
all 36831
= 785 462
imp 36833 89
all 36834
imp 36835 89
imp 36836 89
imp 460 36837
imp 36838 89
= 785 617
imp 36840 89
all 36841
imp 36842 89
imp 36843 89
imp 616 36844
imp 36845 89
imp 36846 104
imp 36839 36847
all 36848
all 36849
all 36850
spec 630 995 3885
spec 36851 944 36852
spec 36832 519 36853
spec 36816 17 36854
spec 36786 512 36855
= 562 1087
imp 36857 89
all 36858
imp 36859 89
+ 1092 127
= 958 36861
imp 36862 89
all 36863
imp 36864 89
imp 36865 89
imp 36860 36866
imp 36867 89
* 36511 1002
s 36869
= 7 36870
imp 36871 89
all 36872
imp 36873 89
* 1 36870
+ 36875 5
= 958 36876
imp 36877 89
all 36878
imp 36879 89
imp 36880 89
imp 36874 36881
imp 36882 89
imp 36730 36883
imp 36037 36884
spec 34129 112 3885
spec 36885 17 36886
mp 8874 36887 36342
mp 14453 36888 3885
subst 36868 34073 519 3885 36889
mp 36757 36856 36890
mp 36745 36891 3885
subst 36730 17 512 36892 3885
mp 33963 36718 36893
mp 33951 3885 36894
intro 36895
gen 36896
mp 33845 33862 36897
intro 36898
dne 36899
mp 33843 3885 36900
intro 36901
gen 36902
mp 33739 33754 36903
intro 36904
dne 36905
mp 33722 3885 36906
intro 36907
gen 36908
mp 33616 33633 36909
intro 36910
dne 36911
mp 33614 3885 36912
intro 36913
gen 36914
mp 33516 33525 36915
intro 36916
dne 36917
mp 2537 3885 36918
intro 36919
+ 0 17
s 36921
* 36922 937
s 36923
= 7 36924
imp 36925 89
all 36926
imp 36927 89
* 1 36924
+ 36929 5
= 944 36930
imp 36931 89
all 36932
imp 36933 89
imp 36934 89
imp 36928 36935
imp 36936 89
imp 14641 36937
imp 2061 36938
all 36939
all 36940
* 36922 974
s 36942
= 7 36943
imp 36944 89
all 36945
imp 36946 89
* 1 36943
+ 36948 5
= 981 36949
imp 36950 89
all 36951
imp 36952 89
imp 36953 89
imp 36947 36954
imp 36955 89
imp 13823 36956
imp 2061 36957
all 36958
all 36959
* 36922 757
s 36961
= 7 36962
imp 36963 89
all 36964
imp 36965 89
* 1 36962
+ 36967 5
= 1018 36968
imp 36969 89
all 36970
imp 36971 89
imp 36972 89
imp 36966 36973
imp 36974 89
imp 2380 36975
imp 2061 36976
all 36977
all 36978
* 563 1253
s 36980
= 7 36981
imp 36982 89
all 36983
imp 36984 89
* 1 36981
+ 36986 5
= 1260 36987
imp 36988 89
all 36989
imp 36990 89
imp 36991 89
imp 36985 36992
imp 36993 89
imp 36994 89
all 36995
imp 14641 89
all 36997
imp 36998 89
= 2191 318
imp 37000 89
all 37001
imp 37002 89
imp 37003 89
imp 307 37004
imp 37005 89
imp 37006 89
all 37007
imp 37008 89
all 37009
spec 335 775 3885
spec 37010 768 37011
spec 36999 112 37012
= 7 36092
imp 37014 89
all 37015
imp 37016 89
+ 36097 5
= 1253 37018
imp 37019 89
all 37020
imp 37021 89
imp 37022 89
imp 37017 37023
imp 37024 89
imp 37025 89
all 37026
imp 14272 89
all 37028
imp 37029 89
= 2184 318
imp 37031 89
all 37032
imp 37033 89
imp 37034 89
imp 307 37035
imp 37036 89
imp 37037 89
all 37038
imp 37039 89
all 37040
spec 335 768 3885
spec 37041 792 37042
spec 37030 127 37043
= 7 36161
imp 37045 89
all 37046
imp 37047 89
+ 36166 5
= 775 37049
imp 37050 89
all 37051
imp 37052 89
imp 37053 89
imp 37048 37054
imp 37055 89
imp 37056 89
all 37057
imp 13823 89
all 37059
imp 37060 89
= 1260 318
imp 37062 89
all 37063
imp 37064 89
imp 37065 89
imp 307 37066
imp 37067 89
imp 37068 89
all 37069
imp 37070 89
all 37071
spec 335 792 3885
spec 37072 785 37073
spec 37061 364 37074
* 2001 2184
s 37076
= 850 37077
imp 37078 89
all 37079
imp 37080 89
* 1 37077
+ 37082 512
= 2191 37083
imp 37084 89
all 37085
imp 37086 89
imp 37087 89
imp 37081 37088
imp 37089 89
= 818 36146
imp 37091 89
all 37092
imp 37093 89
+ 36151 364
= 1260 37095
imp 37096 89
all 37097
imp 37098 89
imp 37099 89
imp 37094 37100
imp 37101 89
= 562 36161
imp 37103 89
all 37104
imp 37105 89
+ 36166 127
= 775 37107
imp 37108 89
all 37109
imp 37110 89
imp 37111 89
imp 37106 37112
imp 37113 89
imp 6967 33921
imp 37115 89
imp 37116 89
imp 683 37117
imp 37118 89
imp 37119 89
all 37120
imp 37121 89
imp 37122 89
all 37123
imp 37124 89
imp 37125 89
all 37126
imp 37127 89
imp 33877 37128
imp 33876 37129
all 37130
all 37131
imp 37132 89
imp 33875 37133
imp 37134 89
imp 37135 89
imp 33869 37136
imp 37137 89
imp 37138 89
imp 33866 37139
imp 37140 89
imp 37141 89
imp 33863 37142
imp 37143 89
+ 0 512
spec 3 512 3885
* 36922 981
s 37147
= 7 37148
imp 37149 89
all 37150
imp 37151 89
* 1 37148
+ 37153 5
= 937 37154
imp 37155 89
all 37156
imp 37157 89
imp 37158 89
imp 37152 37159
imp 37160 89
imp 14272 37161
imp 28350 37162
all 37163
all 37164
* 36922 944
s 37166
= 7 37167
imp 37168 89
all 37169
imp 37170 89
* 1 37167
+ 37172 5
= 995 37173
imp 37174 89
all 37175
imp 37176 89
imp 37177 89
imp 37171 37178
imp 37179 89
imp 14979 37180
imp 28350 37181
all 37182
all 37183
* 36922 1002
s 37185
= 7 37186
imp 37187 89
all 37188
imp 37189 89
* 1 37186
+ 37191 5
= 958 37192
imp 37193 89
all 37194
imp 37195 89
imp 37196 89
imp 37190 37197
imp 37198 89
imp 15491 37199
imp 28350 37200
all 37201
all 37202
= 34572 757
imp 37204 89
all 37205
imp 37206 89
= 3157 15905
imp 37208 89
all 37209
imp 37210 89
+ 15910 974
= 13697 37212
imp 37213 89
all 37214
imp 37215 89
imp 37216 89
imp 37211 37217
imp 37218 89
= 1969 14784
imp 37220 89
all 37221
imp 37222 89
+ 14789 757
= 2167 37224
imp 37225 89
all 37226
imp 37227 89
imp 37228 89
imp 37223 37229
imp 37230 89
imp 37231 89
imp 15969 37232
imp 37233 89
imp 37234 89
imp 15957 37235
imp 37236 89
imp 37237 89
imp 15942 37238
imp 37239 89
imp 37240 89
imp 15930 37241
imp 37242 89
imp 37243 89
imp 37219 37244
imp 37245 89
imp 37246 89
imp 33773 37247
imp 37248 89
imp 37249 89
imp 20661 37250
imp 37251 89
imp 37252 89
all 37253
imp 37254 89
imp 37255 89
all 37256
imp 37257 89
imp 37258 89
all 37259
imp 37260 89
imp 33769 37261
imp 33768 37262
all 37263
all 37264
imp 37265 89
imp 33767 37266
imp 37267 89
imp 37268 89
imp 33761 37269
imp 37270 89
imp 37271 89
imp 33758 37272
imp 37273 89
imp 37274 89
imp 33755 37275
imp 37276 89
= 1 563
imp 11337 37278
imp 11336 13343
imp 11704 37280
imp 11336 191
imp 33867 37282
imp 11336 752
imp 33873 37284
= 3219 16239
imp 37286 89
all 37287
imp 37288 89
+ 16244 981
= 14951 37290
imp 37291 89
all 37292
imp 37293 89
imp 37294 89
imp 37289 37295
imp 37296 89
imp 37297 16328
imp 37298 89
imp 37299 89
imp 33881 37300
imp 37301 89
imp 37302 89
imp 28666 37303
imp 37304 89
imp 37305 89
all 37306
imp 37307 89
imp 37308 89
all 37309
imp 37310 89
imp 37311 89
all 37312
imp 37313 89
imp 33877 37314
imp 33876 37315
all 37316
all 37317
imp 37318 89
imp 37285 37319
imp 37320 89
imp 37321 89
imp 37283 37322
imp 37323 89
imp 37324 89
imp 37281 37325
imp 37326 89
imp 37327 89
imp 37279 37328
imp 37329 89
+ 690 1
= 37331 1018
imp 37332 89
all 37333
imp 37334 89
* 36922 958
s 37336
= 7 37337
imp 37338 89
all 37339
imp 37340 89
* 1 37337
+ 37342 5
= 738 37343
imp 37344 89
all 37345
imp 37346 89
imp 37347 89
imp 37341 37348
imp 37349 89
imp 15809 37350
imp 20661 37351
all 37352
all 37353
* 36922 995
s 37355
= 7 37356
imp 37357 89
all 37358
imp 37359 89
* 1 37356
+ 37361 5
= 1002 37362
imp 37363 89
all 37364
imp 37365 89
imp 37366 89
imp 37360 37367
imp 37368 89
imp 15157 37369
imp 20661 37370
all 37371
all 37372
imp 20661 36938
all 37374
all 37375
+ 0 937
= 169 37377
imp 37378 89
all 37379
imp 37380 89
= 7 37377
imp 37382 89
all 37383
imp 37384 89
imp 33893 1474
imp 37386 89
imp 37387 89
imp 37385 37388
imp 37389 89
imp 37390 89
imp 37381 37391
imp 37392 89
imp 37393 89
all 37394
imp 37395 89
imp 37396 89
all 37397
imp 37398 89
imp 37399 89
all 37400
imp 37401 89
imp 33877 37402
imp 33876 37403
all 37404
all 37405
imp 37406 89
imp 37285 37407
imp 37408 89
imp 37409 89
imp 37283 37410
imp 37411 89
imp 37412 89
imp 37281 37413
imp 37414 89
imp 37415 89
imp 37279 37416
imp 37417 89
imp 37376 37418
imp 37373 37419
imp 37354 37420
imp 37335 37421
imp 37330 37422
imp 11338 734
imp 11705 13422
imp 33992 744
imp 33998 753
= 7 944
imp 37428 89
all 37429
imp 37430 89
= 4057 16489
imp 37432 89
all 37433
imp 37434 89
+ 16494 937
= 15129 37436
imp 37437 89
all 37438
imp 37439 89
imp 37440 89
imp 37435 37441
imp 37442 89
imp 37443 30105
imp 37444 89
imp 37445 89
imp 37431 37446
imp 37447 89
imp 37448 89
imp 28792 37449
imp 37450 89
imp 37451 89
all 37452
imp 37453 89
imp 37454 89
all 37455
imp 37456 89
imp 37457 89
all 37458
imp 37459 89
imp 756 37460
imp 34001 37461
all 37462
all 37463
imp 37464 89
imp 37427 37465
imp 37466 89
imp 37467 89
imp 37426 37468
imp 37469 89
imp 37470 89
imp 37425 37471
imp 37472 89
imp 37473 89
imp 37424 37474
imp 37475 89
= 20149 974
imp 37477 89
all 37478
imp 37479 89
* 36922 738
s 37481
= 7 37482
imp 37483 89
all 37484
imp 37485 89
* 1 37482
+ 37487 5
= 808 37488
imp 37489 89
all 37490
imp 37491 89
imp 37492 89
imp 37486 37493
imp 37494 89
imp 16135 37495
imp 28666 37496
all 37497
all 37498
imp 28666 37200
all 37500
all 37501
imp 28666 37181
all 37503
all 37504
+ 0 944
= 169 37506
imp 37507 89
all 37508
imp 37509 89
= 7 37506
imp 37511 89
all 37512
imp 37513 89
imp 37514 34330
imp 37515 89
imp 37516 89
imp 37510 37517
imp 37518 89
imp 37519 89
all 37520
imp 37521 89
imp 37522 89
all 37523
imp 37524 89
imp 37525 89
all 37526
imp 37527 89
imp 756 37528
imp 34001 37529
all 37530
all 37531
imp 37532 89
imp 37427 37533
imp 37534 89
imp 37535 89
imp 37426 37536
imp 37537 89
imp 37538 89
imp 37425 37539
imp 37540 89
imp 37541 89
imp 37424 37542
imp 37543 89
imp 37505 37544
imp 37502 37545
imp 37499 37546
imp 37480 37547
imp 37476 37548
all 37549
= 7 995
imp 37551 89
all 37552
imp 37553 89
imp 37554 30288
imp 37555 89
imp 37556 89
imp 28970 37557
imp 37558 89
imp 37559 89
all 37560
imp 37561 89
imp 37562 89
all 37563
imp 37564 89
imp 37565 89
all 37566
imp 37567 89
imp 756 37568
imp 755 37569
all 37570
all 37571
imp 37572 89
imp 754 37573
imp 37574 89
imp 37575 89
imp 745 37576
imp 37577 89
imp 37578 89
imp 13515 37579
imp 37580 89
imp 37581 89
imp 735 37582
imp 37583 89
= 11795 981
imp 37585 89
all 37586
imp 37587 89
* 36922 808
s 37589
= 7 37590
imp 37591 89
all 37592
imp 37593 89
* 1 37590
+ 37595 5
= 785 37596
imp 37597 89
all 37598
imp 37599 89
imp 37600 89
imp 37594 37601
imp 37602 89
imp 16403 37603
imp 28792 37604
all 37605
all 37606
imp 28792 37351
all 37608
all 37609
imp 28792 37370
all 37611
all 37612
+ 0 995
= 169 37614
imp 37615 89
all 37616
imp 37617 89
= 7 37614
imp 37619 89
all 37620
imp 37621 89
imp 37622 881
imp 37623 89
imp 37624 89
imp 37618 37625
imp 37626 89
imp 37627 89
all 37628
imp 37629 89
imp 37630 89
all 37631
imp 37632 89
imp 37633 89
all 37634
imp 37635 89
imp 756 37636
imp 755 37637
all 37638
all 37639
imp 37640 89
imp 754 37641
imp 37642 89
imp 37643 89
imp 745 37644
imp 37645 89
imp 37646 89
imp 13515 37647
imp 37648 89
imp 37649 89
imp 735 37650
imp 37651 89
imp 37613 37652
imp 37610 37653
imp 37607 37654
imp 37588 37655
imp 37584 37656
all 37657
all 37658
* 36922 785
s 37660
= 7 37661
imp 37662 89
all 37663
imp 37664 89
* 1 37661
+ 37666 5
= 792 37667
imp 37668 89
all 37669
imp 37670 89
imp 37671 89
imp 37665 37672
imp 37673 89
imp 16651 37674
imp 28970 37675
all 37676
all 37677
imp 28970 37496
all 37679
all 37680
imp 28970 37200
all 37682
all 37683
+ 0 757
= 169 37685
imp 37686 89
all 37687
imp 37688 89
= 7 37685
imp 37690 89
all 37691
imp 37692 89
imp 37693 29708
imp 37694 89
imp 37695 89
imp 37689 37696
imp 37697 89
imp 37698 89
all 37699
imp 37700 89
imp 37701 89
all 37702
imp 37703 89
imp 37704 89
all 37705
imp 37706 89
imp 756 37707
imp 755 37708
all 37709
all 37710
imp 37711 89
imp 754 37712
imp 37713 89
imp 37714 89
imp 745 37715
imp 37716 89
imp 37717 89
imp 13607 37718
imp 37719 89
imp 37720 89
imp 735 37721
imp 37722 89
imp 37684 37723
imp 37681 37724
imp 37678 37725
imp 34683 37726
imp 30520 37727
all 37728
all 37729
all 37730
* 36922 792
s 37732
= 7 37733
imp 37734 89
all 37735
imp 37736 89
* 1 37733
+ 37738 5
= 768 37739
imp 37740 89
all 37741
imp 37742 89
imp 37743 89
imp 37737 37744
imp 37745 89
imp 16885 37746
imp 919 37747
all 37748
all 37749
imp 919 37604
all 37751
all 37752
imp 919 37351
all 37754
all 37755
imp 37693 1348
imp 37757 89
imp 37758 89
imp 37689 37759
imp 37760 89
imp 37761 89
all 37762
imp 37763 89
imp 37764 89
all 37765
imp 37766 89
imp 37767 89
all 37768
imp 37769 89
imp 756 37770
imp 755 37771
all 37772
all 37773
imp 37774 89
imp 754 37775
imp 37776 89
imp 37777 89
imp 745 37778
imp 37779 89
imp 37780 89
imp 13700 37781
imp 37782 89
imp 37783 89
imp 735 37784
imp 37785 89
imp 37756 37786
imp 37753 37787
imp 37750 37788
imp 915 37789
imp 30722 37790
all 37791
all 37792
all 37793
all 37794
imp 17091 35040
imp 919 37796
all 37797
all 37798
* 936 785
s 37800
= 7 37801
imp 37802 89
all 37803
imp 37804 89
* 1 37801
+ 37806 5
= 792 37807
imp 37808 89
all 37809
imp 37810 89
imp 37811 89
imp 37805 37812
imp 37813 89
imp 16651 37814
imp 919 37815
all 37816
all 37817
* 936 738
s 37819
= 7 37820
imp 37821 89
all 37822
imp 37823 89
* 1 37820
+ 37825 5
= 808 37826
imp 37827 89
all 37828
imp 37829 89
imp 37830 89
imp 37824 37831
imp 37832 89
imp 16135 37833
imp 919 37834
all 37835
all 37836
imp 1040 14038
imp 37838 89
imp 37839 89
imp 1036 37840
imp 37841 89
imp 37842 89
all 37843
imp 37844 89
imp 37845 89
all 37846
imp 37847 89
imp 37848 89
all 37849
imp 37850 89
imp 756 37851
imp 755 37852
all 37853
all 37854
imp 37855 89
imp 754 37856
imp 37857 89
imp 37858 89
imp 745 37859
imp 37860 89
imp 37861 89
imp 14954 37862
imp 37863 89
imp 37864 89
imp 735 37865
imp 37866 89
imp 37837 37867
imp 37818 37868
imp 37799 37869
imp 915 37870
imp 30948 37871
all 37872
all 37873
all 37874
all 37875
all 37876
imp 17281 34919
imp 919 37878
all 37879
all 37880
imp 16885 34938
imp 919 37882
all 37883
all 37884
= 785 1020
imp 37886 89
all 37887
imp 37888 89
imp 37889 89
imp 1017 37890
imp 37891 89
imp 16403 37892
imp 919 37893
all 37894
all 37895
= 775 1078
imp 37897 89
all 37898
imp 37899 89
imp 37900 89
imp 1076 37901
imp 37902 89
= 775 1123
imp 37904 89
all 37905
imp 37906 89
imp 37907 89
imp 1121 37908
imp 37909 89
imp 37910 89
imp 14537 37911
imp 37912 89
imp 37913 89
imp 14525 37914
imp 37915 89
imp 37916 89
imp 37903 37917
imp 37918 89
imp 37919 89
imp 14501 37920
imp 37921 89
imp 37922 89
imp 14489 37923
imp 37924 89
imp 37925 89
imp 1040 37926
imp 37927 89
imp 37928 89
imp 1036 37929
imp 37930 89
imp 37931 89
all 37932
imp 37933 89
imp 37934 89
all 37935
imp 37936 89
imp 37937 89
all 37938
imp 37939 89
imp 756 37940
imp 755 37941
all 37942
all 37943
imp 37944 89
imp 754 37945
imp 37946 89
imp 37947 89
imp 745 37948
imp 37949 89
imp 37950 89
imp 15132 37951
imp 37952 89
imp 37953 89
imp 735 37954
imp 37955 89
imp 37896 37956
imp 37885 37957
imp 37881 37958
imp 915 37959
imp 31244 37960
all 37961
all 37962
all 37963
all 37964
all 37965
all 37966
imp 32578 35021
imp 919 37968
all 37969
all 37970
imp 16651 1027
imp 919 37972
all 37973
all 37974
imp 14809 1131
imp 37976 89
imp 37977 89
imp 14797 37978
imp 37979 89
imp 37980 89
imp 1085 37981
imp 37982 89
imp 37983 89
imp 14770 37984
imp 37985 89
imp 37986 89
imp 14758 37987
imp 37988 89
imp 37989 89
imp 1040 37990
imp 37991 89
imp 37992 89
imp 1036 37993
imp 37994 89
imp 37995 89
all 37996
imp 37997 89
imp 37998 89
all 37999
imp 38000 89
imp 38001 89
all 38002
imp 38003 89
imp 756 38004
imp 755 38005
all 38006
all 38007
imp 38008 89
imp 754 38009
imp 38010 89
imp 38011 89
imp 745 38012
imp 38013 89
imp 38014 89
imp 15466 38015
imp 38016 89
imp 38017 89
imp 735 38018
imp 38019 89
imp 37975 38020
imp 37799 38021
imp 37971 38022
imp 915 38023
imp 31508 38024
all 38025
all 38026
all 38027
all 38028
all 38029
all 38030
all 38031
imp 32782 35146
imp 919 38033
all 38034
all 38035
= 1253 983
imp 38037 89
all 38038
imp 38039 89
imp 38040 89
imp 980 38041
imp 38042 89
imp 17281 38043
imp 919 38044
all 38045
all 38046
imp 16885 1027
imp 919 38048
all 38049
all 38050
= 2191 1063
imp 38052 89
all 38053
imp 38054 89
imp 38055 89
imp 1061 38056
imp 38057 89
= 2191 1108
imp 38059 89
all 38060
imp 38061 89
imp 38062 89
imp 1106 38063
imp 38064 89
imp 38065 1131
imp 38066 89
imp 38067 89
imp 2227 38068
imp 38069 89
imp 38070 89
imp 1085 38071
imp 38072 89
imp 38073 89
imp 38058 38074
imp 38075 89
imp 38076 89
imp 2183 38077
imp 38078 89
imp 38079 89
imp 1040 38080
imp 38081 89
imp 38082 89
imp 1036 38083
imp 38084 89
imp 38085 89
all 38086
imp 38087 89
imp 38088 89
all 38089
imp 38090 89
imp 38091 89
all 38092
imp 38093 89
imp 756 38094
imp 755 38095
all 38096
all 38097
imp 38098 89
imp 754 38099
imp 38100 89
imp 38101 89
imp 745 38102
imp 38103 89
imp 38104 89
imp 15784 38105
imp 38106 89
imp 38107 89
imp 735 38108
imp 38109 89
imp 38051 38110
imp 38047 38111
imp 38036 38112
imp 915 38113
imp 31801 38114
all 38115
all 38116
all 38117
all 38118
all 38119
all 38120
all 38121
all 38122
imp 32961 35231
imp 919 38124
all 38125
all 38126
imp 32578 990
imp 919 38128
all 38129
all 38130
imp 17091 1027
imp 919 38132
all 38133
all 38134
imp 15310 1134
imp 38136 89
imp 38137 89
imp 1085 38138
imp 38139 89
imp 38140 89
imp 1070 38141
imp 38142 89
imp 38143 89
imp 15271 38144
imp 38145 89
imp 38146 89
imp 1040 38147
imp 38148 89
imp 38149 89
imp 1036 38150
imp 38151 89
imp 38152 89
all 38153
imp 38154 89
imp 38155 89
all 38156
imp 38157 89
imp 38158 89
all 38159
imp 38160 89
imp 756 38161
imp 755 38162
all 38163
all 38164
imp 38165 89
imp 754 38166
imp 38167 89
imp 38168 89
imp 745 38169
imp 38170 89
imp 38171 89
imp 16110 38172
imp 38173 89
imp 38174 89
imp 735 38175
imp 38176 89
imp 38135 38177
imp 38131 38178
imp 38127 38179
imp 915 38180
imp 32060 38181
all 38182
all 38183
all 38184
all 38185
all 38186
all 38187
all 38188
all 38189
all 38190
= 2167 946
imp 38192 89
all 38193
imp 38194 89
imp 38195 89
imp 943 38196
imp 38197 89
imp 33126 38198
imp 919 38199
all 38200
all 38201
imp 32782 990
imp 919 38203
all 38204
all 38205
imp 17281 1027
imp 919 38207
all 38208
all 38209
= 13604 1048
imp 38211 89
all 38212
imp 38213 89
imp 38214 89
imp 1046 38215
imp 38216 89
= 13604 1093
imp 38218 89
all 38219
imp 38220 89
imp 38221 89
imp 1091 38222
imp 38223 89
imp 38224 1134
imp 38225 89
imp 38226 89
imp 1085 38227
imp 38228 89
imp 38229 89
imp 1070 38230
imp 38231 89
imp 38232 89
imp 38217 38233
imp 38234 89
imp 38235 89
imp 1040 38236
imp 38237 89
imp 38238 89
imp 1036 38239
imp 38240 89
imp 38241 89
all 38242
imp 38243 89
imp 38244 89
all 38245
imp 38246 89
imp 38247 89
all 38248
imp 38249 89
imp 756 38250
imp 755 38251
all 38252
all 38253
imp 38254 89
imp 754 38255
imp 38256 89
imp 38257 89
imp 745 38258
imp 38259 89
imp 38260 89
imp 16378 38261
imp 38262 89
imp 38263 89
imp 735 38264
imp 38265 89
imp 38210 38266
imp 38206 38267
imp 38202 38268
imp 915 38269
imp 32348 38270
all 38271
all 38272
all 38273
all 38274
all 38275
all 38276
all 38277
all 38278
all 38279
all 38280
= 665 31386
imp 38282 89
all 38283
imp 38284 89
+ 31391 112
= 16857 38286
imp 38287 89
all 38288
imp 38289 89
imp 38290 89
imp 38285 38291
imp 38292 89
= 850 31425
imp 38294 89
all 38295
imp 38296 89
+ 31430 512
= 16857 38298
imp 38299 89
all 38300
imp 38301 89
imp 38302 89
imp 38297 38303
imp 38304 89
imp 38305 89
imp 32492 38306
imp 38307 89
imp 38308 89
imp 32480 38309
imp 38310 89
imp 38311 89
imp 38293 38312
imp 38313 89
imp 38314 89
imp 32458 38315
imp 38316 89
imp 38317 89
imp 32446 38318
imp 38319 89
imp 38320 89
imp 765 38321
imp 38322 89
imp 38323 89
imp 761 38324
imp 38325 89
imp 38326 89
all 38327
imp 38328 89
imp 38329 89
all 38330
imp 38331 89
imp 38332 89
all 38333
imp 38334 89
imp 756 38335
imp 755 38336
all 38337
all 38338
imp 38339 89
imp 754 38340
imp 38341 89
imp 38342 89
imp 745 38343
imp 38344 89
imp 38345 89
imp 16626 38346
imp 38347 89
imp 38348 89
imp 735 38349
imp 38350 89
= 7 31679
imp 38352 89
all 38353
imp 38354 89
+ 31684 5
= 17063 38356
imp 38357 89
all 38358
imp 38359 89
imp 38360 89
imp 38355 38361
imp 38362 89
imp 38363 953
imp 919 38364
all 38365
all 38366
imp 32961 990
imp 919 38368
all 38369
all 38370
imp 32578 1027
imp 919 38372
all 38373
all 38374
imp 16626 1171
imp 38376 89
imp 38377 89
imp 735 38378
imp 38379 89
imp 38375 38380
imp 38371 38381
imp 38367 38382
imp 915 38383
imp 38351 38384
all 38385
all 38386
all 38387
all 38388
all 38389
all 38390
all 38391
all 38392
all 38393
all 38394
all 38395
= 17063 810
imp 38397 89
all 38398
imp 38399 89
imp 38400 89
imp 807 38401
imp 38402 89
= 17063 858
imp 38404 89
all 38405
imp 38406 89
imp 38407 89
imp 856 38408
imp 38409 89
imp 38410 89
imp 32704 38411
imp 38412 89
imp 38413 89
imp 32692 38414
imp 38415 89
imp 38416 89
imp 38403 38417
imp 38418 89
imp 38419 89
imp 32677 38420
imp 38421 89
imp 38422 89
imp 32665 38423
imp 38424 89
imp 38425 89
imp 765 38426
imp 38427 89
imp 38428 89
imp 761 38429
imp 38430 89
imp 38431 89
all 38432
imp 38433 89
imp 38434 89
all 38435
imp 38436 89
imp 38437 89
all 38438
imp 38439 89
imp 756 38440
imp 755 38441
all 38442
all 38443
imp 38444 89
imp 754 38445
imp 38446 89
imp 38447 89
imp 745 38448
imp 38449 89
imp 38450 89
imp 16860 38451
imp 38452 89
imp 38453 89
imp 735 38454
imp 38455 89
= 7 31938
imp 38457 89
all 38458
imp 38459 89
+ 31943 5
= 17253 38461
imp 38462 89
all 38463
imp 38464 89
imp 38465 89
imp 38460 38466
imp 38467 89
imp 38468 953
imp 919 38469
all 38470
all 38471
imp 33126 990
imp 919 38473
all 38474
all 38475
= 16375 1004
imp 38477 89
all 38478
imp 38479 89
imp 38480 89
imp 1001 38481
imp 38482 89
imp 38483 1027
imp 919 38484
all 38485
all 38486
imp 38487 35527
imp 38476 38488
imp 38472 38489
imp 915 38490
imp 38456 38491
all 38492
all 38493
all 38494
all 38495
all 38496
all 38497
all 38498
all 38499
all 38500
all 38501
all 38502
all 38503
= 562 32433
imp 38505 89
all 38506
imp 38507 89
+ 32438 127
= 17497 38509
imp 38510 89
all 38511
imp 38512 89
imp 38513 89
imp 38508 38514
imp 38515 89
= 665 32467
imp 38517 89
all 38518
imp 38519 89
+ 32472 112
= 17497 38521
imp 38522 89
all 38523
imp 38524 89
imp 38525 89
imp 38520 38526
imp 38527 89
imp 38528 866
imp 38529 89
imp 38530 89
imp 32876 38531
imp 38532 89
imp 38533 89
imp 817 38534
imp 38535 89
imp 38536 89
imp 38516 38537
imp 38538 89
imp 38539 89
imp 32854 38540
imp 38541 89
imp 38542 89
imp 765 38543
imp 38544 89
imp 38545 89
imp 761 38546
imp 38547 89
imp 38548 89
all 38549
imp 38550 89
imp 38551 89
all 38552
imp 38553 89
imp 38554 89
all 38555
imp 38556 89
imp 756 38557
imp 755 38558
all 38559
all 38560
imp 38561 89
imp 754 38562
imp 38563 89
imp 38564 89
imp 745 38565
imp 38566 89
imp 38567 89
imp 17066 38568
imp 38569 89
imp 38570 89
imp 735 38571
imp 38572 89
= 7 32226
imp 38574 89
all 38575
imp 38576 89
+ 32231 5
= 17406 38578
imp 38579 89
all 38580
imp 38581 89
imp 38582 89
imp 38577 38583
imp 38584 89
imp 38585 953
imp 919 38586
all 38587
all 38588
imp 38363 990
imp 919 38590
all 38591
all 38592
imp 1031 35627
imp 38593 38594
imp 38589 38595
imp 915 38596
imp 38573 38597
all 38598
all 38599
all 38600
all 38601
all 38602
all 38603
all 38604
all 38605
all 38606
all 38607
all 38608
all 38609
all 38610
= 19564 794
imp 38612 89
all 38613
imp 38614 89
imp 38615 89
imp 791 38616
imp 38617 89
= 19564 841
imp 38619 89
all 38620
imp 38621 89
imp 38622 89
imp 839 38623
imp 38624 89
imp 38625 866
imp 38626 89
imp 38627 89
imp 33051 38628
imp 38629 89
imp 38630 89
imp 817 38631
imp 38632 89
imp 38633 89
imp 38618 38634
imp 38635 89
imp 38636 89
imp 33036 38637
imp 38638 89
imp 38639 89
imp 765 38640
imp 38641 89
imp 38642 89
imp 761 38643
imp 38644 89
imp 38645 89
all 38646
imp 38647 89
imp 38648 89
all 38649
imp 38650 89
imp 38651 89
all 38652
imp 38653 89
imp 756 38654
imp 755 38655
all 38656
all 38657
imp 38658 89
imp 754 38659
imp 38660 89
imp 38661 89
imp 745 38662
imp 38663 89
imp 38664 89
imp 17256 38665
imp 38666 89
imp 38667 89
imp 735 38668
imp 38669 89
= 7 32433
imp 38671 89
all 38672
imp 38673 89
+ 32438 5
= 17497 38675
imp 38676 89
all 38677
imp 38678 89
imp 38679 89
imp 38674 38680
imp 38681 89
imp 38682 953
imp 919 38683
all 38684
all 38685
= 17253 966
imp 38687 89
all 38688
imp 38689 89
imp 38690 89
imp 964 38691
imp 38692 89
imp 38693 990
imp 919 38694
all 38695
all 38696
imp 38697 35703
imp 38686 38698
imp 915 38699
imp 38670 38700
all 38701
all 38702
all 38703
all 38704
all 38705
all 38706
all 38707
all 38708
all 38709
all 38710
all 38711
all 38712
all 38713
all 38714
* 168 33027
s 38716
= 767 38717
imp 38718 89
all 38719
imp 38720 89
* 1 38717
+ 38722 690
= 33168 38723
imp 38724 89
all 38725
imp 38726 89
imp 38727 89
imp 38721 38728
imp 38729 89
* 6 33027
s 38731
= 818 38732
imp 38733 89
all 38734
imp 38735 89
* 1 38732
+ 38737 364
= 33168 38738
imp 38739 89
all 38740
imp 38741 89
imp 38742 89
imp 38736 38743
imp 38744 89
imp 38745 869
imp 38746 89
imp 38747 89
imp 817 38748
imp 38749 89
imp 38750 89
imp 801 38751
imp 38752 89
imp 38753 89
imp 38730 38754
imp 38755 89
imp 38756 89
imp 765 38757
imp 38758 89
imp 38759 89
imp 761 38760
imp 38761 89
imp 38762 89
all 38763
imp 38764 89
imp 38765 89
all 38766
imp 38767 89
imp 38768 89
all 38769
imp 38770 89
imp 756 38771
imp 755 38772
all 38773
all 38774
imp 38775 89
imp 754 38776
imp 38777 89
imp 38778 89
imp 745 38779
imp 38780 89
imp 38781 89
imp 17409 38782
imp 38783 89
imp 38784 89
imp 735 38785
imp 38786 89
= 7 32652
imp 38788 89
all 38789
imp 38790 89
+ 32657 5
= 19564 38792
imp 38793 89
all 38794
imp 38795 89
imp 38796 89
imp 38791 38797
imp 38798 89
imp 38799 953
imp 919 38800
all 38801
all 38802
imp 994 35800
imp 38803 38804
imp 915 38805
imp 38787 38806
all 38807
all 38808
all 38809
all 38810
all 38811
all 38812
all 38813
all 38814
all 38815
all 38816
all 38817
all 38818
all 38819
all 38820
all 38821
v n49
= 38823 777
imp 38824 89
all 38825
imp 38826 89
imp 38827 89
imp 774 38828
imp 38829 89
= 38823 826
imp 38831 89
all 38832
imp 38833 89
imp 38834 89
imp 824 38835
imp 38836 89
imp 38837 869
imp 38838 89
imp 38839 89
imp 817 38840
imp 38841 89
imp 38842 89
imp 801 38843
imp 38844 89
imp 38845 89
imp 38830 38846
imp 38847 89
imp 38848 89
imp 765 38849
imp 38850 89
imp 38851 89
imp 761 38852
imp 38853 89
imp 38854 89
all 38855
imp 38856 89
imp 38857 89
all 38858
imp 38859 89
imp 38860 89
all 38861
imp 38862 89
imp 756 38863
imp 755 38864
all 38865
all 38866
imp 38867 89
imp 754 38868
imp 38869 89
imp 38870 89
imp 745 38871
imp 38872 89
imp 38873 89
imp 17500 38874
imp 38875 89
imp 38876 89
imp 735 38877
imp 38878 89
= 19624 927
imp 38880 89
all 38881
imp 38882 89
imp 38883 89
imp 925 38884
imp 38885 89
imp 38886 953
imp 919 38887
all 38888
all 38889
imp 38890 35871
imp 915 38891
imp 38879 38892
all 38893
all 38894
all 38895
all 38896
all 38897
all 38898
all 38899
all 38900
all 38901
all 38902
all 38903
all 38904
all 38905
all 38906
all 38907
all 38908
imp 19567 906
imp 38910 89
imp 38911 89
imp 735 38912
imp 38913 89
imp 957 35963
imp 915 38915
imp 38914 38916
all 38917
all 38918
all 38919
all 38920
all 38921
all 38922
all 38923
all 38924
all 38925
all 38926
all 38927
all 38928
all 38929
all 38930
all 38931
all 38932
all 38933
spec 1199 2191 3885
spec 38934 2184 38935
spec 38909 1260 38936
spec 38822 1253 38937
spec 38715 775 38938
spec 38611 768 38939
spec 38504 792 38940
spec 38396 944 38941
spec 38281 937 38942
spec 38191 981 38943
spec 38123 974 38944
spec 38032 1018 38945
spec 37967 757 38946
spec 37877 0 38947
spec 37795 690 38948
spec 37731 512 38949
spec 37659 364 38950
spec 37550 127 38951
spec 37423 112 38952
= 2002 757
imp 38954 89
all 38955
imp 38956 89
= 767 1018
imp 38958 89
all 38959
imp 38960 89
* 766 2191
s 38962
= 2002 38963
imp 38964 89
all 38965
imp 38966 89
* 1 38963
+ 38968 519
= 2167 38969
imp 38970 89
all 38971
imp 38972 89
imp 38973 89
imp 38967 38974
imp 38975 89
* 766 1260
s 38977
= 850 38978
imp 38979 89
all 38980
imp 38981 89
* 1 38978
+ 38983 512
= 2184 38984
imp 38985 89
all 38986
imp 38987 89
imp 38988 89
imp 38982 38989
imp 38990 89
* 766 775
s 38992
= 7 38993
imp 38994 89
all 38995
imp 38996 89
* 1 38993
+ 38998 5
= 1253 38999
imp 39000 89
all 39001
imp 39002 89
imp 39003 89
imp 38997 39004
imp 39005 89
imp 39006 37330
imp 38991 39007
imp 38976 39008
imp 38961 39009
= 1969 974
imp 39011 89
all 39012
imp 39013 89
* 1968 2167
s 39015
= 767 39016
imp 39017 89
all 39018
imp 39019 89
* 1 39016
+ 39021 690
= 2174 39022
imp 39023 89
all 39024
imp 39025 89
imp 39026 89
imp 39020 39027
imp 39028 89
* 1968 2184
s 39030
= 169 39031
imp 39032 89
all 39033
imp 39034 89
* 1 39031
+ 39036 17
= 2191 39037
imp 39038 89
all 39039
imp 39040 89
imp 39041 89
imp 39035 39042
imp 39043 89
* 1968 1253
s 39045
= 7 39046
imp 39047 89
all 39048
imp 39049 89
* 1 39046
+ 39051 5
= 1260 39052
imp 39053 89
all 39054
imp 39055 89
imp 39056 89
imp 39050 39057
imp 39058 89
imp 39059 37476
imp 39044 39060
imp 39029 39061
imp 39014 39062
all 39063
= 3170 981
imp 39065 89
all 39066
imp 39067 89
* 1970 2174
s 39069
= 665 39070
imp 39071 89
all 39072
imp 39073 89
* 1 39070
+ 39075 112
= 13512 39076
imp 39077 89
all 39078
imp 39079 89
imp 39080 89
imp 39074 39081
imp 39082 89
* 1970 2191
s 39084
= 169 39085
imp 39086 89
all 39087
imp 39088 89
* 1 39085
+ 39090 17
= 2167 39091
imp 39092 89
all 39093
imp 39094 89
imp 39095 89
imp 39089 39096
imp 39097 89
* 1970 1260
s 39099
= 7 39100
imp 39101 89
all 39102
imp 39103 89
* 1 39100
+ 39105 5
= 2184 39106
imp 39107 89
all 39108
imp 39109 89
imp 39110 89
imp 39104 39111
imp 39112 89
imp 39113 37584
imp 39098 39114
imp 39083 39115
imp 39068 39116
all 39117
all 39118
imp 29643 30523
all 39120
all 39121
all 39122
spec 39123 512 3885
spec 39119 364 39124
spec 39064 127 39125
spec 39010 112 39126
mp 38957 39127 3885
mp 37090 39128 3885
mp 37102 39129 3885
mp 37114 39130 3885
mp 37277 38953 39131
= 34572 2001
imp 39133 89
all 39134
imp 39135 89
= 37331 766
imp 39137 89
all 39138
imp 39139 89
= 767 5
imp 39141 89
all 39142
imp 39143 89
= 37331 5
imp 39145 89
all 39146
imp 39147 89
imp 39144 39148
imp 39140 39149
= 20149 17
imp 39151 89
all 39152
imp 39153 89
= 20149 5
imp 39155 89
all 39156
imp 39157 89
imp 108 39158
imp 39154 39159
all 39160
spec 125 512 3885
spec 39161 849 39162
spec 39150 690 39163
spec 102 512 3885
mp 39136 39164 39165
mp 38957 39166 3885
mp 37207 39132 39167
= 169 8643
imp 39169 89
all 39170
imp 39171 89
+ 8648 17
= 738 39173
imp 39174 89
all 39175
imp 39176 89
imp 39177 89
imp 39172 39178
imp 39179 89
+ 0 5
= 1 36921
spec 3 5 3885
refl 39181
law 39184
subst 39182 39181 5 39183 39185
= 665 981
imp 39187 89
all 39188
imp 39189 89
* 283 2174
s 39191
= 7 39192
imp 39193 89
all 39194
imp 39195 89
* 1 39192
+ 39197 5
= 13512 39198
imp 39199 89
all 39200
imp 39201 89
imp 39202 89
imp 39196 39203
imp 39204 89
* 283 958
s 39206
= 7 39207
imp 39208 89
all 39209
imp 39210 89
* 1 39207
+ 39212 5
= 738 39213
imp 39214 89
all 39215
imp 39216 89
imp 39217 89
imp 39211 39218
imp 39219 89
imp 39205 39220
imp 39190 39221
imp 16135 15003
imp 28666 39223
all 39224
spec 39225 5 3885
spec 39222 1 39226
mp 28350 39227 3885
mp 15491 39228 3885
subst 39180 5 39181 39186 39229
intro 39230
intro 39231
gen 39232
gen 39233
mp 37203 39168 39234
= 169 8139
imp 39236 89
all 39237
imp 39238 89
+ 8144 17
= 1002 39240
imp 39241 89
all 39242
imp 39243 89
imp 39244 89
imp 39239 39245
imp 39246 89
* 283 2191
s 39248
= 7 39249
imp 39250 89
all 39251
imp 39252 89
* 1 39249
+ 39254 5
= 2167 39255
imp 39256 89
all 39257
imp 39258 89
imp 39259 89
imp 39253 39260
imp 39261 89
* 283 995
s 39263
= 7 39264
imp 39265 89
all 39266
imp 39267 89
* 1 39264
+ 39269 5
= 1002 39270
imp 39271 89
all 39272
imp 39273 89
imp 39274 89
imp 39268 39275
imp 39276 89
imp 39262 39277
imp 39190 39278
imp 15491 14320
imp 28666 39280
all 39281
spec 39282 5 3885
spec 39279 1 39283
mp 28350 39284 3885
mp 14979 39285 3885
subst 39247 5 39181 39186 39286
intro 39287
intro 39288
gen 39289
gen 39290
mp 37184 39235 39291
= 169 8477
imp 39293 89
all 39294
imp 39295 89
+ 8482 17
= 944 39297
imp 39298 89
all 39299
imp 39300 89
imp 39301 89
imp 39296 39302
imp 39303 89
* 283 1260
s 39305
= 7 39306
imp 39307 89
all 39308
imp 39309 89
* 1 39306
+ 39311 5
= 2184 39312
imp 39313 89
all 39314
imp 39315 89
imp 39316 89
imp 39310 39317
imp 39318 89
* 283 937
s 39320
= 7 39321
imp 39322 89
all 39323
imp 39324 89
* 1 39321
+ 39326 5
= 944 39327
imp 39328 89
all 39329
imp 39330 89
imp 39331 89
imp 39325 39332
imp 39333 89
imp 39319 39334
imp 39190 39335
imp 14979 14353
imp 28666 39337
all 39338
spec 39339 5 3885
spec 39336 1 39340
mp 28350 39341 3885
mp 14272 39342 3885
subst 39304 5 39181 39186 39343
intro 39344
intro 39345
gen 39346
gen 39347
mp 37165 39292 39348
subst 37144 37145 512 37146 39349
intro 39350
* 2001 1018
s 39352
= 562 39353
imp 39354 89
all 39355
imp 39356 89
* 1 39353
+ 39358 127
= 974 39359
imp 39360 89
all 39361
imp 39362 89
imp 39363 89
imp 39357 39364
imp 39365 89
= 7 39353
imp 39367 89
all 39368
imp 39369 89
+ 39358 5
= 974 39371
imp 39372 89
all 39373
imp 39374 89
imp 39375 89
imp 39370 39376
imp 39377 89
= 169 36358
imp 39379 89
all 39380
imp 39381 89
+ 36363 17
= 981 39383
imp 39384 89
all 39385
imp 39386 89
imp 39387 89
imp 39382 39388
imp 39389 89
imp 36383 104
imp 39390 39391
all 36412
= 169 39321
imp 39394 89
all 39395
imp 39396 89
+ 39326 17
= 944 39398
imp 39399 89
all 39400
imp 39401 89
imp 39402 89
imp 39397 39403
imp 39404 89
imp 39334 104
imp 39405 39406
all 39407
all 39408
= 995 462
imp 39410 89
all 39411
imp 39412 89
imp 39413 89
imp 460 39414
imp 39415 89
= 995 617
imp 39417 89
all 39418
imp 39419 89
imp 39420 89
imp 616 39421
imp 39422 89
imp 39423 104
imp 39416 39424
all 39425
all 39426
all 39427
spec 630 1018 3885
spec 39428 757 39429
spec 39409 512 39430
spec 39393 1 39431
spec 39392 112 39432
= 169 7245
imp 39434 89
all 39435
imp 39436 89
+ 7250 17
= 981 39438
imp 39439 89
all 39440
imp 39441 89
imp 39442 89
imp 39437 39443
imp 39444 89
+ 0 690
s 39446
* 39447 974
s 39448
= 7 39449
imp 39450 89
all 39451
imp 39452 89
* 1 39449
+ 39454 5
= 981 39455
imp 39456 89
all 39457
imp 39458 89
imp 39459 89
imp 39453 39460
imp 39461 89
imp 39006 39462
imp 38961 39463
spec 37164 512 3885
spec 39464 1 39465
mp 38957 39466 3885
mp 37056 39467 3885
subst 39445 37145 512 37146 39468
mp 39378 39433 39469
mp 39366 39470 3885
subst 39006 1 112 39471 3885
mp 37114 39351 39472
intro 39473
= 7 38978
imp 39475 89
all 39476
imp 39477 89
+ 38983 5
= 2184 39479
imp 39480 89
all 39481
imp 39482 89
imp 39483 89
imp 39478 39484
imp 39485 89
* 2001 981
s 39487
= 818 39488
imp 39489 89
all 39490
imp 39491 89
* 1 39488
+ 39493 364
= 937 39494
imp 39495 89
all 39496
imp 39497 89
imp 39498 89
imp 39492 39499
imp 39500 89
= 169 39488
imp 39502 89
all 39503
imp 39504 89
+ 39493 17
= 937 39506
imp 39507 89
all 39508
imp 39509 89
imp 39510 89
imp 39505 39511
imp 39512 89
= 665 36552
imp 39514 89
all 39515
imp 39516 89
+ 36557 112
= 944 39518
imp 39519 89
all 39520
imp 39521 89
imp 39522 89
imp 39517 39523
imp 39524 89
= 7 36552
imp 39526 89
all 39527
imp 39528 89
+ 36557 5
= 944 39530
imp 39531 89
all 39532
imp 39533 89
imp 39534 89
imp 39529 39535
imp 39536 89
imp 39537 4685
imp 39525 39538
= 169 36579
imp 39540 89
all 39541
imp 39542 89
+ 36584 17
= 995 39544
imp 39545 89
all 39546
imp 39547 89
imp 39548 89
imp 39543 39549
imp 39550 89
imp 36604 104
imp 39551 39552
all 39553
= 169 39264
imp 39555 89
all 39556
imp 39557 89
+ 39269 17
= 1002 39559
imp 39560 89
all 39561
imp 39562 89
imp 39563 89
imp 39558 39564
imp 39565 89
imp 39277 104
imp 39566 39567
all 39568
all 39569
= 958 462
imp 39571 89
all 39572
imp 39573 89
imp 39574 89
imp 460 39575
imp 39576 89
= 958 617
imp 39578 89
all 39579
imp 39580 89
imp 39581 89
imp 616 39582
imp 39583 89
imp 39584 104
imp 39577 39585
all 39586
all 39587
all 39588
spec 630 981 3885
spec 39589 974 39590
spec 39570 512 39591
spec 39554 5 39592
spec 39539 127 39593
= 169 36146
imp 39595 89
all 39596
imp 39597 89
+ 36151 17
= 1260 39599
imp 39600 89
all 39601
imp 39602 89
imp 39603 89
imp 39598 39604
imp 39605 89
* 39447 937
s 39607
= 7 39608
imp 39609 89
all 39610
imp 39611 89
* 1 39608
+ 39613 5
= 944 39614
imp 39615 89
all 39616
imp 39617 89
imp 39618 89
imp 39612 39619
imp 39620 89
imp 39486 39621
imp 38961 39622
spec 37183 512 3885
spec 39623 5 39624
mp 38957 39625 3885
mp 39606 39626 3885
subst 10081 37145 512 37146 39627
mp 39513 39594 39628
mp 39501 39629 3885
subst 39486 5 127 39630 3885
mp 37102 39474 39631
intro 39632
= 7 38963
imp 39634 89
all 39635
imp 39636 89
+ 38968 5
= 2167 39638
imp 39639 89
all 39640
imp 39641 89
imp 39642 89
imp 39637 39643
imp 39644 89
* 2001 944
s 39646
= 850 39647
imp 39648 89
all 39649
imp 39650 89
* 1 39647
+ 39652 512
= 995 39653
imp 39654 89
all 39655
imp 39656 89
imp 39657 89
imp 39651 39658
imp 39659 89
= 665 39647
imp 39661 89
all 39662
imp 39663 89
+ 39652 112
= 995 39665
imp 39666 89
all 39667
imp 39668 89
imp 39669 89
imp 39664 39670
imp 39671 89
= 562 36732
imp 39673 89
all 39674
imp 39675 89
+ 36737 127
= 1002 39677
imp 39678 89
all 39679
imp 39680 89
imp 39681 89
imp 39676 39682
imp 39683 89
= 7 36732
imp 39685 89
all 39686
imp 39687 89
+ 36737 5
= 1002 39689
imp 39690 89
all 39691
imp 39692 89
imp 39693 89
imp 39688 39694
imp 39695 89
imp 39696 10308
imp 39684 39697
= 169 36759
imp 39699 89
all 39700
imp 39701 89
+ 36764 17
= 958 39703
imp 39704 89
all 39705
imp 39706 89
imp 39707 89
imp 39702 39708
imp 39709 89
imp 36784 104
imp 39710 39711
all 39712
= 169 39207
imp 39714 89
all 39715
imp 39716 89
+ 39212 17
= 738 39718
imp 39719 89
all 39720
imp 39721 89
imp 39722 89
imp 39717 39723
imp 39724 89
imp 39220 104
imp 39725 39726
all 39727
all 39728
= 808 462
imp 39730 89
all 39731
imp 39732 89
imp 39733 89
imp 460 39734
imp 39735 89
= 808 617
imp 39737 89
all 39738
imp 39739 89
imp 39740 89
imp 616 39741
imp 39742 89
imp 39743 104
imp 39736 39744
all 39745
all 39746
all 39747
spec 630 944 3885
spec 39748 937 39749
spec 39729 512 39750
spec 39713 17 39751
spec 39698 364 39752
= 562 8139
imp 39754 89
all 39755
imp 39756 89
+ 8144 127
= 1002 39758
imp 39759 89
all 39760
imp 39761 89
imp 39762 89
imp 39757 39763
imp 39764 89
= 665 37077
imp 39766 89
all 39767
imp 39768 89
+ 37082 112
= 2191 39770
imp 39771 89
all 39772
imp 39773 89
imp 39774 89
imp 39769 39775
imp 39776 89
* 39447 995
s 39778
= 7 39779
imp 39780 89
all 39781
imp 39782 89
* 1 39779
+ 39784 5
= 1002 39785
imp 39786 89
all 39787
imp 39788 89
imp 39789 89
imp 39783 39790
imp 39791 89
imp 39645 39792
imp 38961 39793
spec 37202 512 3885
spec 39794 17 39795
mp 38957 39796 3885
mp 39777 39797 3885
subst 39765 37145 512 37146 39798
mp 39672 39753 39799
mp 39660 39800 3885
subst 39645 17 364 39801 3885
mp 37090 39633 39802
mp 33843 3885 39803
intro 39804
gen 39805
mp 37058 37075 39806
intro 39807
dne 39808
mp 33722 3885 39809
intro 39810
gen 39811
mp 37027 37044 39812
intro 39813
dne 39814
mp 33614 3885 39815
intro 39816
gen 39817
mp 36996 37013 39818
intro 39819
dne 39820
intro 39821
= 169 1890
imp 39823 89
all 39824
imp 39825 89
+ 1895 17
= 974 39827
imp 39828 89
all 39829
imp 39830 89
imp 39831 89
imp 39826 39832
imp 39833 89
= 665 757
imp 39835 89
all 39836
imp 39837 89
* 283 768
s 39839
= 7 39840
imp 39841 89
all 39842
imp 39843 89
* 1 39840
+ 39845 5
= 775 39846
imp 39847 89
all 39848
imp 39849 89
imp 39850 89
imp 39844 39851
imp 39852 89
* 283 1018
s 39854
= 7 39855
imp 39856 89
all 39857
imp 39858 89
* 1 39855
+ 39860 5
= 974 39861
imp 39862 89
all 39863
imp 39864 89
imp 39865 89
imp 39859 39866
imp 39867 89
imp 39853 39868
imp 39838 39869
imp 13823 1522
imp 2617 39871
all 39872
spec 39873 5 3885
spec 39870 1 39874
mp 2061 39875 3885
mp 2380 39876 3885
subst 39834 5 39181 39186 39877
intro 39878
intro 39879
gen 39880
gen 39881
mp 36979 39822 39882
intro 39883
* 283 1253
s 39885
= 7 39886
imp 39887 89
all 39888
imp 39889 89
* 1 39886
+ 39891 5
= 1260 39892
imp 39893 89
all 39894
imp 39895 89
imp 39896 89
imp 39890 39897
imp 39898 89
* 283 981
s 39900
= 7 39901
imp 39902 89
all 39903
imp 39904 89
* 1 39901
+ 39906 5
= 937 39907
imp 39908 89
all 39909
imp 39910 89
imp 39911 89
imp 39905 39912
imp 39913 89
imp 39899 39914
imp 39838 39915
imp 14641 1560
imp 2617 39917
all 39918
spec 39919 5 3885
spec 39916 1 39920
mp 2061 39921 3885
mp 13823 39922 3885
subst 36509 5 39181 39186 39923
intro 39924
intro 39925
gen 39926
gen 39927
mp 36960 39884 39928
intro 39929
= 169 1102
imp 39931 89
all 39932
imp 39933 89
+ 1107 17
= 995 39935
imp 39936 89
all 39937
imp 39938 89
imp 39939 89
imp 39934 39940
imp 39941 89
* 283 2184
s 39943
= 7 39944
imp 39945 89
all 39946
imp 39947 89
* 1 39944
+ 39949 5
= 2191 39950
imp 39951 89
all 39952
imp 39953 89
imp 39954 89
imp 39948 39955
imp 39956 89
imp 39957 36469
imp 39838 39958
imp 15157 1011
imp 2617 39960
all 39961
spec 39962 5 3885
spec 39959 1 39963
mp 2061 39964 3885
mp 14641 39965 3885
subst 39942 5 39181 39186 39966
intro 39967
intro 39968
gen 39969
gen 39970
mp 36941 39930 39971
mp 2537 3885 39972
intro 39973
mp 33513 36920 39974
intro 39975
dne 39976
intro 39977
intro 39978
intro 39979
intro 39980
gen 39981
gen 39982
gen 39983
gen 39984
intro 39985
intro 39986
intro 39987
intro 39988
intro 39989
intro 39990
intro 39991
intro 39992
gen 39993
gen 39994
gen 39995
gen 39996
gen 39997
gen 39998
gen 39999
gen 40000
gen 40001
gen 40002
gen 40003
gen 40004
gen 40005
gen 40006
gen 40007
gen 40008
gen 40009
gen 40010
gen 40011
gen 40012
gen 40013
mp 2574 33512 40014
intro 40015
+ 283 5
+ 40017 1
= 40018 18
imp 40019 89
all 40020
imp 40021 89
+ 561 5
+ 40023 1
= 40024 135
imp 40025 89
all 40026
imp 40027 89
imp 40028 720
+ 563 5
+ 40030 1
= 40031 18
imp 40032 89
all 40033
imp 40034 89
= 818 17
imp 40036 89
all 40037
imp 40038 89
imp 40035 40039
all 40040
spec 166 168 3885
spec 40041 5 40042
spec 40029 1 40043
= 40018 2104
imp 40045 89
all 40046
imp 40047 89
+ 561 17
+ 40049 1
= 40050 721
imp 40051 89
all 40052
imp 40053 89
= 722 5
imp 40055 89
all 40056
imp 40057 89
= 40050 5
imp 40059 89
all 40060
imp 40061 89
imp 40058 40062
imp 40054 40063
+ 563 112
+ 40065 1
= 40066 17
imp 40067 89
all 40068
imp 40069 89
= 40066 5
imp 40071 89
all 40072
imp 40073 89
imp 108 40074
imp 40070 40075
all 40076
s 25
spec 125 169 3885
spec 40077 40078 40079
spec 40064 8 40080
= 169 40078
= 40017 1
imp 40083 40062
spec 110 169 3885
spec 40084 40078 40085
s 113
= 665 40087
spec 11 17 3885
spec 40088 1 40089
mp 40082 40086 40090
mp 40048 40081 40091
mp 2109 40092 3885
mp 40022 40044 40093
intro 40094
gen 40095
gen 40096
gen 40097
mp 2117 40016 40098
intro 40099
imp 204 89
spec 559 1 3885
spec 558 5 40102
mp 40101 40103 3885
mp 186 3885 40104
intro 40105
dne 40106
intro 40107
gen 40108
gen 40109
mp 2103 40100 40110
intro 40111
imp 29359 325
imp 761 40113
all 40114
all 40115
imp 699 28270
imp 511 40117
all 40118
all 40119
imp 40120 89
imp 40116 40121
imp 40122 89
imp 40123 89
all 40124
imp 40125 89
imp 40126 89
all 40127
imp 40128 89
= 169 563
imp 40130 89
all 40131
imp 40132 89
imp 40133 40117
all 40134
all 40135
imp 40136 89
imp 40116 40137
imp 40138 89
imp 40139 89
all 40140
imp 40141 89
imp 40142 89
all 40143
imp 40144 89
imp 40129 40145
all 40146
imp 22873 2081
all 40148
all 40149
imp 40150 89
imp 2065 40151
imp 40152 89
imp 40153 89
all 40154
imp 40155 89
imp 40156 89
all 40157
imp 40158 89
ind 40129
= 757 318
imp 40161 89
all 40162
imp 40163 89
imp 40164 89
imp 307 40165
imp 40166 89
imp 29530 40167
imp 919 40168
all 40169
all 40170
= 757 28206
imp 40172 89
all 40173
imp 40174 89
imp 40175 89
imp 28204 40176
imp 40177 89
imp 2401 40178
imp 22873 40179
all 40180
all 40181
imp 40182 89
imp 40171 40183
imp 40184 89
imp 40185 89
all 40186
imp 40187 89
spec 40157 364 3885
imp 699 699
imp 683 40190
all 40191
all 40192
* 28165 519
s 40194
= 7 40195
imp 40196 89
all 40197
imp 40198 89
* 1 40195
+ 40200 5
= 690 40201
imp 40202 89
all 40203
imp 40204 89
imp 40205 89
imp 40199 40206
imp 40207 89
imp 9723 40208
imp 22873 40209
all 40210
all 40211
imp 40212 89
imp 40193 40213
imp 40214 89
spec 40186 127 3885
gen 25245
gen 40217
mp 40193 3885 40218
= 169 17
imp 40220 89
all 40221
imp 40222 89
spec 181 5 3885
= 2 17
imp 40225 89
all 40226
imp 40227 89
= 665 0
imp 40229 89
all 40230
imp 40231 89
imp 97 9066
imp 40232 40233
spec 9079 0 9080
spec 40234 5 40235
mp 22873 40236 3885
spec 97 5 3885
mp 40228 40237 40238
mp 40223 40224 40239
intro 40240
dne 40241
intro 40242
intro 40243
gen 40244
gen 40245
mp 40212 40219 40246
intro 40247
mp 40215 40216 40248
intro 40249
mp 40188 40189 40250
intro 40251
mp 40159 40160 40252
imp 1522 325
imp 2617 40254
all 40255
all 40256
= 169 849
imp 40258 89
all 40259
imp 40260 89
imp 29530 2684
imp 40261 40262
all 40263
all 40264
imp 40265 89
imp 40257 40266
imp 40267 89
imp 40268 89
all 40269
imp 40270 89
imp 40271 89
all 40272
imp 40273 89
imp 14384 325
imp 28350 40275
all 40276
all 40277
= 169 2001
imp 40279 89
all 40280
imp 40281 89
imp 1541 28414
imp 40282 40283
all 40284
all 40285
imp 40286 89
imp 40278 40287
imp 40288 89
imp 40289 89
all 40290
imp 40291 89
imp 40292 89
all 40293
imp 40294 89
imp 10021 89
all 40296
imp 699 89
all 40298
imp 40299 89
imp 40167 89
all 40301
imp 40302 89
all 40303
spec 335 364 3885
spec 40304 127 40305
spec 40300 17 40306
imp 1560 325
imp 20661 40308
all 40309
all 40310
= 169 766
imp 40312 89
all 40313
imp 40314 89
imp 29359 28534
imp 40315 40316
all 40317
all 40318
imp 40319 89
imp 40311 40320
imp 40321 89
imp 40322 89
all 40323
imp 40324 89
imp 40325 89
all 40326
imp 40327 89
+ 1018 512
s 40329
* 40330 5
s 40331
= 665 40332
imp 40333 89
all 40334
imp 40335 89
* 1 40332
+ 40337 112
= 17 40338
imp 40339 89
all 40340
imp 40341 89
imp 40342 89
imp 40336 40343
imp 40344 89
+ 981 690
= 169 40346
imp 40347 89
all 40348
imp 40349 89
imp 528 325
imp 40350 40351
all 40352
all 40353
imp 40354 89
imp 40345 40355
imp 40356 89
imp 40357 89
all 40358
imp 40359 89
imp 40360 89
all 40361
+ 974 519
s 40363
* 40364 5
s 40365
= 665 40366
imp 40367 89
all 40368
imp 40369 89
* 1 40366
+ 40371 112
= 17 40372
imp 40373 89
all 40374
imp 40375 89
imp 40376 89
imp 40370 40377
imp 40378 89
+ 937 757
= 169 40380
imp 40381 89
all 40382
imp 40383 89
imp 40384 700
all 40385
all 40386
imp 40387 89
imp 40379 40388
imp 40389 89
imp 40390 89
all 40391
imp 40392 89
imp 40393 89
all 40394
imp 40395 89
imp 29530 325
imp 683 40397
all 40398
all 40399
imp 40400 89
imp 679 40401
imp 40402 89
imp 40403 89
all 40404
imp 40405 89
imp 40406 89
all 40407
imp 40408 89
all 40409
+ 519 112
= 1018 692
imp 40412 89
all 40413
imp 40414 89
imp 40415 89
imp 689 40416
imp 40417 89
imp 40418 325
imp 683 40419
all 40420
all 40421
imp 40422 89
imp 679 40423
imp 40424 89
imp 40425 89
all 40426
imp 40427 89
imp 40428 89
all 40429
imp 40430 89
all 40431
all 40432
spec 715 17 3885
spec 40433 5 40434
spec 40410 40411 40435
spec 40396 1 40436
imp 14353 325
imp 28666 40438
all 40439
all 40440
= 169 1968
imp 40442 89
all 40443
imp 40444 89
imp 1522 28730
imp 40445 40446
all 40447
all 40448
imp 40449 89
imp 40441 40450
imp 40451 89
imp 40452 89
all 40453
imp 40454 89
imp 40455 89
all 40456
imp 40457 89
imp 1011 325
imp 28792 40459
all 40460
all 40461
= 169 1970
imp 40463 89
all 40464
imp 40465 89
imp 14384 28856
imp 40466 40467
all 40468
all 40469
imp 40470 89
imp 40462 40471
imp 40472 89
imp 40473 89
all 40474
imp 40475 89
imp 40476 89
all 40477
imp 40478 89
imp 14353 29545
imp 28666 40480
all 40481
all 40482
= 364 28723
imp 40484 89
all 40485
imp 40486 89
imp 40487 89
imp 28721 40488
imp 40489 89
imp 1522 40490
imp 40445 40491
all 40492
all 40493
imp 40494 89
imp 40483 40495
imp 40496 89
imp 40497 89
all 40498
imp 40499 89
spec 40477 5 3885
spec 40498 1 3885
= 665 40380
imp 40503 89
all 40504
imp 40505 89
= 7 9887
imp 40507 89
all 40508
imp 40509 89
+ 9892 5
= 690 40511
imp 40512 89
all 40513
imp 40514 89
imp 40515 89
imp 40510 40516
imp 40517 89
imp 40518 624
imp 40506 40519
+ 944 1018
= 169 40521
imp 40522 89
all 40523
imp 40524 89
imp 29530 2401
imp 40525 40526
all 40527
spec 40528 5 3885
spec 40520 1 40529
+ 981 1
= 40531 40346
imp 40532 89
all 40533
imp 40534 89
= 665 937
imp 40536 89
all 40537
imp 40538 89
+ 937 1
= 40540 5
imp 40541 89
all 40542
imp 40543 89
imp 40544 9066
imp 40539 40545
spec 9079 974 9080
spec 40546 40363 40547
mp 20661 40548 3885
= 40363 40363
spec 40533 519 3885
refl 40363
law 40552
mp 40550 40551 40553
intro 40554
mp 40535 40549 40555
mp 40350 40530 40556
imp 36469 40518
imp 40539 40558
imp 1011 29530
imp 28792 40560
all 40561
spec 40562 5 3885
spec 40559 1 40563
mp 20661 40564 3885
mp 1560 40565 3885
mp 528 40557 40566
intro 40567
intro 40568
gen 40569
gen 40570
mp 40311 3885 40571
= 5 519
imp 40573 89
* 20293 512
s 40575
= 7 40576
imp 40577 89
all 40578
imp 40579 89
* 1 40576
+ 40581 5
= 519 40582
imp 40583 89
all 40584
imp 40585 89
imp 40586 89
imp 40580 40587
imp 40588 89
= 20294 40346
imp 40590 89
all 40591
imp 40592 89
+ 937 112
s 40594
+ 40595 1
= 40596 40380
imp 40597 89
all 40598
imp 40599 89
* 40595 519
s 40601
= 7 40602
imp 40603 89
all 40604
imp 40605 89
* 1 40602
+ 40607 5
= 690 40608
imp 40609 89
all 40610
imp 40611 89
imp 40612 89
imp 40606 40613
imp 40614 89
* 40595 127
s 40616
= 7 40617
imp 40618 89
all 40619
imp 40620 89
* 1 40617
+ 40622 5
= 364 40623
imp 40624 89
all 40625
imp 40626 89
imp 40627 89
imp 40621 40628
imp 40629 89
imp 40615 40630
imp 40600 40631
spec 40528 20266 3885
spec 40632 1 40633
+ 17 981
s 40635
+ 40636 1
= 40637 40346
imp 40638 89
all 40639
imp 40640 89
= 20294 40636
imp 40642 89
all 40643
imp 40644 89
+ 112 937
s 40646
= 40596 40647
imp 40648 89
all 40649
imp 40650 89
+ 40647 1
= 40652 5
imp 40653 89
all 40654
imp 40655 89
= 40596 5
imp 40657 89
all 40658
imp 40659 89
imp 40656 40660
imp 40651 40661
+ 944 127
s 40663
+ 40664 1
= 40665 17
imp 40666 89
all 40667
imp 40668 89
= 40665 5
imp 40670 89
all 40671
imp 40672 89
imp 108 40673
imp 40669 40674
all 40675
+ 5 974
s 40677
s 20266
spec 125 40679 3885
spec 40676 40678 40680
spec 40662 40363 40681
= 40679 40678
= 20293 1
imp 40684 40660
spec 110 40679 3885
spec 40685 40678 40686
+ 51 40677
= 1 40636
= 40636 1
+ 40677 51
+ 40635 51
= 40692 1
+ 51 974
+ 5 40694
+ 17 216
+ 51 25
= 40696 40697
+ 112 8
+ 5 113
= 40699 40700
all 40701
spec 34 5 3885
spec 40702 51 40703
spec 40698 974 40704
+ 974 51
+ 5 40706
+ 981 51
+ 17 40708
= 40709 25
+ 1 981
= 40531 40711
spec 15 974 3885
spec 40712 51 40713
refl 40707
law 40715
subst 40710 40706 40694 40714 40716
+ 40635 1
+ 17 40531
= 40718 40719
= 159 40699
all 40721
spec 23 5 3885
spec 40722 974 40723
spec 40720 51 40724
subst 40693 40707 40695 40717 40725
subst 40693 40695 40688 40705 40726
= 1 40692
+ 40677 0
s 40729
+ 40635 0
s 40731
= 40732 193
add0 40677
law 40734
refl 40730
law 40736
subst 40733 40729 40677 40735 40737
addS 40677 0
law 40739
subst 40693 40730 40678 40738 40740
refl 40691
law 40742
subst 40728 40691 40678 40741 40743
subst 40690 40691 40688 40727 40744
refl 40678
law 40746
subst 40689 40678 40688 40745 40747
= 20293 193
spec 40712 5 40713
refl 40679
law 40751
subst 40749 20266 40677 40750 40752
subst 40684 40678 40691 40744 40753
subst 40684 40691 40688 40727 40754
subst 40684 40688 40678 40748 40755
mp 40683 40687 40756
mp 40645 40682 40757
+ 690 981
+ 40759 1
= 40760 40346
imp 40761 89
all 40762
imp 40763 89
= 40637 40759
imp 40765 89
all 40766
imp 40767 89
+ 757 937
= 40652 40769
imp 40770 89
all 40771
imp 40772 89
+ 40769 1
= 40774 5
imp 40775 89
all 40776
imp 40777 89
imp 40778 40656
imp 40773 40779
+ 127 944
s 40781
+ 40782 1
= 40783 17
imp 40784 89
all 40785
imp 40786 89
= 40783 5
imp 40788 89
all 40789
imp 40790 89
imp 108 40791
imp 40787 40792
all 40793
+ 519 974
spec 125 40678 3885
spec 40794 40795 40796
spec 40780 40363 40797
= 40531 981
imp 40799 89
all 40800
imp 40801 89
+ 757 5
= 40652 40803
imp 40804 89
all 40805
imp 40806 89
imp 40544 40807
imp 39838 40808
= 722 20174
imp 40810 89
all 40811
imp 40812 89
imp 108 40813
imp 8769 40814
all 40815
= 818 112
imp 40817 89
all 40818
imp 40819 89
+ 364 17
s 40821
+ 40822 1
= 40823 135
imp 40824 89
all 40825
imp 40826 89
imp 108 40827
imp 40820 40828
all 40829
all 40830
spec 731 5 3885
spec 40831 519 40832
spec 40816 974 40833
spec 40809 974 40834
mp 2061 40835 3885
spec 92 974 3885
mp 40802 40836 40837
mp 40768 40798 40838
= 40795 40363
= 40759 1
imp 40841 40778
spec 110 40795 3885
spec 40842 40363 40843
= 1 40346
spec 40712 519 40713
subst 40845 40363 40795 40846 40553
mp 40840 40844 40847
mp 40764 40839 40848
mp 40641 40758 40849
mp 40593 40634 40850
* 283 974
s 40852
= 7 40853
imp 40854 89
all 40855
imp 40856 89
* 1 40853
+ 40858 5
= 981 40859
imp 40860 89
all 40861
imp 40862 89
imp 40863 89
imp 40857 40864
imp 40865 89
imp 40866 40615
imp 39838 40867
* 28803 690
s 40869
= 7 40870
imp 40871 89
all 40872
imp 40873 89
* 1 40870
+ 40875 5
= 757 40876
imp 40877 89
all 40878
imp 40879 89
imp 40880 89
imp 40874 40881
imp 40882 89
imp 14384 40883
imp 2617 40884
all 40885
spec 40886 5 3885
spec 40868 1 40887
mp 2061 40888 3885
mp 29359 40889 3885
mp 40589 40851 40890
intro 40891
= 25 690
imp 40893 89
all 40894
imp 40895 89
imp 4685 89
imp 40897 9066
imp 121 40898
spec 210 5 3885
spec 40899 519 40900
spec 20611 519 20612
mp 40315 40902 3885
mp 40896 40901 40903
mp 40574 40904 3885
mp 2061 40892 40905
mp 28534 3885 40906
intro 40907
+ 937 5
s 40909
* 40910 127
s 40911
= 169 40912
imp 40913 89
all 40914
imp 40915 89
* 1 40912
+ 40917 17
= 364 40918
imp 40919 89
all 40920
imp 40921 89
imp 40922 89
imp 40916 40923
imp 40924 89
subst 6077 5 519 3885 6205
s 40380
* 40927 127
s 40928
= 7 40929
imp 40930 89
all 40931
imp 40932 89
* 1 40929
+ 40934 5
= 364 40935
imp 40936 89
all 40937
imp 40938 89
imp 40939 89
imp 40933 40940
imp 40941 89
* 766 1018
s 40943
= 7 40944
imp 40945 89
all 40946
imp 40947 89
* 1 40944
+ 40949 5
= 974 40950
imp 40951 89
all 40952
imp 40953 89
imp 40954 89
imp 40948 40955
imp 40956 89
= 818 40944
imp 40958 89
all 40959
imp 40960 89
+ 40949 364
= 974 40962
imp 40963 89
all 40964
imp 40965 89
imp 40966 89
imp 40961 40967
imp 40968 89
= 850 20759
imp 40970 89
all 40971
imp 40972 89
+ 20764 512
= 981 40974
imp 40975 89
all 40976
imp 40977 89
imp 40978 89
imp 40973 40979
imp 40980 89
= 7 20759
imp 40982 89
all 40983
imp 40984 89
+ 20764 5
= 981 40986
imp 40987 89
all 40988
imp 40989 89
imp 40990 89
imp 40985 40991
imp 40992 89
= 364 1
imp 40993 40994
imp 40981 40995
= 169 20774
imp 40997 89
all 40998
imp 40999 89
+ 20779 17
= 937 41001
imp 41002 89
all 41003
imp 41004 89
imp 41005 89
imp 41000 41006
imp 41007 89
imp 20787 104
imp 41008 41009
all 41010
spec 39409 519 39430
spec 41011 127 41012
spec 40996 1 41013
mp 40969 41014 3885
subst 39445 5 519 3885 3885
mp 40957 41015 41016
subst 40942 127 1 41017 3885
subst 40925 519 5 40926 41018
mp 28534 3885 41019
intro 41020
mp 40574 40908 41021
intro 41022
dne 41023
intro 41024
intro 41025
gen 41026
gen 41027
mp 40319 40572 41028
intro 41029
mp 40322 40502 41030
intro 41031
mp 40500 40501 41032
intro 41033
intro 41034
mp 40354 3885 3885
intro 41036
intro 41037
mp 40356 3885 41038
intro 41039
dne 41040
mp 40354 41035 41041
intro 41042
mp 40345 3885 3885
intro 41044
intro 41045
mp 40356 3885 41046
intro 41047
dne 41048
mp 40345 41043 41049
intro 41050
mp 40357 41051 3885
mp 40479 3885 41052
intro 41053
gen 41054
mp 40359 3885 41055
intro 41056
dne 41057
mp 40458 3885 41058
intro 41059
gen 41060
mp 40362 40437 41061
intro 41062
dne 41063
mp 40328 3885 41064
intro 41065
gen 41066
mp 40297 40307 41067
intro 41068
dne 41069
intro 41070
mp 40120 3885 3885
intro 41072
intro 41073
mp 40122 3885 41074
intro 41075
dne 41076
mp 40120 41071 41077
intro 41078
mp 40116 3885 3885
intro 41080
intro 41081
mp 40122 3885 41082
intro 41083
dne 41084
mp 40116 41079 41085
intro 41086
mp 40123 41087 3885
mp 40295 3885 41088
intro 41089
gen 41090
mp 40125 3885 41091
intro 41092
dne 41093
mp 40274 3885 41094
intro 41095
gen 41096
mp 40128 3885 41097
intro 41098
dne 41099
intro 41100
gen 41101
mp 40147 40253 41102
spec 40129 1 41103
gen 41104
gen 41105
gen 41106
gen 41107
gen 41108
gen 41109
mp 2099 40112 41110
intro 41111
* 849 5
s 41113
= 818 41114
imp 41115 89
all 41116
imp 41117 89
* 1 41114
+ 41119 364
= 17 41120
imp 41121 89
all 41122
imp 41123 89
imp 41124 89
imp 41118 41125
imp 41126 89
imp 2061 40308
all 41128
all 41129
imp 41130 89
imp 41127 41131
imp 41132 89
imp 41133 89
all 41134
imp 41135 89
imp 41136 89
all 41137
* 2001 5
s 41139
= 665 41140
imp 41141 89
all 41142
imp 41143 89
* 1 41140
+ 41145 112
= 17 41146
imp 41147 89
all 41148
imp 41149 89
imp 41150 89
imp 41144 41151
imp 41152 89
imp 761 40438
all 41154
all 41155
imp 41156 89
imp 41153 41157
imp 41158 89
imp 41159 89
all 41160
imp 41161 89
imp 41162 89
all 41163
imp 41164 89
imp 683 40459
all 41166
all 41167
imp 41168 89
imp 679 41169
imp 41170 89
imp 41171 89
all 41172
imp 41173 89
imp 41174 89
all 41175
imp 41176 89
all 41177
= 958 692
imp 41179 89
all 41180
imp 41181 89
imp 41182 89
imp 689 41183
imp 41184 89
imp 41185 325
imp 683 41186
all 41187
all 41188
imp 41189 89
imp 679 41190
imp 41191 89
imp 41192 89
all 41193
imp 41194 89
imp 41195 89
all 41196
imp 41197 89
all 41198
all 41199
spec 715 757 3885
spec 41200 690 41201
spec 41178 112 41202
spec 41165 17 41203
= 562 4332
imp 41205 89
all 41206
imp 41207 89
imp 41208 26322
all 41209
all 41210
all 41211
all 41212
* 3156 364
s 41214
= 3170 41215
imp 41216 89
all 41217
imp 41218 89
* 1 41215
+ 41220 1018
= 512 41221
imp 41222 89
all 41223
imp 41224 89
imp 41225 89
imp 41219 41226
imp 41227 89
* 3156 112
s 41229
= 1969 41230
imp 41231 89
all 41232
imp 41233 89
* 1 41230
+ 41235 757
= 127 41236
imp 41237 89
all 41238
imp 41239 89
imp 41240 89
imp 41234 41241
imp 41242 89
* 3156 5
s 41244
= 767 41245
imp 41246 89
all 41247
imp 41248 89
* 1 41245
+ 41250 690
= 17 41251
imp 41252 89
all 41253
imp 41254 89
imp 41255 89
imp 41249 41256
imp 41257 89
imp 41258 89
imp 41243 41259
imp 41260 89
imp 41261 89
imp 41228 41262
imp 41263 89
imp 41264 89
imp 41213 41265
imp 41266 89
imp 41267 89
all 41268
imp 41269 89
imp 41270 89
all 41271
imp 41272 89
imp 41273 89
all 41274
imp 41275 89
imp 41276 89
all 41277
imp 41278 89
imp 41279 89
all 41280
imp 41281 89
imp 41282 89
all 41283
imp 41284 89
= 562 5511
imp 41286 89
all 41287
imp 41288 89
imp 6521 1944
imp 41290 89
imp 41291 89
imp 735 41292
imp 41293 89
imp 1609 41294
imp 1594 41295
imp 1579 41296
imp 41289 41297
all 41298
all 41299
all 41300
all 41301
* 3141 364
s 41303
= 3157 41304
imp 41305 89
all 41306
imp 41307 89
* 1 41304
+ 41309 974
= 512 41310
imp 41311 89
all 41312
imp 41313 89
imp 41314 89
imp 41308 41315
imp 41316 89
* 3141 112
s 41318
= 3170 41319
imp 41320 89
all 41321
imp 41322 89
* 1 41319
+ 41324 1018
= 127 41325
imp 41326 89
all 41327
imp 41328 89
imp 41329 89
imp 41323 41330
imp 41331 89
* 3141 5
s 41333
= 1969 41334
imp 41335 89
all 41336
imp 41337 89
* 1 41334
+ 41339 757
= 17 41340
imp 41341 89
all 41342
imp 41343 89
imp 41344 89
imp 41338 41345
imp 41346 89
imp 41347 89
imp 41332 41348
imp 41349 89
imp 41350 89
imp 41317 41351
imp 41352 89
imp 41353 89
imp 41302 41354
imp 41355 89
imp 41356 89
all 41357
imp 41358 89
imp 41359 89
all 41360
imp 41361 89
imp 41362 89
all 41363
imp 41364 89
imp 41365 89
all 41366
imp 41367 89
imp 41368 89
all 41369
imp 41370 89
imp 41371 89
all 41372
imp 41373 89
* 766 5
s 41375
= 850 41376
imp 41377 89
all 41378
imp 41379 89
* 1 41376
+ 41381 512
= 17 41382
imp 41383 89
all 41384
imp 41385 89
imp 41386 89
imp 41380 41387
imp 41388 89
imp 2617 40308
all 41390
all 41391
imp 41392 89
imp 41389 41393
imp 41394 89
imp 41395 89
all 41396
imp 41397 89
imp 41398 89
all 41399
* 1968 5
s 41401
= 665 41402
imp 41403 89
all 41404
imp 41405 89
* 1 41402
+ 41407 112
= 17 41408
imp 41409 89
all 41410
imp 41411 89
imp 41412 89
imp 41406 41413
imp 41414 89
imp 28350 40438
all 41416
all 41417
imp 41418 89
imp 41415 41419
imp 41420 89
imp 41421 89
all 41422
imp 41423 89
imp 41424 89
all 41425
imp 41426 89
spec 41178 364 41202
spec 41427 112 41428
= 562 5956
imp 41430 89
all 41431
imp 41432 89
imp 6666 1944
imp 41434 89
imp 41435 89
imp 735 41436
imp 41437 89
imp 1609 41438
imp 1594 41439
imp 1579 41440
imp 41433 41441
all 41442
all 41443
all 41444
all 41445
* 3982 364
s 41447
= 3219 41448
imp 41449 89
all 41450
imp 41451 89
* 1 41448
+ 41453 981
= 512 41454
imp 41455 89
all 41456
imp 41457 89
imp 41458 89
imp 41452 41459
imp 41460 89
* 3982 112
s 41462
= 3157 41463
imp 41464 89
all 41465
imp 41466 89
* 1 41463
+ 41468 974
= 127 41469
imp 41470 89
all 41471
imp 41472 89
imp 41473 89
imp 41467 41474
imp 41475 89
* 3982 5
s 41477
= 3170 41478
imp 41479 89
all 41480
imp 41481 89
* 1 41478
+ 41483 1018
= 17 41484
imp 41485 89
all 41486
imp 41487 89
imp 41488 89
imp 41482 41489
imp 41490 89
imp 41491 89
imp 41476 41492
imp 41493 89
imp 41494 89
imp 41461 41495
imp 41496 89
imp 41497 89
imp 41446 41498
imp 41499 89
imp 41500 89
all 41501
imp 41502 89
imp 41503 89
all 41504
imp 41505 89
imp 41506 89
all 41507
imp 41508 89
imp 41509 89
all 41510
imp 41511 89
imp 41512 89
all 41513
imp 41514 89
imp 41515 89
all 41516
imp 41517 89
= 562 6535
imp 41519 89
all 41520
imp 41521 89
imp 41522 2608
all 41523
all 41524
all 41525
all 41526
* 1950 364
s 41528
= 4057 41529
imp 41530 89
all 41531
imp 41532 89
* 1 41529
+ 41534 937
= 512 41535
imp 41536 89
all 41537
imp 41538 89
imp 41539 89
imp 41533 41540
imp 41541 89
* 1950 112
s 41543
= 3219 41544
imp 41545 89
all 41546
imp 41547 89
* 1 41544
+ 41549 981
= 127 41550
imp 41551 89
all 41552
imp 41553 89
imp 41554 89
imp 41548 41555
imp 41556 89
* 1950 5
s 41558
= 3157 41559
imp 41560 89
all 41561
imp 41562 89
* 1 41559
+ 41564 974
= 17 41565
imp 41566 89
all 41567
imp 41568 89
imp 41569 89
imp 41563 41570
imp 41571 89
imp 41572 89
imp 41557 41573
imp 41574 89
imp 41575 89
imp 41542 41576
imp 41577 89
imp 41578 89
imp 41527 41579
imp 41580 89
imp 41581 89
all 41582
imp 41583 89
imp 41584 89
all 41585
imp 41586 89
imp 41587 89
all 41588
imp 41589 89
imp 41590 89
all 41591
imp 41592 89
imp 41593 89
all 41594
imp 41595 89
imp 41596 89
all 41597
imp 41598 89
imp 40311 89
imp 2017 41600
imp 41601 89
imp 41602 89
all 41603
imp 41604 89
imp 41605 89
all 41606
= 665 41245
imp 41608 89
all 41609
imp 41610 89
+ 41250 112
= 17 41612
imp 41613 89
all 41614
imp 41615 89
imp 41616 89
imp 41611 41617
imp 41618 89
imp 40441 89
imp 41619 41620
imp 41621 89
imp 41622 89
all 41623
imp 41624 89
imp 41625 89
all 41626
imp 41627 89
spec 41178 519 41202
spec 41628 127 41629
= 562 6680
imp 41631 89
all 41632
imp 41633 89
imp 41634 28341
all 41635
all 41636
all 41637
all 41638
* 4332 364
s 41640
= 4219 41641
imp 41642 89
all 41643
imp 41644 89
* 1 41641
+ 41646 944
= 512 41647
imp 41648 89
all 41649
imp 41650 89
imp 41651 89
imp 41645 41652
imp 41653 89
* 4332 112
s 41655
= 4057 41656
imp 41657 89
all 41658
imp 41659 89
* 1 41656
+ 41661 937
= 127 41662
imp 41663 89
all 41664
imp 41665 89
imp 41666 89
imp 41660 41667
imp 41668 89
* 4332 5
s 41670
= 3219 41671
imp 41672 89
all 41673
imp 41674 89
* 1 41671
+ 41676 981
= 17 41677
imp 41678 89
all 41679
imp 41680 89
imp 41681 89
imp 41675 41682
imp 41683 89
imp 41684 89
imp 41669 41685
imp 41686 89
imp 41687 89
imp 41654 41688
imp 41689 89
imp 41690 89
imp 41639 41691
imp 41692 89
imp 41693 89
all 41694
imp 41695 89
imp 41696 89
all 41697
imp 41698 89
imp 41699 89
all 41700
imp 41701 89
imp 41702 89
all 41703
imp 41704 89
imp 41705 89
all 41706
imp 41707 89
imp 41708 89
all 41709
imp 41710 89
= 562 6814
imp 41712 89
all 41713
imp 41714 89
imp 41715 28467
all 41716
all 41717
all 41718
all 41719
* 5511 364
s 41721
= 4379 41722
imp 41723 89
all 41724
imp 41725 89
* 1 41722
+ 41727 995
= 512 41728
imp 41729 89
all 41730
imp 41731 89
imp 41732 89
imp 41726 41733
imp 41734 89
* 5511 112
s 41736
= 4219 41737
imp 41738 89
all 41739
imp 41740 89
* 1 41737
+ 41742 944
= 127 41743
imp 41744 89
all 41745
imp 41746 89
imp 41747 89
imp 41741 41748
imp 41749 89
* 5511 5
s 41751
= 4057 41752
imp 41753 89
all 41754
imp 41755 89
* 1 41752
+ 41757 937
= 17 41758
imp 41759 89
all 41760
imp 41761 89
imp 41762 89
imp 41756 41763
imp 41764 89
imp 41765 89
imp 41750 41766
imp 41767 89
imp 41768 89
imp 41735 41769
imp 41770 89
imp 41771 89
imp 41720 41772
imp 41773 89
imp 41774 89
all 41775
imp 41776 89
imp 41777 89
all 41778
imp 41779 89
imp 41780 89
all 41781
imp 41782 89
imp 41783 89
all 41784
imp 41785 89
imp 41786 89
all 41787
imp 41788 89
imp 41789 89
all 41790
imp 41791 89
imp 7312 19558
imp 41793 89
imp 41794 89
imp 735 41795
imp 41796 89
imp 1609 41797
imp 1594 41798
imp 29199 41799
imp 41634 41800
all 41801
all 41802
all 41803
all 41804
= 974 41647
imp 41806 89
all 41807
imp 41808 89
imp 41809 89
imp 41645 41810
imp 41811 89
imp 41812 41688
imp 41813 89
imp 41814 89
imp 41805 41815
imp 41816 89
imp 41817 89
all 41818
imp 41819 89
imp 41820 89
all 41821
imp 41822 89
imp 41823 89
all 41824
imp 41825 89
imp 41826 89
all 41827
imp 41828 89
imp 41829 89
all 41830
imp 41831 89
spec 41790 364 3885
imp 2166 19397
imp 41834 89
imp 41835 89
imp 735 41836
imp 41837 89
imp 1609 41838
imp 1594 41839
imp 1628 41840
imp 41522 41841
all 41842
all 41843
all 41844
all 41845
* 1950 757
s 41847
= 4057 41848
imp 41849 89
all 41850
imp 41851 89
* 1 41848
+ 41853 937
= 1018 41854
imp 41855 89
all 41856
imp 41857 89
imp 41858 89
imp 41852 41859
imp 41860 89
imp 41861 41576
imp 41862 89
imp 41863 89
imp 41846 41864
imp 41865 89
imp 41866 89
all 41867
imp 41868 89
imp 41869 89
all 41870
imp 41871 89
imp 41872 89
all 41873
imp 41874 89
imp 41875 89
all 41876
imp 41877 89
spec 41830 127 3885
imp 6666 19272
imp 41880 89
imp 41881 89
imp 735 41882
imp 41883 89
imp 1609 41884
imp 29334 41885
imp 14088 41886
imp 41433 41887
all 41888
all 41889
all 41890
all 41891
* 3982 690
s 41893
= 3219 41894
imp 41895 89
all 41896
imp 41897 89
* 1 41894
+ 41899 981
= 757 41900
imp 41901 89
all 41902
imp 41903 89
imp 41904 89
imp 41898 41905
imp 41906 89
= 519 41469
imp 41908 89
all 41909
imp 41910 89
imp 41911 89
imp 41467 41912
imp 41913 89
imp 41914 41492
imp 41915 89
imp 41916 89
imp 41907 41917
imp 41918 89
imp 41919 89
imp 41892 41920
imp 41921 89
imp 41922 89
all 41923
imp 41924 89
imp 41925 89
all 41926
imp 41927 89
imp 41928 89
all 41929
imp 41930 89
spec 41876 112 3885
imp 6521 19107
imp 41933 89
imp 41934 89
imp 735 41935
imp 41936 89
imp 1609 41937
imp 2495 41938
imp 2483 41939
imp 41289 41940
all 41941
all 41942
all 41943
all 41944
* 3141 519
s 41946
= 3157 41947
imp 41948 89
all 41949
imp 41950 89
* 1 41947
+ 41952 974
= 690 41953
imp 41954 89
all 41955
imp 41956 89
imp 41957 89
imp 41951 41958
imp 41959 89
= 3170 41304
imp 41961 89
all 41962
imp 41963 89
+ 41309 1018
= 512 41965
imp 41966 89
all 41967
imp 41968 89
imp 41969 89
imp 41964 41970
imp 41971 89
imp 41972 41348
imp 41973 89
imp 41974 89
imp 41960 41975
imp 41976 89
imp 41977 89
imp 41945 41978
imp 41979 89
imp 41980 89
all 41981
imp 41982 89
imp 41983 89
all 41984
imp 41985 89
spec 41929 17 3885
imp 5639 18978
imp 41988 89
imp 41989 89
imp 735 41990
imp 41991 89
imp 29505 41992
imp 10006 41993
imp 9991 41994
imp 41208 41995
all 41996
all 41997
all 41998
all 41999
* 3156 512
s 42001
= 3170 42002
imp 42003 89
all 42004
imp 42005 89
* 1 42002
+ 42007 1018
= 519 42008
imp 42009 89
all 42010
imp 42011 89
imp 42012 89
imp 42006 42013
imp 42014 89
* 3156 127
s 42016
= 1969 42017
imp 42018 89
all 42019
imp 42020 89
* 1 42017
+ 42022 757
= 364 42023
imp 42024 89
all 42025
imp 42026 89
imp 42027 89
imp 42021 42028
imp 42029 89
= 112 41251
imp 42031 89
all 42032
imp 42033 89
imp 42034 89
imp 41249 42035
imp 42036 89
imp 42037 89
imp 42030 42038
imp 42039 89
imp 42040 89
imp 42015 42041
imp 42042 89
imp 42043 89
imp 42000 42044
imp 42045 89
imp 42046 89
all 42047
imp 42048 89
spec 41984 5 3885
spec 42047 1 3885
imp 1011 2401
imp 20661 42052
all 42053
all 42054
imp 973 699
imp 20661 42056
all 42057
all 42058
imp 6952 12295
= 512 1002
imp 11338 42061
imp 6959 42062
imp 11338 11337
imp 34368 42064
imp 11338 11704
imp 34373 42066
= 757 193
= 4219 787
imp 42069 89
all 42070
imp 42071 89
+ 793 944
= 792 42073
imp 42074 89
all 42075
imp 42076 89
imp 42077 89
imp 42072 42078
imp 42079 89
= 3219 1087
imp 42081 89
all 42082
imp 42083 89
+ 1092 981
= 958 42085
imp 42086 89
all 42087
imp 42088 89
imp 42089 89
imp 42084 42090
imp 42091 89
imp 42092 89
imp 1449 42093
imp 42094 89
imp 42095 89
imp 1437 42096
imp 42097 89
imp 42098 89
imp 1425 42099
imp 42100 89
imp 42101 89
imp 1413 42102
imp 42103 89
imp 42104 89
imp 42080 42105
imp 42106 89
imp 42107 89
imp 37554 42108
imp 42109 89
imp 42110 89
imp 28970 42111
imp 42112 89
imp 42113 89
all 42114
imp 42115 89
imp 42116 89
all 42117
imp 42118 89
imp 42119 89
all 42120
imp 42121 89
imp 42068 42122
imp 34375 42123
all 42124
all 42125
imp 42126 89
imp 42067 42127
imp 42128 89
imp 42129 89
imp 42065 42130
imp 42131 89
imp 42132 89
imp 42063 42133
imp 42134 89
imp 42135 89
imp 42060 42136
imp 42137 89
imp 13933 1381
all 42139
all 42140
all 42141
all 42142
imp 5639 14063
imp 42144 89
imp 42145 89
imp 735 42146
imp 42147 89
imp 13974 42148
imp 13962 42149
imp 7944 42150
imp 13950 42151
all 42152
all 42153
all 42154
all 42155
= 1 766
imp 12300 42157
= 757 51
imp 6952 3966
imp 42159 42160
= 757 742
imp 6952 191
imp 42162 42163
= 747 1018
imp 42165 89
all 42166
imp 42167 89
imp 6952 752
imp 42168 42169
= 974 6
= 1018 193
= 7 1002
imp 42173 89
all 42174
imp 42175 89
= 4379 2367
imp 42177 89
all 42178
imp 42179 89
+ 2372 995
= 768 42181
imp 42182 89
all 42183
imp 42184 89
imp 42185 89
imp 42180 42186
imp 42187 89
imp 42188 8669
imp 42189 89
imp 42190 89
imp 42176 42191
imp 42192 89
imp 42193 89
imp 29088 42194
imp 42195 89
imp 42196 89
all 42197
imp 42198 89
imp 42199 89
all 42200
imp 42201 89
imp 42202 89
all 42203
imp 42204 89
imp 42172 42205
imp 42171 42206
all 42207
all 42208
imp 42209 89
imp 42170 42210
imp 42211 89
imp 42212 89
imp 42164 42213
imp 42214 89
imp 42215 89
imp 42161 42216
imp 42217 89
imp 42218 89
imp 42158 42219
imp 42220 89
imp 15003 29530
imp 28666 42222
all 42223
all 42224
imp 14320 528
imp 28666 42226
all 42227
all 42228
imp 14353 9723
imp 28666 42230
all 42231
all 42232
* 3156 17
s 42234
= 7 42235
imp 42236 89
all 42237
imp 42238 89
* 1 42235
+ 42240 5
= 112 42241
imp 42242 89
all 42243
imp 42244 89
imp 42245 89
imp 42239 42246
imp 42247 89
imp 5639 10122
imp 42249 89
imp 42250 89
imp 735 42251
imp 42252 89
imp 10021 42253
imp 10006 42254
imp 9991 42255
imp 41208 42256
all 42257
all 42258
all 42259
all 42260
imp 42248 42261
imp 42030 42262
imp 42015 42263
imp 42233 42264
imp 42229 42265
imp 42225 42266
imp 42221 42267
imp 42156 42268
= 562 1002
imp 42270 89
all 42271
imp 42272 89
imp 6521 14590
imp 42274 89
imp 42275 89
imp 735 42276
imp 42277 89
imp 14477 42278
imp 14465 42279
imp 14453 42280
imp 42273 42281
all 42282
all 42283
all 42284
all 42285
imp 12451 734
= 1018 51
imp 42288 740
= 1018 742
imp 42290 744
= 747 974
imp 42292 89
all 42293
imp 42294 89
imp 42295 753
= 981 6
= 169 958
imp 42298 89
all 42299
imp 42300 89
= 7 958
imp 42302 89
all 42303
imp 42304 89
= 5558 770
imp 42306 89
all 42307
imp 42308 89
+ 776 1002
= 775 42310
imp 42311 89
all 42312
imp 42313 89
imp 42314 89
imp 42309 42315
imp 42316 89
imp 42317 878
imp 42318 89
imp 42319 89
imp 42305 42320
imp 42321 89
imp 42322 89
imp 42301 42323
imp 42324 89
imp 42325 89
all 42326
imp 42327 89
imp 42328 89
all 42329
imp 42330 89
imp 42331 89
all 42332
imp 42333 89
imp 756 42334
imp 42297 42335
all 42336
all 42337
imp 42338 89
imp 42296 42339
imp 42340 89
imp 42341 89
imp 42291 42342
imp 42343 89
imp 42344 89
imp 42289 42345
imp 42346 89
imp 42347 89
imp 42287 42348
imp 42349 89
imp 934 1541
imp 28792 42351
all 42352
all 42353
imp 28792 42056
all 42355
all 42356
imp 28792 42052
all 42358
all 42359
= 169 41304
imp 42361 89
all 42362
imp 42363 89
+ 41309 17
= 512 42365
imp 42366 89
all 42367
imp 42368 89
imp 42369 89
imp 42364 42370
imp 42371 89
= 7 41319
imp 42373 89
all 42374
imp 42375 89
+ 41324 5
= 127 42377
imp 42378 89
all 42379
imp 42380 89
imp 42381 89
imp 42376 42382
imp 42383 89
imp 41289 6529
all 42385
all 42386
all 42387
all 42388
imp 42384 42389
imp 42372 42390
imp 41960 42391
imp 42360 42392
imp 42357 42393
imp 42354 42394
imp 42350 42395
imp 42286 42396
all 42397
= 562 958
imp 42399 89
all 42400
imp 42401 89
imp 6666 14862
imp 42403 89
imp 42404 89
imp 735 42405
imp 42406 89
imp 14743 42407
imp 14731 42408
imp 14719 42409
imp 42402 42410
all 42411
all 42412
all 42413
all 42414
= 7 738
imp 42416 89
all 42417
imp 42418 89
imp 42419 29708
imp 42420 89
imp 42421 89
imp 13811 42422
imp 42423 89
imp 42424 89
all 42425
imp 42426 89
imp 42427 89
all 42428
imp 42429 89
imp 42430 89
all 42431
imp 42432 89
imp 756 42433
imp 755 42434
all 42435
all 42436
imp 42437 89
imp 754 42438
imp 42439 89
imp 42440 89
imp 745 42441
imp 42442 89
imp 42443 89
imp 4318 42444
imp 42445 89
imp 42446 89
imp 735 42447
imp 42448 89
imp 14304 29359
imp 28970 42450
all 42451
all 42452
imp 28970 42222
all 42454
all 42455
imp 28970 42226
all 42457
all 42458
= 665 41894
imp 42460 89
all 42461
imp 42462 89
+ 41899 112
= 757 42464
imp 42465 89
all 42466
imp 42467 89
imp 42468 89
imp 42463 42469
imp 42470 89
* 3982 512
s 42472
= 169 42473
imp 42474 89
all 42475
imp 42476 89
* 1 42473
+ 42478 17
= 519 42479
imp 42480 89
all 42481
imp 42482 89
imp 42483 89
imp 42477 42484
imp 42485 89
* 3982 127
s 42487
= 7 42488
imp 42489 89
all 42490
imp 42491 89
* 1 42488
+ 42493 5
= 364 42494
imp 42495 89
all 42496
imp 42497 89
imp 42498 89
imp 42492 42499
imp 42500 89
imp 6666 14225
imp 42502 89
imp 42503 89
imp 735 42504
imp 42505 89
imp 14112 42506
imp 14100 42507
imp 14088 42508
imp 41433 42509
all 42510
all 42511
all 42512
all 42513
imp 42501 42514
imp 42486 42515
imp 42471 42516
imp 42459 42517
imp 42456 42518
imp 42453 42519
imp 42449 42520
imp 42415 42521
all 42522
all 42523
imp 1204 2303
all 42525
all 42526
all 42527
all 42528
imp 2380 1522
imp 683 42530
all 42531
all 42532
imp 683 42351
all 42534
all 42535
imp 683 42056
all 42537
all 42538
imp 2166 1768
imp 42540 89
imp 42541 89
imp 735 42542
imp 42543 89
imp 1655 42544
imp 1643 42545
imp 1628 42546
imp 1613 42547
all 42548
all 42549
all 42550
all 42551
imp 1609 42552
imp 1594 42553
imp 1579 42554
imp 42539 42555
imp 42536 42556
imp 42533 42557
imp 1378 42558
imp 42529 42559
all 42560
all 42561
all 42562
imp 1204 29651
all 42564
all 42565
all 42566
all 42567
imp 14288 14384
imp 683 42569
all 42570
all 42571
imp 683 42450
all 42573
all 42574
= 757 692
imp 42576 89
all 42577
imp 42578 89
imp 42579 89
imp 689 42580
imp 42581 89
imp 15003 42582
imp 683 42583
all 42584
all 42585
imp 7312 18910
imp 42587 89
imp 42588 89
imp 735 42589
imp 42590 89
imp 18855 42591
imp 8898 42592
imp 8886 42593
imp 1613 42594
all 42595
all 42596
all 42597
all 42598
imp 29505 42599
imp 10006 42600
imp 9991 42601
imp 42586 42602
imp 42575 42603
imp 42572 42604
imp 42148 42605
imp 42568 42606
all 42607
all 42608
all 42609
all 42610
imp 1204 29809
all 42612
all 42613
all 42614
all 42615
imp 13823 1560
imp 683 42617
all 42618
all 42619
imp 683 2385
all 42621
all 42622
imp 7457 19054
imp 42624 89
imp 42625 89
imp 735 42626
imp 42627 89
imp 1655 42628
imp 8793 42629
imp 8781 42630
imp 1613 42631
all 42632
all 42633
all 42634
all 42635
imp 1609 42636
imp 2495 42637
imp 2483 42638
imp 42623 42639
imp 42533 42640
imp 42620 42641
imp 42278 42642
imp 42616 42643
all 42644
all 42645
all 42646
all 42647
all 42648
imp 1204 29870
all 42650
all 42651
all 42652
all 42653
imp 14272 14353
imp 683 42655
all 42656
all 42657
= 937 1534
imp 42659 89
all 42660
imp 42661 89
imp 42662 89
imp 1532 42663
imp 42664 89
imp 14288 42665
imp 683 42666
all 42667
all 42668
imp 14304 699
imp 683 42670
all 42671
all 42672
imp 7602 19205
imp 42674 89
imp 42675 89
imp 735 42676
imp 42677 89
imp 1655 42678
imp 19151 42679
imp 8548 42680
imp 1613 42681
all 42682
all 42683
all 42684
all 42685
imp 1609 42686
imp 29334 42687
imp 14088 42688
imp 42673 42689
imp 42669 42690
imp 42658 42691
imp 42407 42692
imp 42654 42693
all 42694
all 42695
all 42696
all 42697
all 42698
all 42699
imp 1204 29985
all 42701
all 42702
all 42703
all 42704
imp 14641 1011
imp 683 42706
all 42707
all 42708
imp 683 29445
all 42710
all 42711
imp 683 2618
all 42713
all 42714
imp 13345 19347
imp 42716 89
imp 42717 89
imp 735 42718
imp 42719 89
imp 1655 42720
imp 1643 42721
imp 2324 42722
imp 1613 42723
all 42724
all 42725
all 42726
all 42727
imp 1609 42728
imp 1594 42729
imp 1628 42730
imp 42715 42731
imp 42712 42732
imp 42709 42733
imp 2300 42734
imp 42705 42735
all 42736
all 42737
all 42738
all 42739
all 42740
all 42741
all 42742
imp 1204 30141
all 42744
all 42745
all 42746
all 42747
= 958 1515
imp 42749 89
all 42750
imp 42751 89
imp 42752 89
imp 1513 42753
imp 42754 89
imp 14979 42755
imp 683 42756
all 42757
all 42758
imp 14272 1541
imp 683 42760
all 42761
all 42762
imp 683 28351
all 42764
all 42765
imp 13423 19494
imp 42767 89
imp 42768 89
imp 735 42769
imp 42770 89
imp 1655 42771
imp 1643 42772
imp 19443 42773
imp 1613 42774
all 42775
all 42776
all 42777
all 42778
imp 1609 42779
imp 1594 42780
imp 29199 42781
imp 42766 42782
imp 42763 42783
imp 42759 42784
imp 29648 42785
imp 42748 42786
all 42787
all 42788
all 42789
all 42790
all 42791
all 42792
all 42793
all 42794
imp 1204 30321
all 42796
all 42797
all 42798
all 42799
imp 15157 1522
imp 683 42801
all 42802
all 42803
imp 683 20371
all 42805
all 42806
imp 683 13824
all 42808
all 42809
imp 13515 1768
imp 42811 89
imp 42812 89
imp 735 42813
imp 42814 89
imp 1655 42815
imp 1643 42816
imp 1628 42817
imp 1613 42818
all 42819
all 42820
all 42821
all 42822
imp 1609 42823
imp 1594 42824
imp 1579 42825
imp 42810 42826
imp 42807 42827
imp 42804 42828
imp 29806 42829
imp 42800 42830
all 42831
all 42832
all 42833
all 42834
all 42835
all 42836
all 42837
all 42838
all 42839
= 2191 1242
imp 42841 89
all 42842
imp 42843 89
imp 42844 89
imp 1240 42845
imp 42846 89
= 13697 1286
imp 42848 89
all 42849
imp 42850 89
imp 42851 89
imp 1285 42852
imp 42853 89
= 13697 1325
imp 42855 89
all 42856
imp 42857 89
imp 42858 89
imp 1324 42859
imp 42860 89
imp 42861 89
imp 30462 42862
imp 42863 89
imp 42864 89
imp 16989 42865
imp 42866 89
imp 42867 89
imp 42854 42868
imp 42869 89
imp 42870 89
imp 30438 42871
imp 42872 89
imp 42873 89
imp 16967 42874
imp 42875 89
imp 42876 89
imp 765 42877
imp 42878 89
imp 42879 89
imp 761 42880
imp 42881 89
imp 42882 89
all 42883
imp 42884 89
imp 42885 89
all 42886
imp 42887 89
imp 42888 89
all 42889
imp 42890 89
imp 756 42891
imp 755 42892
all 42893
all 42894
imp 42895 89
imp 754 42896
imp 42897 89
imp 42898 89
imp 745 42899
imp 42900 89
imp 42901 89
imp 13607 42902
imp 42903 89
imp 42904 89
imp 735 42905
imp 42906 89
imp 42847 42907
imp 30414 42908
imp 16945 42909
imp 1204 42910
all 42911
all 42912
all 42913
all 42914
= 2167 1418
imp 42916 89
all 42917
imp 42918 89
imp 42919 89
imp 1417 42920
imp 42921 89
= 2167 1454
imp 42923 89
all 42924
imp 42925 89
imp 42926 89
imp 1453 42927
imp 42928 89
imp 42929 89
imp 15969 42930
imp 42931 89
imp 42932 89
imp 15957 42933
imp 42934 89
imp 42935 89
imp 42922 42936
imp 42937 89
imp 42938 89
imp 15930 42939
imp 42940 89
imp 42941 89
imp 15918 42942
imp 42943 89
imp 42944 89
imp 765 42945
imp 42946 89
imp 42947 89
imp 761 42948
imp 42949 89
imp 42950 89
all 42951
imp 42952 89
imp 42953 89
all 42954
imp 42955 89
imp 42956 89
all 42957
imp 42958 89
imp 756 42959
imp 755 42960
all 42961
all 42962
imp 42963 89
imp 754 42964
imp 42965 89
imp 42966 89
imp 745 42967
imp 42968 89
imp 42969 89
imp 7602 42970
imp 42971 89
imp 42972 89
imp 735 42973
imp 42974 89
imp 15491 1522
imp 683 42976
all 42977
all 42978
imp 14979 1541
imp 683 42980
all 42981
all 42982
imp 31611 699
imp 683 42984
all 42985
all 42986
imp 13607 1768
imp 42988 89
imp 42989 89
imp 735 42990
imp 42991 89
imp 1655 42992
imp 1643 42993
imp 1628 42994
imp 1613 42995
all 42996
all 42997
all 42998
all 42999
imp 1609 43000
imp 1594 43001
imp 1579 43002
imp 42987 43003
imp 42983 43004
imp 42979 43005
imp 42975 43006
imp 42915 43007
all 43008
all 43009
all 43010
all 43011
all 43012
all 43013
all 43014
all 43015
all 43016
all 43017
imp 30664 1333
imp 43019 89
imp 43020 89
imp 17189 43021
imp 43022 89
imp 43023 89
imp 1293 43024
imp 43025 89
imp 43026 89
imp 30640 43027
imp 43028 89
imp 43029 89
imp 17174 43030
imp 43031 89
imp 43032 89
imp 765 43033
imp 43034 89
imp 43035 89
imp 761 43036
imp 43037 89
imp 43038 89
all 43039
imp 43040 89
imp 43041 89
all 43042
imp 43043 89
imp 43044 89
all 43045
imp 43046 89
imp 756 43047
imp 755 43048
all 43049
all 43050
imp 43051 89
imp 754 43052
imp 43053 89
imp 43054 89
imp 745 43055
imp 43056 89
imp 43057 89
imp 13700 43058
imp 43059 89
imp 43060 89
imp 735 43061
imp 43062 89
imp 1249 43063
imp 30616 43064
imp 17159 43065
imp 1204 43066
all 43067
all 43068
all 43069
all 43070
imp 16303 1462
imp 43072 89
imp 43073 89
imp 16291 43074
imp 43075 89
imp 43076 89
imp 1425 43077
imp 43078 89
imp 43079 89
imp 16264 43080
imp 43081 89
imp 43082 89
imp 16252 43083
imp 43084 89
imp 43085 89
imp 765 43086
imp 43087 89
imp 43088 89
imp 761 43089
imp 43090 89
imp 43091 89
all 43092
imp 43093 89
imp 43094 89
all 43095
imp 43096 89
imp 43097 89
all 43098
imp 43099 89
imp 756 43100
imp 755 43101
all 43102
all 43103
imp 43104 89
imp 754 43105
imp 43106 89
imp 43107 89
imp 745 43108
imp 43109 89
imp 43110 89
imp 13345 43111
imp 43112 89
imp 43113 89
imp 735 43114
imp 43115 89
imp 15809 1522
imp 683 43117
all 43118
all 43119
imp 15157 1541
imp 683 43121
all 43122
all 43123
imp 13700 1768
imp 43125 89
imp 43126 89
imp 735 43127
imp 43128 89
imp 1655 43129
imp 1643 43130
imp 1628 43131
imp 1613 43132
all 43133
all 43134
all 43135
all 43136
imp 1609 43137
imp 1594 43138
imp 1579 43139
imp 1564 43140
imp 43124 43141
imp 43120 43142
imp 43116 43143
imp 43071 43144
all 43145
all 43146
all 43147
all 43148
all 43149
all 43150
all 43151
all 43152
all 43153
all 43154
all 43155
= 13604 1227
imp 43157 89
all 43158
imp 43159 89
imp 43160 89
imp 1225 43161
imp 43162 89
= 15781 1274
imp 43164 89
all 43165
imp 43166 89
imp 43167 89
imp 1273 43168
imp 43169 89
= 15781 1313
imp 43171 89
all 43172
imp 43173 89
imp 43174 89
imp 1312 43175
imp 43176 89
imp 43177 1333
imp 43178 89
imp 43179 89
imp 30878 43180
imp 43181 89
imp 43182 89
imp 1293 43183
imp 43184 89
imp 43185 89
imp 43170 43186
imp 43187 89
imp 43188 89
imp 30839 43189
imp 43190 89
imp 43191 89
imp 765 43192
imp 43193 89
imp 43194 89
imp 761 43195
imp 43196 89
imp 43197 89
all 43198
imp 43199 89
imp 43200 89
all 43201
imp 43202 89
imp 43203 89
all 43204
imp 43205 89
imp 756 43206
imp 755 43207
all 43208
all 43209
imp 43210 89
imp 754 43211
imp 43212 89
imp 43213 89
imp 745 43214
imp 43215 89
imp 43216 89
imp 14954 43217
imp 43218 89
imp 43219 89
imp 735 43220
imp 43221 89
imp 1249 43222
imp 43163 43223
imp 30800 43224
imp 1204 43225
all 43226
all 43227
all 43228
all 43229
= 13697 1406
imp 43231 89
all 43232
imp 43233 89
imp 43234 89
imp 1405 43235
imp 43236 89
= 13697 1442
imp 43238 89
all 43239
imp 43240 89
imp 43241 89
imp 1441 43242
imp 43243 89
imp 43244 1462
imp 43245 89
imp 43246 89
imp 16536 43247
imp 43248 89
imp 43249 89
imp 1425 43250
imp 43251 89
imp 43252 89
imp 43237 43253
imp 43254 89
imp 43255 89
imp 16502 43256
imp 43257 89
imp 43258 89
imp 765 43259
imp 43260 89
imp 43261 89
imp 761 43262
imp 43263 89
imp 43264 89
all 43265
imp 43266 89
imp 43267 89
all 43268
imp 43269 89
imp 43270 89
all 43271
imp 43272 89
imp 756 43273
imp 755 43274
all 43275
all 43276
imp 43277 89
imp 754 43278
imp 43279 89
imp 43280 89
imp 745 43281
imp 43282 89
imp 43283 89
imp 13423 43284
imp 43285 89
imp 43286 89
imp 735 43287
imp 43288 89
imp 16135 1522
imp 683 43290
all 43291
all 43292
imp 32156 1541
imp 683 43294
all 43295
all 43296
imp 14954 1768
imp 43298 89
imp 43299 89
imp 735 43300
imp 43301 89
imp 1655 43302
imp 1643 43303
imp 1628 43304
imp 1613 43305
all 43306
all 43307
all 43308
all 43309
imp 1609 43310
imp 1594 43311
imp 1579 43312
imp 1564 43313
imp 43297 43314
imp 43293 43315
imp 43289 43316
imp 43230 43317
all 43318
all 43319
all 43320
all 43321
all 43322
all 43323
all 43324
all 43325
all 43326
all 43327
all 43328
all 43329
imp 31174 1336
imp 43331 89
imp 43332 89
imp 1293 43333
imp 43334 89
imp 43335 89
imp 1281 43336
imp 43337 89
imp 43338 89
imp 31135 43339
imp 43340 89
imp 43341 89
imp 765 43342
imp 43343 89
imp 43344 89
imp 761 43345
imp 43346 89
imp 43347 89
all 43348
imp 43349 89
imp 43350 89
all 43351
imp 43352 89
imp 43353 89
all 43354
imp 43355 89
imp 756 43356
imp 755 43357
all 43358
all 43359
imp 43360 89
imp 754 43361
imp 43362 89
imp 43363 89
imp 745 43364
imp 43365 89
imp 43366 89
imp 15132 43367
imp 43368 89
imp 43369 89
imp 735 43370
imp 43371 89
imp 1249 43372
imp 1234 43373
imp 31096 43374
imp 1204 43375
all 43376
all 43377
all 43378
all 43379
imp 16778 1465
imp 43381 89
imp 43382 89
imp 1425 43383
imp 43384 89
imp 43385 89
imp 1413 43386
imp 43387 89
imp 43388 89
imp 16751 43389
imp 43390 89
imp 43391 89
imp 765 43392
imp 43393 89
imp 43394 89
imp 761 43395
imp 43396 89
imp 43397 89
all 43398
imp 43399 89
imp 43400 89
all 43401
imp 43402 89
imp 43403 89
all 43404
imp 43405 89
imp 756 43406
imp 755 43407
all 43408
all 43409
imp 43410 89
imp 754 43411
imp 43412 89
imp 43413 89
imp 745 43414
imp 43415 89
imp 43416 89
imp 13515 43417
imp 43418 89
imp 43419 89
imp 735 43420
imp 43421 89
imp 16403 1522
imp 683 43423
all 43424
all 43425
imp 1613 18812
all 43427
all 43428
all 43429
all 43430
imp 1609 43431
imp 1594 43432
imp 1579 43433
imp 1564 43434
imp 1545 43435
imp 43426 43436
imp 43422 43437
imp 43380 43438
all 43439
all 43440
all 43441
all 43442
all 43443
all 43444
all 43445
all 43446
all 43447
all 43448
all 43449
all 43450
all 43451
= 15463 1212
imp 43453 89
all 43454
imp 43455 89
imp 43456 89
imp 1210 43457
imp 43458 89
= 16857 1262
imp 43460 89
all 43461
imp 43462 89
imp 43463 89
imp 1259 43464
imp 43465 89
= 16857 1301
imp 43467 89
all 43468
imp 43469 89
imp 43470 89
imp 1299 43471
imp 43472 89
imp 43473 1336
imp 43474 89
imp 43475 89
imp 1293 43476
imp 43477 89
imp 43478 89
imp 1281 43479
imp 43480 89
imp 43481 89
imp 43466 43482
imp 43483 89
imp 43484 89
imp 765 43485
imp 43486 89
imp 43487 89
imp 761 43488
imp 43489 89
imp 43490 89
all 43491
imp 43492 89
imp 43493 89
all 43494
imp 43495 89
imp 43496 89
all 43497
imp 43498 89
imp 756 43499
imp 755 43500
all 43501
all 43502
imp 43503 89
imp 754 43504
imp 43505 89
imp 43506 89
imp 745 43507
imp 43508 89
imp 43509 89
imp 15466 43510
imp 43511 89
imp 43512 89
imp 735 43513
imp 43514 89
imp 1249 43515
imp 1234 43516
imp 43459 43517
imp 1204 43518
all 43519
all 43520
all 43521
all 43522
= 15781 1394
imp 43524 89
all 43525
imp 43526 89
imp 43527 89
imp 1393 43528
imp 43529 89
= 15781 1430
imp 43531 89
all 43532
imp 43533 89
imp 43534 89
imp 1429 43535
imp 43536 89
imp 43537 1465
imp 43538 89
imp 43539 89
imp 1425 43540
imp 43541 89
imp 43542 89
imp 1413 43543
imp 43544 89
imp 43545 89
imp 43530 43546
imp 43547 89
imp 43548 89
imp 765 43549
imp 43550 89
imp 43551 89
imp 761 43552
imp 43553 89
imp 43554 89
all 43555
imp 43556 89
imp 43557 89
all 43558
imp 43559 89
imp 43560 89
all 43561
imp 43562 89
imp 756 43563
imp 755 43564
all 43565
all 43566
imp 43567 89
imp 754 43568
imp 43569 89
imp 43570 89
imp 745 43571
imp 43572 89
imp 43573 89
imp 13607 43574
imp 43575 89
imp 43576 89
imp 735 43577
imp 43578 89
imp 32592 1522
imp 683 43580
all 43581
all 43582
imp 15466 1768
imp 43584 89
imp 43585 89
imp 735 43586
imp 43587 89
imp 1655 43588
imp 1643 43589
imp 1628 43590
imp 1613 43591
all 43592
all 43593
all 43594
all 43595
imp 1609 43596
imp 1594 43597
imp 1579 43598
imp 1564 43599
imp 1545 43600
imp 43583 43601
imp 43579 43602
imp 43523 43603
all 43604
all 43605
all 43606
all 43607
all 43608
all 43609
all 43610
all 43611
all 43612
all 43613
all 43614
all 43615
all 43616
all 43617
imp 15784 1373
imp 43619 89
imp 43620 89
imp 735 43621
imp 43622 89
imp 1249 43623
imp 1234 43624
imp 1219 43625
imp 1204 43626
all 43627
all 43628
all 43629
all 43630
imp 13700 1502
imp 43632 89
imp 43633 89
imp 735 43634
imp 43635 89
imp 15784 1768
imp 43637 89
imp 43638 89
imp 735 43639
imp 43640 89
imp 1655 43641
imp 1643 43642
imp 1628 43643
imp 1613 43644
all 43645
all 43646
all 43647
all 43648
imp 1609 43649
imp 1594 43650
imp 1579 43651
imp 1564 43652
imp 1545 43653
imp 1526 43654
imp 43636 43655
imp 43631 43656
all 43657
all 43658
all 43659
all 43660
all 43661
all 43662
all 43663
all 43664
all 43665
all 43666
all 43667
all 43668
all 43669
all 43670
all 43671
spec 1805 1002 3885
spec 43672 995 43673
spec 43618 944 43674
spec 43452 937 43675
spec 43330 981 43676
spec 43156 974 43677
spec 43018 1018 43678
spec 42840 364 43679
spec 42795 127 43680
spec 42743 112 43681
spec 42700 17 43682
spec 42649 5 43683
spec 42611 1 43684
spec 42563 757 43685
spec 42524 690 43686
spec 42398 519 43687
spec 42269 512 43688
mp 42143 43689 3885
mp 42138 43690 3885
mp 42059 43691 3885
mp 42055 43692 3885
mp 40311 43693 3885
mp 1985 43694 3885
mp 2000 43695 3885
mp 2017 43696 3885
mp 1967 3885 43697
mp 1985 3885 3885
mp 2000 3885 3885
mp 2017 43700 3885
intro 43701
mp 2020 43699 43702
intro 43703
mp 2023 43698 43704
intro 43705
mp 2026 42051 43706
intro 43707
mp 42049 42050 43708
intro 43709
mp 41986 41987 43710
intro 43711
mp 41931 41932 43712
intro 43713
mp 41878 41879 43714
intro 43715
mp 41832 41833 43716
intro 43717
intro 43718
mp 40311 3885 3885
intro 43720
intro 43721
mp 41601 3885 43722
intro 43723
dne 43724
mp 40311 43719 43725
intro 43726
mp 2017 3885 3885
intro 43728
intro 43729
mp 41601 3885 43730
intro 43731
dne 43732
mp 2017 43727 43733
intro 43734
mp 41602 43735 3885
mp 41792 3885 43736
intro 43737
gen 43738
mp 41604 3885 43739
intro 43740
dne 43741
mp 41711 3885 43742
intro 43743
gen 43744
mp 41607 41630 43745
intro 43746
dne 43747
intro 43748
mp 41392 3885 3885
intro 43750
intro 43751
mp 41394 3885 43752
intro 43753
dne 43754
mp 41392 43749 43755
intro 43756
mp 41389 3885 3885
intro 43758
intro 43759
mp 41394 3885 43760
intro 43761
dne 43762
mp 41389 43757 43763
intro 43764
mp 41395 43765 3885
mp 41599 3885 43766
intro 43767
gen 43768
mp 41397 3885 43769
intro 43770
dne 43771
mp 41518 3885 43772
intro 43773
gen 43774
mp 41400 41429 43775
intro 43776
dne 43777
intro 43778
mp 41130 3885 3885
intro 43780
intro 43781
mp 41132 3885 43782
intro 43783
dne 43784
mp 41130 43779 43785
intro 43786
mp 41127 3885 3885
intro 43788
intro 43789
mp 41132 3885 43790
intro 43791
dne 43792
mp 41127 43787 43793
intro 43794
mp 41133 43795 3885
mp 41374 3885 43796
intro 43797
gen 43798
mp 41135 3885 43799
intro 43800
dne 43801
mp 41285 3885 43802
intro 43803
gen 43804
mp 41138 41204 43805
intro 43806
dne 43807
intro 43808
intro 43809
gen 43810
gen 43811
gen 43812
gen 43813
gen 43814
gen 43815
gen 43816
gen 43817
gen 43818
gen 43819
gen 43820
mp 2057 41112 43821
intro 43822
= 112 519
imp 43824 89
imp 2380 37369
imp 2617 43826
all 43827
all 43828
imp 934 36937
imp 2617 43830
all 43831
all 43832
imp 973 36956
imp 2617 43834
all 43835
all 43836
imp 36550 89
all 43838
imp 2380 89
all 43840
imp 43841 89
= 775 318
imp 43843 89
all 43844
imp 43845 89
imp 43846 89
imp 307 43847
imp 43848 89
imp 43849 89
all 43850
imp 43851 89
all 43852
spec 335 808 3885
spec 43853 738 43854
spec 43842 112 43855
= 5 792
imp 733 43857
imp 11701 43858
= 1969 921
imp 43860 89
all 43861
imp 43862 89
+ 926 757
= 785 43864
imp 43865 89
all 43866
imp 43867 89
imp 43868 89
imp 43863 43869
imp 43870 89
= 2002 8139
imp 43872 89
all 43873
imp 43874 89
+ 8144 519
= 1002 43876
imp 43877 89
all 43878
imp 43879 89
imp 43880 89
imp 43875 43881
imp 43882 89
imp 43883 89
imp 8973 43884
imp 43885 89
imp 43886 89
imp 8961 43887
imp 43888 89
imp 43889 89
imp 8949 43890
imp 43891 89
imp 43892 89
imp 8937 43893
imp 43894 89
imp 43895 89
imp 43871 43896
imp 43897 89
imp 43898 89
imp 33544 43899
imp 43900 89
imp 43901 89
imp 2617 43902
imp 43903 89
imp 43904 89
all 43905
imp 43906 89
imp 43907 89
all 43908
imp 43909 89
imp 43910 89
all 43911
imp 43912 89
imp 33540 43913
imp 33539 43914
all 43915
all 43916
imp 43917 89
imp 33538 43918
imp 43919 89
imp 43920 89
imp 33532 43921
imp 43922 89
imp 43923 89
imp 43859 43924
imp 43925 89
imp 43926 89
imp 33526 43927
imp 43928 89
imp 36135 89
all 43930
spec 33619 127 33632
= 17 768
imp 11334 43933
imp 11702 43934
= 3170 787
imp 43936 89
all 43937
imp 43938 89
+ 793 1018
= 792 43940
imp 43941 89
all 43942
imp 43943 89
imp 43944 89
imp 43939 43945
imp 43946 89
= 767 1087
imp 43948 89
all 43949
imp 43950 89
+ 1092 690
= 958 43952
imp 43953 89
all 43954
imp 43955 89
imp 43956 89
imp 43951 43957
imp 43958 89
imp 43959 89
imp 1449 43960
imp 43961 89
imp 43962 89
imp 1437 43963
imp 43964 89
imp 43965 89
imp 1425 43966
imp 43967 89
imp 43968 89
imp 1413 43969
imp 43970 89
imp 43971 89
imp 43947 43972
imp 43973 89
imp 43974 89
imp 33652 43975
imp 43976 89
imp 43977 89
imp 28350 43978
imp 43979 89
imp 43980 89
all 43981
imp 43982 89
imp 43983 89
all 43984
imp 43985 89
imp 43986 89
all 43987
imp 43988 89
imp 33648 43989
imp 33647 43990
all 43991
all 43992
imp 43993 89
imp 33646 43994
imp 43995 89
imp 43996 89
imp 33640 43997
imp 43998 89
imp 43999 89
imp 43935 44000
imp 44001 89
imp 44002 89
imp 33634 44003
imp 44004 89
* 2001 738
s 44006
= 7 44007
imp 44008 89
all 44009
imp 44010 89
* 1 44007
+ 44012 5
= 808 44013
imp 44014 89
all 44015
imp 44016 89
imp 44017 89
imp 44011 44018
imp 44019 89
imp 44020 89
all 44021
spec 33740 364 33753
= 112 775
imp 11335 44024
imp 11703 44025
= 3157 2367
imp 44027 89
all 44028
imp 44029 89
+ 2372 974
= 768 44031
imp 44032 89
all 44033
imp 44034 89
imp 44035 89
imp 44030 44036
imp 44037 89
= 1969 8643
imp 44039 89
all 44040
imp 44041 89
+ 8648 757
= 738 44043
imp 44044 89
all 44045
imp 44046 89
imp 44047 89
imp 44042 44048
imp 44049 89
imp 44050 89
imp 8641 44051
imp 44052 89
imp 44053 89
imp 8626 44054
imp 44055 89
imp 44056 89
imp 8614 44057
imp 44058 89
imp 44059 89
imp 8602 44060
imp 44061 89
imp 44062 89
imp 44038 44063
imp 44064 89
imp 44065 89
imp 33773 44066
imp 44067 89
imp 44068 89
imp 20661 44069
imp 44070 89
imp 44071 89
all 44072
imp 44073 89
imp 44074 89
all 44075
imp 44076 89
imp 44077 89
all 44078
imp 44079 89
imp 33769 44080
imp 33768 44081
all 44082
all 44083
imp 44084 89
imp 33767 44085
imp 44086 89
imp 44087 89
imp 33761 44088
imp 44089 89
imp 44090 89
imp 44026 44091
imp 44092 89
imp 44093 89
imp 33755 44094
imp 44095 89
= 850 36161
imp 44097 89
all 44098
imp 44099 89
+ 36166 512
= 775 44101
imp 44102 89
all 44103
imp 44104 89
imp 44105 89
imp 44100 44106
imp 44107 89
= 818 36176
imp 44109 89
all 44110
imp 44111 89
+ 36181 364
= 792 44113
imp 44114 89
all 44115
imp 44116 89
imp 44117 89
imp 44112 44118
imp 44119 89
= 562 44007
imp 44121 89
all 44122
imp 44123 89
+ 44012 127
= 808 44125
imp 44126 89
all 44127
imp 44128 89
imp 44129 89
imp 44124 44130
imp 44131 89
= 127 1253
imp 11336 44133
imp 11704 44134
= 3219 770
imp 44136 89
all 44137
imp 44138 89
+ 776 981
= 775 44140
imp 44141 89
all 44142
imp 44143 89
imp 44144 89
imp 44139 44145
imp 44146 89
= 3170 852
imp 44148 89
all 44149
imp 44150 89
+ 857 1018
= 808 44152
imp 44153 89
all 44154
imp 44155 89
imp 44156 89
imp 44151 44157
imp 44158 89
imp 44159 89
imp 848 44160
imp 44161 89
imp 44162 89
imp 833 44163
imp 44164 89
imp 44165 89
imp 817 44166
imp 44167 89
imp 44168 89
imp 801 44169
imp 44170 89
imp 44171 89
imp 44147 44172
imp 44173 89
imp 44174 89
imp 6967 44175
imp 44176 89
imp 44177 89
imp 683 44178
imp 44179 89
imp 44180 89
all 44181
imp 44182 89
imp 44183 89
all 44184
imp 44185 89
imp 44186 89
all 44187
imp 44188 89
imp 33877 44189
imp 33876 44190
all 44191
all 44192
imp 44193 89
imp 33875 44194
imp 44195 89
imp 44196 89
imp 33869 44197
imp 44198 89
imp 44199 89
imp 44135 44200
imp 44201 89
imp 44202 89
imp 33863 44203
imp 44204 89
imp 14304 37180
imp 28666 44206
all 44207
all 44208
imp 14288 37199
imp 28666 44210
all 44211
all 44212
imp 14272 37495
imp 28666 44214
all 44215
all 44216
= 34572 974
imp 44218 89
all 44219
imp 44220 89
= 3157 14745
imp 44222 89
all 44223
imp 44224 89
+ 14750 974
= 2167 44226
imp 44227 89
all 44228
imp 44229 89
imp 44230 89
imp 44225 44231
imp 44232 89
= 1969 8258
imp 44234 89
all 44235
imp 44236 89
+ 8263 757
= 1253 44238
imp 44239 89
all 44240
imp 44241 89
imp 44242 89
imp 44237 44243
imp 44244 89
imp 44245 89
imp 14809 44246
imp 44247 89
imp 44248 89
imp 14797 44249
imp 44250 89
imp 44251 89
imp 14782 44252
imp 44253 89
imp 44254 89
imp 14770 44255
imp 44256 89
imp 44257 89
imp 44233 44258
imp 44259 89
imp 44260 89
imp 33773 44261
imp 44262 89
imp 44263 89
imp 20661 44264
imp 44265 89
imp 44266 89
all 44267
imp 44268 89
imp 44269 89
all 44270
imp 44271 89
imp 44272 89
all 44273
imp 44274 89
imp 33769 44275
imp 33768 44276
all 44277
all 44278
imp 44279 89
imp 33767 44280
imp 44281 89
imp 44282 89
imp 33761 44283
imp 44284 89
imp 44285 89
imp 44026 44286
imp 44287 89
imp 44288 89
imp 33755 44289
imp 44290 89
imp 11336 2164
imp 11704 44292
= 3219 2169
imp 44294 89
all 44295
imp 44296 89
+ 2175 981
= 2174 44298
imp 44299 89
all 44300
imp 44301 89
imp 44302 89
imp 44297 44303
imp 44304 89
imp 44305 2267
imp 44306 89
imp 44307 89
imp 33881 44308
imp 44309 89
imp 44310 89
imp 28666 44311
imp 44312 89
imp 44313 89
all 44314
imp 44315 89
imp 44316 89
all 44317
imp 44318 89
imp 44319 89
all 44320
imp 44321 89
imp 33877 44322
imp 33876 44323
all 44324
all 44325
imp 44326 89
imp 37285 44327
imp 44328 89
imp 44329 89
imp 37283 44330
imp 44331 89
imp 44332 89
imp 44293 44333
imp 44334 89
imp 44335 89
imp 37279 44336
imp 44337 89
= 37331 981
imp 44339 89
all 44340
imp 44341 89
imp 14641 37603
imp 28792 44343
all 44344
all 44345
imp 13823 37350
imp 28792 44347
all 44348
all 44349
imp 28792 43826
all 44351
all 44352
imp 44147 878
imp 44354 89
imp 44355 89
imp 37385 44356
imp 44357 89
imp 44358 89
imp 37381 44359
imp 44360 89
imp 44361 89
all 44362
imp 44363 89
imp 44364 89
all 44365
imp 44366 89
imp 44367 89
all 44368
imp 44369 89
imp 33877 44370
imp 33876 44371
all 44372
all 44373
imp 44374 89
imp 37285 44375
imp 44376 89
imp 44377 89
imp 37283 44378
imp 44379 89
imp 44380 89
imp 44293 44381
imp 44382 89
imp 44383 89
imp 37279 44384
imp 44385 89
imp 44353 44386
imp 44350 44387
imp 44346 44388
imp 44342 44389
imp 44338 44390
imp 11705 7311
= 4057 15258
imp 44393 89
all 44394
imp 44395 89
+ 15263 937
= 13512 44397
imp 44398 89
all 44399
imp 44400 89
imp 44401 89
imp 44396 44402
imp 44403 89
imp 44404 15347
imp 44405 89
imp 44406 89
imp 37431 44407
imp 44408 89
imp 44409 89
imp 28792 44410
imp 44411 89
imp 44412 89
all 44413
imp 44414 89
imp 44415 89
all 44416
imp 44417 89
imp 44418 89
all 44419
imp 44420 89
imp 756 44421
imp 34001 44422
all 44423
all 44424
imp 44425 89
imp 37427 44426
imp 44427 89
imp 44428 89
imp 37426 44429
imp 44430 89
imp 44431 89
imp 44392 44432
imp 44433 89
imp 44434 89
imp 37424 44435
imp 44436 89
= 20149 937
imp 44438 89
all 44439
imp 44440 89
imp 14979 37674
imp 28970 44442
all 44443
all 44444
imp 28970 44214
all 44446
all 44447
imp 28970 44210
all 44449
all 44450
= 4057 8231
imp 44452 89
all 44453
imp 44454 89
+ 8236 937
= 1253 44456
imp 44457 89
all 44458
imp 44459 89
imp 44460 89
imp 44455 44461
imp 44462 89
imp 44463 29705
imp 44464 89
imp 44465 89
imp 37514 44466
imp 44467 89
imp 44468 89
imp 37510 44469
imp 44470 89
imp 44471 89
all 44472
imp 44473 89
imp 44474 89
all 44475
imp 44476 89
imp 44477 89
all 44478
imp 44479 89
imp 756 44480
imp 34001 44481
all 44482
all 44483
imp 44484 89
imp 37427 44485
imp 44486 89
imp 44487 89
imp 37426 44488
imp 44489 89
imp 44490 89
imp 44392 44491
imp 44492 89
imp 44493 89
imp 37424 44494
imp 44495 89
imp 44451 44496
imp 44448 44497
imp 44445 44498
imp 44441 44499
imp 44437 44500
all 44501
imp 37554 15692
imp 44503 89
imp 44504 89
imp 28970 44505
imp 44506 89
imp 44507 89
all 44508
imp 44509 89
imp 44510 89
all 44511
imp 44512 89
imp 44513 89
all 44514
imp 44515 89
imp 756 44516
imp 755 44517
all 44518
all 44519
imp 44520 89
imp 754 44521
imp 44522 89
imp 44523 89
imp 745 44524
imp 44525 89
imp 44526 89
imp 7457 44527
imp 44528 89
imp 44529 89
imp 735 44530
imp 44531 89
= 11795 944
imp 44533 89
all 44534
imp 44535 89
imp 15157 37746
imp 29088 44537
all 44538
all 44539
imp 29088 44343
all 44541
all 44542
imp 29088 44347
all 44544
all 44545
imp 37622 1348
imp 44547 89
imp 44548 89
imp 37618 44549
imp 44550 89
imp 44551 89
all 44552
imp 44553 89
imp 44554 89
all 44555
imp 44556 89
imp 44557 89
all 44558
imp 44559 89
imp 756 44560
imp 755 44561
all 44562
all 44563
imp 44564 89
imp 754 44565
imp 44566 89
imp 44567 89
imp 745 44568
imp 44569 89
imp 44570 89
imp 7457 44571
imp 44572 89
imp 44573 89
imp 735 44574
imp 44575 89
imp 44546 44576
imp 44543 44577
imp 44540 44578
imp 44536 44579
imp 44532 44580
all 44581
all 44582
= 128 995
imp 44584 89
all 44585
imp 44586 89
* 36922 768
s 44588
= 7 44589
imp 44590 89
all 44591
imp 44592 89
* 1 44589
+ 44594 5
= 775 44595
imp 44596 89
all 44597
imp 44598 89
imp 44599 89
imp 44593 44600
imp 44601 89
imp 15491 44602
imp 42301 44603
all 44604
all 44605
imp 42301 44442
all 44607
all 44608
imp 42301 44214
all 44610
all 44611
imp 37693 14038
imp 44613 89
imp 44614 89
imp 37689 44615
imp 44616 89
imp 44617 89
all 44618
imp 44619 89
imp 44620 89
all 44621
imp 44622 89
imp 44623 89
all 44624
imp 44625 89
imp 756 44626
imp 755 44627
all 44628
all 44629
imp 44630 89
imp 754 44631
imp 44632 89
imp 44633 89
imp 745 44634
imp 44635 89
imp 44636 89
imp 7602 44637
imp 44638 89
imp 44639 89
imp 735 44640
imp 44641 89
imp 44612 44642
imp 44609 44643
imp 44606 44644
imp 44587 44645
imp 29867 44646
all 44647
all 44648
all 44649
* 36922 775
s 44651
= 7 44652
imp 44653 89
all 44654
imp 44655 89
* 1 44652
+ 44657 5
= 1253 44658
imp 44659 89
all 44660
imp 44661 89
imp 44662 89
imp 44656 44663
imp 44664 89
imp 15809 44665
imp 919 44666
all 44667
all 44668
imp 919 44537
all 44670
all 44671
imp 919 44343
all 44673
all 44674
imp 37693 14565
imp 44676 89
imp 44677 89
imp 37689 44678
imp 44679 89
imp 44680 89
all 44681
imp 44682 89
imp 44683 89
all 44684
imp 44685 89
imp 44686 89
all 44687
imp 44688 89
imp 756 44689
imp 755 44690
all 44691
all 44692
imp 44693 89
imp 754 44694
imp 44695 89
imp 44696 89
imp 745 44697
imp 44698 89
imp 44699 89
imp 13345 44700
imp 44701 89
imp 44702 89
imp 735 44703
imp 44704 89
imp 44675 44705
imp 44672 44706
imp 44669 44707
imp 915 44708
imp 29982 44709
all 44710
all 44711
all 44712
all 44713
imp 14979 37814
imp 919 44715
all 44716
all 44717
imp 1040 14837
imp 44719 89
imp 44720 89
imp 1036 44721
imp 44722 89
imp 44723 89
all 44724
imp 44725 89
imp 44726 89
all 44727
imp 44728 89
imp 44729 89
all 44730
imp 44731 89
imp 756 44732
imp 755 44733
all 44734
all 44735
imp 44736 89
imp 754 44737
imp 44738 89
imp 44739 89
imp 745 44740
imp 44741 89
imp 44742 89
imp 13423 44743
imp 44744 89
imp 44745 89
imp 735 44746
imp 44747 89
imp 44718 44748
imp 35044 44749
imp 35025 44750
imp 915 44751
imp 30138 44752
all 44753
all 44754
all 44755
all 44756
all 44757
= 768 1020
imp 44759 89
all 44760
imp 44761 89
imp 44762 89
imp 1017 44763
imp 44764 89
imp 15157 44765
imp 919 44766
all 44767
all 44768
= 1260 1078
imp 44770 89
all 44771
imp 44772 89
imp 44773 89
imp 1076 44774
imp 44775 89
= 1260 1123
imp 44777 89
all 44778
imp 44779 89
imp 44780 89
imp 1121 44781
imp 44782 89
imp 44783 89
imp 2242 44784
imp 44785 89
imp 44786 89
imp 2227 44787
imp 44788 89
imp 44789 89
imp 44776 44790
imp 44791 89
imp 44792 89
imp 2200 44793
imp 44794 89
imp 44795 89
imp 2183 44796
imp 44797 89
imp 44798 89
imp 1040 44799
imp 44800 89
imp 44801 89
imp 1036 44802
imp 44803 89
imp 44804 89
all 44805
imp 44806 89
imp 44807 89
all 44808
imp 44809 89
imp 44810 89
all 44811
imp 44812 89
imp 756 44813
imp 755 44814
all 44815
all 44816
imp 44817 89
imp 754 44818
imp 44819 89
imp 44820 89
imp 745 44821
imp 44822 89
imp 44823 89
imp 13515 44824
imp 44825 89
imp 44826 89
imp 735 44827
imp 44828 89
imp 44769 44829
imp 34923 44830
imp 35150 44831
imp 915 44832
imp 30318 44833
all 44834
all 44835
all 44836
all 44837
all 44838
all 44839
imp 15322 1131
imp 44841 89
imp 44842 89
imp 15310 44843
imp 44844 89
imp 44845 89
imp 1085 44846
imp 44847 89
imp 44848 89
imp 15283 44849
imp 44850 89
imp 44851 89
imp 15271 44852
imp 44853 89
imp 44854 89
imp 1040 44855
imp 44856 89
imp 44857 89
imp 1036 44858
imp 44859 89
imp 44860 89
all 44861
imp 44862 89
imp 44863 89
all 44864
imp 44865 89
imp 44866 89
all 44867
imp 44868 89
imp 756 44869
imp 755 44870
all 44871
all 44872
imp 44873 89
imp 754 44874
imp 44875 89
imp 44876 89
imp 745 44877
imp 44878 89
imp 44879 89
imp 13607 44880
imp 44881 89
imp 44882 89
imp 735 44883
imp 44884 89
imp 35250 44885
imp 35025 44886
imp 35235 44887
imp 915 44888
imp 30520 44889
all 44890
all 44891
all 44892
all 44893
all 44894
all 44895
all 44896
= 2184 983
imp 44898 89
all 44899
imp 44900 89
imp 44901 89
imp 980 44902
imp 44903 89
imp 16403 44904
imp 919 44905
all 44906
all 44907
= 2174 1063
imp 44909 89
all 44910
imp 44911 89
imp 44912 89
imp 1061 44913
imp 44914 89
= 2174 1108
imp 44916 89
all 44917
imp 44918 89
imp 44919 89
imp 1106 44920
imp 44921 89
imp 44922 1131
imp 44923 89
imp 44924 89
imp 15652 44925
imp 44926 89
imp 44927 89
imp 1085 44928
imp 44929 89
imp 44930 89
imp 44915 44931
imp 44932 89
imp 44933 89
imp 15613 44934
imp 44935 89
imp 44936 89
imp 1040 44937
imp 44938 89
imp 44939 89
imp 1036 44940
imp 44941 89
imp 44942 89
all 44943
imp 44944 89
imp 44945 89
all 44946
imp 44947 89
imp 44948 89
all 44949
imp 44950 89
imp 756 44951
imp 755 44952
all 44953
all 44954
imp 44955 89
imp 754 44956
imp 44957 89
imp 44958 89
imp 745 44959
imp 44960 89
imp 44961 89
imp 13700 44962
imp 44963 89
imp 44964 89
imp 735 44965
imp 44966 89
imp 35354 44967
imp 44908 44968
imp 35346 44969
imp 915 44970
imp 30722 44971
all 44972
all 44973
all 44974
all 44975
all 44976
all 44977
all 44978
all 44979
* 936 2167
s 44981
= 7 44982
imp 44983 89
all 44984
imp 44985 89
* 1 44982
+ 44987 5
= 2174 44988
imp 44989 89
all 44990
imp 44991 89
imp 44992 89
imp 44986 44993
imp 44994 89
imp 17091 44995
imp 919 44996
all 44997
all 44998
imp 15957 1134
imp 45000 89
imp 45001 89
imp 1085 45002
imp 45003 89
imp 45004 89
imp 1070 45005
imp 45006 89
imp 45007 89
imp 15918 45008
imp 45009 89
imp 45010 89
imp 1040 45011
imp 45012 89
imp 45013 89
imp 1036 45014
imp 45015 89
imp 45016 89
all 45017
imp 45018 89
imp 45019 89
all 45020
imp 45021 89
imp 45022 89
all 45023
imp 45024 89
imp 756 45025
imp 755 45026
all 45027
all 45028
imp 45029 89
imp 754 45030
imp 45031 89
imp 45032 89
imp 745 45033
imp 45034 89
imp 45035 89
imp 14954 45036
imp 45037 89
imp 45038 89
imp 735 45039
imp 45040 89
imp 35434 45041
imp 35430 45042
imp 44999 45043
imp 915 45044
imp 30948 45045
all 45046
all 45047
all 45048
all 45049
all 45050
all 45051
all 45052
all 45053
all 45054
= 13512 946
imp 45056 89
all 45057
imp 45058 89
imp 45059 89
imp 943 45060
imp 45061 89
imp 17281 45062
imp 919 45063
all 45064
all 45065
= 14951 1048
imp 45067 89
all 45068
imp 45069 89
imp 45070 89
imp 1046 45071
imp 45072 89
= 14951 1093
imp 45074 89
all 45075
imp 45076 89
imp 45077 89
imp 1091 45078
imp 45079 89
imp 45080 1134
imp 45081 89
imp 45082 89
imp 1085 45083
imp 45084 89
imp 45085 89
imp 1070 45086
imp 45087 89
imp 45088 89
imp 45073 45089
imp 45090 89
imp 45091 89
imp 1040 45092
imp 45093 89
imp 45094 89
imp 1036 45095
imp 45096 89
imp 45097 89
all 45098
imp 45099 89
imp 45100 89
all 45101
imp 45102 89
imp 45103 89
all 45104
imp 45105 89
imp 756 45106
imp 755 45107
all 45108
all 45109
imp 45110 89
imp 754 45111
imp 45112 89
imp 45113 89
imp 745 45114
imp 45115 89
imp 45116 89
imp 15132 45117
imp 45118 89
imp 45119 89
imp 735 45120
imp 45121 89
imp 35522 45122
imp 35518 45123
imp 45066 45124
imp 915 45125
imp 31244 45126
all 45127
all 45128
all 45129
all 45130
all 45131
all 45132
all 45133
all 45134
all 45135
all 45136
imp 15466 1171
imp 45138 89
imp 45139 89
imp 735 45140
imp 45141 89
imp 37975 45142
imp 35611 45143
imp 35607 45144
imp 915 45145
imp 31508 45146
all 45147
all 45148
all 45149
all 45150
all 45151
all 45152
all 45153
all 45154
all 45155
all 45156
all 45157
= 16107 810
imp 45159 89
all 45160
imp 45161 89
imp 45162 89
imp 807 45163
imp 45164 89
= 16107 858
imp 45166 89
all 45167
imp 45168 89
imp 45169 89
imp 856 45170
imp 45171 89
imp 45172 89
imp 31743 45173
imp 45174 89
imp 45175 89
imp 31731 45176
imp 45177 89
imp 45178 89
imp 45165 45179
imp 45180 89
imp 45181 89
imp 31704 45182
imp 45183 89
imp 45184 89
imp 31692 45185
imp 45186 89
imp 45187 89
imp 765 45188
imp 45189 89
imp 45190 89
imp 761 45191
imp 45192 89
imp 45193 89
all 45194
imp 45195 89
imp 45196 89
all 45197
imp 45198 89
imp 45199 89
all 45200
imp 45201 89
imp 756 45202
imp 755 45203
all 45204
all 45205
imp 45206 89
imp 754 45207
imp 45208 89
imp 45209 89
imp 745 45210
imp 45211 89
imp 45212 89
imp 15784 45213
imp 45214 89
imp 45215 89
imp 735 45216
imp 45217 89
= 15129 1004
imp 45219 89
all 45220
imp 45221 89
imp 45222 89
imp 1001 45223
imp 45224 89
imp 45225 1027
imp 919 45226
all 45227
all 45228
imp 15784 1171
imp 45230 89
imp 45231 89
imp 735 45232
imp 45233 89
imp 45229 45234
imp 35697 45235
imp 35693 45236
imp 915 45237
imp 45218 45238
all 45239
all 45240
all 45241
all 45242
all 45243
all 45244
all 45245
all 45246
all 45247
all 45248
all 45249
all 45250
imp 32002 866
imp 45252 89
imp 45253 89
imp 31990 45254
imp 45255 89
imp 45256 89
imp 817 45257
imp 45258 89
imp 45259 89
imp 31963 45260
imp 45261 89
imp 45262 89
imp 31951 45263
imp 45264 89
imp 45265 89
imp 765 45266
imp 45267 89
imp 45268 89
imp 761 45269
imp 45270 89
imp 45271 89
all 45272
imp 45273 89
imp 45274 89
all 45275
imp 45276 89
imp 45277 89
all 45278
imp 45279 89
imp 756 45280
imp 755 45281
all 45282
all 45283
imp 45284 89
imp 754 45285
imp 45286 89
imp 45287 89
imp 745 45288
imp 45289 89
imp 45290 89
imp 16110 45291
imp 45292 89
imp 45293 89
imp 735 45294
imp 45295 89
imp 16110 1171
imp 45297 89
imp 45298 89
imp 735 45299
imp 45300 89
imp 1031 45301
imp 38131 45302
imp 35783 45303
imp 915 45304
imp 45296 45305
all 45306
all 45307
all 45308
all 45309
all 45310
all 45311
all 45312
all 45313
all 45314
all 45315
all 45316
all 45317
all 45318
= 17063 794
imp 45320 89
all 45321
imp 45322 89
imp 45323 89
imp 791 45324
imp 45325 89
= 17063 841
imp 45327 89
all 45328
imp 45329 89
imp 45330 89
imp 839 45331
imp 45332 89
imp 45333 866
imp 45334 89
imp 45335 89
imp 32278 45336
imp 45337 89
imp 45338 89
imp 817 45339
imp 45340 89
imp 45341 89
imp 45326 45342
imp 45343 89
imp 45344 89
imp 32239 45345
imp 45346 89
imp 45347 89
imp 765 45348
imp 45349 89
imp 45350 89
imp 761 45351
imp 45352 89
imp 45353 89
all 45354
imp 45355 89
imp 45356 89
all 45357
imp 45358 89
imp 45359 89
all 45360
imp 45361 89
imp 756 45362
imp 755 45363
all 45364
all 45365
imp 45366 89
imp 754 45367
imp 45368 89
imp 45369 89
imp 745 45370
imp 45371 89
imp 45372 89
imp 16378 45373
imp 45374 89
imp 45375 89
imp 735 45376
imp 45377 89
= 16375 966
imp 45379 89
all 45380
imp 45381 89
imp 45382 89
imp 964 45383
imp 45384 89
imp 45385 990
imp 919 45386
all 45387
all 45388
imp 16378 1171
imp 45390 89
imp 45391 89
imp 735 45392
imp 45393 89
imp 1031 45394
imp 45389 45395
imp 35864 45396
imp 915 45397
imp 45378 45398
all 45399
all 45400
all 45401
all 45402
all 45403
all 45404
all 45405
all 45406
all 45407
all 45408
all 45409
all 45410
all 45411
all 45412
imp 32480 869
imp 45414 89
imp 45415 89
imp 817 45416
imp 45417 89
imp 45418 89
imp 801 45419
imp 45420 89
imp 45421 89
imp 32446 45422
imp 45423 89
imp 45424 89
imp 765 45425
imp 45426 89
imp 45427 89
imp 761 45428
imp 45429 89
imp 45430 89
all 45431
imp 45432 89
imp 45433 89
all 45434
imp 45435 89
imp 45436 89
all 45437
imp 45438 89
imp 756 45439
imp 755 45440
all 45441
all 45442
imp 45443 89
imp 754 45444
imp 45445 89
imp 45446 89
imp 745 45447
imp 45448 89
imp 45449 89
imp 16626 45450
imp 45451 89
imp 45452 89
imp 735 45453
imp 45454 89
imp 1031 38380
imp 994 45456
imp 38367 45457
imp 915 45458
imp 45455 45459
all 45460
all 45461
all 45462
all 45463
all 45464
all 45465
all 45466
all 45467
all 45468
all 45469
all 45470
all 45471
all 45472
all 45473
all 45474
= 19564 777
imp 45476 89
all 45477
imp 45478 89
imp 45479 89
imp 774 45480
imp 45481 89
= 19564 826
imp 45483 89
all 45484
imp 45485 89
imp 45486 89
imp 824 45487
imp 45488 89
imp 45489 869
imp 45490 89
imp 45491 89
imp 817 45492
imp 45493 89
imp 45494 89
imp 801 45495
imp 45496 89
imp 45497 89
imp 45482 45498
imp 45499 89
imp 45500 89
imp 765 45501
imp 45502 89
imp 45503 89
imp 761 45504
imp 45505 89
imp 45506 89
all 45507
imp 45508 89
imp 45509 89
all 45510
imp 45511 89
imp 45512 89
all 45513
imp 45514 89
imp 756 45515
imp 755 45516
all 45517
all 45518
imp 45519 89
imp 754 45520
imp 45521 89
imp 45522 89
imp 745 45523
imp 45524 89
imp 45525 89
imp 16860 45526
imp 45527 89
imp 45528 89
imp 735 45529
imp 45530 89
= 17253 927
imp 45532 89
all 45533
imp 45534 89
imp 45535 89
imp 925 45536
imp 45537 89
imp 45538 953
imp 919 45539
all 45540
all 45541
imp 1031 35527
imp 994 45543
imp 45542 45544
imp 915 45545
imp 45531 45546
all 45547
all 45548
all 45549
all 45550
all 45551
all 45552
all 45553
all 45554
all 45555
all 45556
all 45557
all 45558
all 45559
all 45560
all 45561
all 45562
imp 994 38594
imp 957 45564
imp 915 45565
imp 32941 45566
all 45567
all 45568
all 45569
all 45570
all 45571
all 45572
all 45573
all 45574
all 45575
all 45576
all 45577
all 45578
all 45579
all 45580
all 45581
all 45582
all 45583
spec 1199 775 3885
spec 45584 768 45585
spec 45563 792 45586
spec 45475 785 45587
spec 45413 808 45588
spec 45319 738 45589
spec 45251 958 45590
spec 45158 1002 45591
spec 45137 995 45592
spec 45055 944 45593
spec 44980 937 45594
spec 44897 981 45595
spec 44840 974 45596
spec 44758 0 45597
spec 44714 1018 45598
spec 44650 512 45599
spec 44583 364 45600
spec 44502 127 45601
spec 44391 112 45602
= 2002 974
imp 45604 89
all 45605
imp 45606 89
= 767 981
imp 45608 89
all 45609
imp 45610 89
= 2002 38993
imp 45612 89
all 45613
imp 45614 89
+ 38998 519
= 1253 45616
imp 45617 89
all 45618
imp 45619 89
imp 45620 89
imp 45615 45621
imp 45622 89
* 766 792
s 45624
= 850 45625
imp 45626 89
all 45627
imp 45628 89
* 1 45625
+ 45630 512
= 768 45631
imp 45632 89
all 45633
imp 45634 89
imp 45635 89
imp 45629 45636
imp 45637 89
* 766 808
s 45639
= 7 45640
imp 45641 89
all 45642
imp 45643 89
* 1 45640
+ 45645 5
= 785 45646
imp 45647 89
all 45648
imp 45649 89
imp 45650 89
imp 45644 45651
imp 45652 89
imp 45653 44338
imp 45638 45654
imp 45623 45655
imp 45611 45656
= 1969 937
imp 45658 89
all 45659
imp 45660 89
= 767 39046
imp 45662 89
all 45663
imp 45664 89
+ 39051 690
= 1260 45666
imp 45667 89
all 45668
imp 45669 89
imp 45670 89
imp 45665 45671
imp 45672 89
* 1968 768
s 45674
= 169 45675
imp 45676 89
all 45677
imp 45678 89
* 1 45675
+ 45680 17
= 775 45681
imp 45682 89
all 45683
imp 45684 89
imp 45685 89
imp 45679 45686
imp 45687 89
* 1968 785
s 45689
= 7 45690
imp 45691 89
all 45692
imp 45693 89
* 1 45690
+ 45695 5
= 792 45696
imp 45697 89
all 45698
imp 45699 89
imp 45700 89
imp 45694 45701
imp 45702 89
imp 45703 44437
imp 45688 45704
imp 45673 45705
imp 45661 45706
all 45707
= 3170 944
imp 45709 89
all 45710
imp 45711 89
= 665 39100
imp 45713 89
all 45714
imp 45715 89
+ 39105 112
= 2184 45717
imp 45718 89
all 45719
imp 45720 89
imp 45721 89
imp 45716 45722
imp 45723 89
* 1970 775
s 45725
= 169 45726
imp 45727 89
all 45728
imp 45729 89
* 1 45726
+ 45731 17
= 1253 45732
imp 45733 89
all 45734
imp 45735 89
imp 45736 89
imp 45730 45737
imp 45738 89
* 1970 792
s 45740
= 7 45741
imp 45742 89
all 45743
imp 45744 89
* 1 45741
+ 45746 5
= 768 45747
imp 45748 89
all 45749
imp 45750 89
imp 45751 89
imp 45745 45752
imp 45753 89
imp 45754 44532
imp 45739 45755
imp 45724 45756
imp 45712 45757
all 45758
all 45759
imp 13950 29870
all 45761
all 45762
all 45763
spec 45764 512 3885
spec 45760 364 45765
spec 45708 127 45766
spec 45657 112 45767
mp 45607 45768 3885
mp 44108 45769 3885
mp 44120 45770 3885
mp 44132 45771 3885
mp 44291 45603 45772
spec 39150 1018 39163
mp 39136 45774 39165
mp 45607 45775 3885
mp 44221 45773 45776
= 169 8628
imp 45778 89
all 45779
imp 45780 89
+ 8633 17
= 785 45782
imp 45783 89
all 45784
imp 45785 89
imp 45786 89
imp 45781 45787
imp 45788 89
= 665 944
imp 45790 89
all 45791
imp 45792 89
* 283 808
s 45794
= 7 45795
imp 45796 89
all 45797
imp 45798 89
* 1 45795
+ 45800 5
= 785 45801
imp 45802 89
all 45803
imp 45804 89
imp 45805 89
imp 45799 45806
imp 45807 89
imp 39319 45808
imp 45793 45809
imp 14979 14304
imp 28970 45811
all 45812
spec 45813 5 3885
spec 45810 1 45814
mp 28666 45815 3885
mp 14272 45816 3885
subst 45789 5 39181 39186 45817
intro 45818
intro 45819
gen 45820
gen 45821
mp 44217 45777 45822
* 283 775
s 45824
= 7 45825
imp 45826 89
all 45827
imp 45828 89
* 1 45825
+ 45830 5
= 1253 45831
imp 45832 89
all 45833
imp 45834 89
imp 45835 89
imp 45829 45836
imp 45837 89
imp 45838 39220
imp 45793 45839
imp 14272 15003
imp 28970 45841
all 45842
spec 45843 5 3885
spec 45840 1 45844
mp 28666 45845 3885
mp 14288 45846 3885
subst 39180 5 39181 39186 45847
intro 45848
intro 45849
gen 45850
gen 45851
mp 44213 45823 45852
* 283 792
s 45854
= 7 45855
imp 45856 89
all 45857
imp 45858 89
* 1 45855
+ 45860 5
= 768 45861
imp 45862 89
all 45863
imp 45864 89
imp 45865 89
imp 45859 45866
imp 45867 89
imp 45868 39277
imp 45793 45869
imp 14288 14320
imp 28970 45871
all 45872
spec 45873 5 3885
spec 45870 1 45874
mp 28666 45875 3885
mp 14304 45876 3885
subst 39247 5 39181 39186 45877
intro 45878
intro 45879
gen 45880
gen 45881
mp 44209 45853 45882
subst 44205 37145 512 37146 45883
intro 45884
= 562 39488
imp 45886 89
all 45887
imp 45888 89
+ 39493 127
= 937 45890
imp 45891 89
all 45892
imp 45893 89
imp 45894 89
imp 45889 45895
imp 45896 89
= 7 39488
imp 45898 89
all 45899
imp 45900 89
+ 39493 5
= 937 45902
imp 45903 89
all 45904
imp 45905 89
imp 45906 89
imp 45901 45907
imp 45908 89
imp 39537 104
imp 36577 45910
spec 39554 1 39592
spec 45911 112 45912
imp 45653 39621
imp 45611 45914
spec 44208 512 3885
spec 45915 1 45916
mp 45607 45917 3885
mp 44020 45918 3885
subst 39304 37145 512 37146 45919
mp 45909 45913 45920
mp 45897 45921 3885
subst 45653 1 112 45922 3885
mp 44132 45885 45923
intro 45924
= 7 45625
imp 45926 89
all 45927
imp 45928 89
+ 45630 5
= 768 45930
imp 45931 89
all 45932
imp 45933 89
imp 45934 89
imp 45929 45935
imp 45936 89
= 818 39647
imp 45938 89
all 45939
imp 45940 89
+ 39652 364
= 995 45942
imp 45943 89
all 45944
imp 45945 89
imp 45946 89
imp 45941 45947
imp 45948 89
= 169 39647
imp 45950 89
all 45951
imp 45952 89
+ 39652 17
= 995 45954
imp 45955 89
all 45956
imp 45957 89
imp 45958 89
imp 45953 45959
imp 45960 89
imp 39696 4685
imp 36757 45962
spec 39713 5 39751
spec 45963 127 45964
= 169 36176
imp 45966 89
all 45967
imp 45968 89
+ 36181 17
= 792 45970
imp 45971 89
all 45972
imp 45973 89
imp 45974 89
imp 45969 45975
imp 45976 89
imp 45937 39792
imp 45611 45978
spec 44212 512 3885
spec 45979 5 45980
mp 45607 45981 3885
mp 45977 45982 3885
subst 14172 37145 512 37146 45983
mp 45961 45965 45984
mp 45949 45985 3885
subst 45937 5 127 45986 3885
mp 44120 45925 45987
intro 45988
* 2001 1002
s 45990
= 850 45991
imp 45992 89
all 45993
imp 45994 89
* 1 45991
+ 45996 512
= 958 45997
imp 45998 89
all 45999
imp 46000 89
imp 46001 89
imp 45995 46002
imp 46003 89
= 665 45991
imp 46005 89
all 46006
imp 46007 89
+ 45996 112
= 958 46009
imp 46010 89
all 46011
imp 46012 89
imp 46013 89
imp 46008 46014
imp 46015 89
* 766 958
s 46017
= 562 46018
imp 46019 89
all 46020
imp 46021 89
* 1 46018
+ 46023 127
= 738 46024
imp 46025 89
all 46026
imp 46027 89
imp 46028 89
imp 46022 46029
imp 46030 89
= 7 46018
imp 46032 89
all 46033
imp 46034 89
+ 46023 5
= 738 46036
imp 46037 89
all 46038
imp 46039 89
imp 46040 89
imp 46035 46041
imp 46042 89
imp 46043 10308
imp 46031 46044
* 1968 738
s 46046
= 169 46047
imp 46048 89
all 46049
imp 46050 89
* 1 46047
+ 46052 17
= 808 46053
imp 46054 89
all 46055
imp 46056 89
imp 46057 89
imp 46051 46058
imp 46059 89
= 7 46047
imp 46061 89
all 46062
imp 46063 89
+ 46052 5
= 808 46065
imp 46066 89
all 46067
imp 46068 89
imp 46069 89
imp 46064 46070
imp 46071 89
imp 46072 104
imp 46060 46073
all 46074
= 169 45795
imp 46076 89
all 46077
imp 46078 89
+ 45800 17
= 785 46080
imp 46081 89
all 46082
imp 46083 89
imp 46084 89
imp 46079 46085
imp 46086 89
imp 45808 104
imp 46087 46088
all 46089
all 46090
= 792 462
imp 46092 89
all 46093
imp 46094 89
imp 46095 89
imp 460 46096
imp 46097 89
= 792 617
imp 46099 89
all 46100
imp 46101 89
imp 46102 89
imp 616 46103
imp 46104 89
imp 46105 104
imp 46098 46106
all 46107
all 46108
all 46109
spec 630 1002 3885
spec 46110 995 46111
spec 46091 512 46112
spec 46075 17 46113
spec 46045 364 46114
= 562 8643
imp 46116 89
all 46117
imp 46118 89
+ 8648 127
= 738 46120
imp 46121 89
all 46122
imp 46123 89
imp 46124 89
imp 46119 46125
imp 46126 89
= 665 36161
imp 46128 89
all 46129
imp 46130 89
+ 36166 112
= 775 46132
imp 46133 89
all 46134
imp 46135 89
imp 46136 89
imp 46131 46137
imp 46138 89
* 39447 958
s 46140
= 7 46141
imp 46142 89
all 46143
imp 46144 89
* 1 46141
+ 46146 5
= 738 46147
imp 46148 89
all 46149
imp 46150 89
imp 46151 89
imp 46145 46152
imp 46153 89
imp 39006 46154
imp 45611 46155
spec 44216 512 3885
spec 46156 17 46157
mp 45607 46158 3885
mp 46139 46159 3885
subst 46127 37145 512 37146 46160
mp 46016 46115 46161
mp 46004 46162 3885
subst 39006 17 364 46163 3885
mp 44108 45989 46164
mp 44096 3885 46165
intro 46166
gen 46167
mp 44022 44023 46168
intro 46169
dne 46170
mp 44005 3885 46171
intro 46172
gen 46173
mp 43931 43932 46174
intro 46175
dne 46176
mp 43929 3885 46177
intro 46178
gen 46179
mp 43839 43856 46180
intro 46181
dne 46182
intro 46183
= 665 974
imp 46185 89
all 46186
imp 46187 89
imp 33737 39914
imp 46188 46189
imp 934 1560
imp 20661 46191
all 46192
spec 46193 5 3885
spec 46190 1 46194
mp 2617 46195 3885
mp 973 46196 3885
subst 36509 5 39181 39186 46197
intro 46198
intro 46199
gen 46200
gen 46201
mp 43837 46184 46202
intro 46203
* 283 785
s 46205
= 7 46206
imp 46207 89
all 46208
imp 46209 89
* 1 46206
+ 46211 5
= 792 46212
imp 46213 89
all 46214
imp 46215 89
imp 46216 89
imp 46210 46217
imp 46218 89
imp 46219 36469
imp 46188 46220
imp 2380 1011
imp 20661 46222
all 46223
spec 46224 5 3885
spec 46221 1 46225
mp 2617 46226 3885
mp 934 46227 3885
subst 39942 5 39181 39186 46228
intro 46229
intro 46230
gen 46231
gen 46232
mp 43833 46204 46233
intro 46234
= 169 1087
imp 46236 89
all 46237
imp 46238 89
+ 1092 17
= 958 46240
imp 46241 89
all 46242
imp 46243 89
imp 46244 89
imp 46239 46245
imp 46246 89
imp 39853 36663
imp 46188 46248
imp 13823 973
imp 20661 46250
all 46251
spec 46252 5 3885
spec 46249 1 46253
mp 2617 46254 3885
mp 2380 46255 3885
subst 46247 5 39181 39186 46256
intro 46257
intro 46258
gen 46259
gen 46260
mp 43829 46235 46261
intro 46262
= 128 690
imp 46264 89
all 46265
imp 46266 89
imp 5883 89
imp 46268 9095
imp 9062 46269
spec 210 112 3885
spec 46270 519 46271
= 818 6
imp 46273 89
all 46274
imp 46275 89
imp 46276 9062
spec 252 112 3885
spec 46277 519 46278
mp 1613 46279 3885
mp 46267 46272 46280
mp 43825 46281 3885
mp 1204 46263 46282
mp 1773 3885 46283
intro 46284
= 1 168
imp 11334 46286
imp 733 5637
imp 11701 46288
imp 733 191
imp 33530 46290
imp 733 752
imp 33536 46292
imp 43871 8998
imp 46294 89
imp 46295 89
imp 33544 46296
imp 46297 89
imp 46298 89
imp 2617 46299
imp 46300 89
imp 46301 89
all 46302
imp 46303 89
imp 46304 89
all 46305
imp 46306 89
imp 46307 89
all 46308
imp 46309 89
imp 33540 46310
imp 33539 46311
all 46312
all 46313
imp 46314 89
imp 46293 46315
imp 46316 89
imp 46317 89
imp 46291 46318
imp 46319 89
imp 46320 89
imp 46289 46321
imp 46322 89
imp 46323 89
imp 46287 46324
imp 46325 89
* 766 757
s 46327
= 7 46328
imp 46329 89
all 46330
imp 46331 89
* 1 46328
+ 46333 5
= 1018 46334
imp 46335 89
all 46336
imp 46337 89
imp 46338 89
imp 46332 46339
imp 46340 89
= 818 46328
imp 46342 89
all 46343
imp 46344 89
+ 46333 364
= 1018 46346
imp 46347 89
all 46348
imp 46349 89
imp 46350 89
imp 46345 46351
imp 46352 89
* 1968 1018
s 46354
= 850 46355
imp 46356 89
all 46357
imp 46358 89
* 1 46355
+ 46360 512
= 974 46361
imp 46362 89
all 46363
imp 46364 89
imp 46365 89
imp 46359 46366
imp 46367 89
= 7 46355
imp 46369 89
all 46370
imp 46371 89
+ 46360 5
= 974 46373
imp 46374 89
all 46375
imp 46376 89
imp 46377 89
imp 46372 46378
imp 46379 89
imp 46380 40994
imp 46368 46381
* 1970 974
s 46383
= 169 46384
imp 46385 89
all 46386
imp 46387 89
* 1 46384
+ 46389 17
= 981 46390
imp 46391 89
all 46392
imp 46393 89
imp 46394 89
imp 46388 46395
imp 46396 89
= 7 46384
imp 46398 89
all 46399
imp 46400 89
+ 46389 5
= 981 46402
imp 46403 89
all 46404
imp 46405 89
imp 46406 89
imp 46401 46407
imp 46408 89
imp 46409 104
imp 46397 46410
all 46411
= 169 39901
imp 46413 89
all 46414
imp 46415 89
+ 39906 17
= 937 46417
imp 46418 89
all 46419
imp 46420 89
imp 46421 89
imp 46416 46422
imp 46423 89
imp 39914 104
imp 46424 46425
all 46426
all 46427
= 944 462
imp 46429 89
all 46430
imp 46431 89
imp 46432 89
imp 460 46433
imp 46434 89
= 944 617
imp 46436 89
all 46437
imp 46438 89
imp 46439 89
imp 616 46440
imp 46441 89
imp 46442 104
imp 46435 46443
all 46444
all 46445
all 46446
spec 630 757 3885
spec 46447 690 46448
spec 46428 519 46449
spec 46412 127 46450
spec 46382 1 46451
mp 46353 46452 3885
subst 39834 112 519 3885 3885
mp 46341 46453 46454
imp 11334 33648
= 364 792
imp 191 46457
imp 11701 46458
imp 191 11336
imp 33530 46460
imp 191 11703
imp 33536 46462
= 3157 8139
imp 46464 89
all 46465
imp 46466 89
+ 8144 974
= 1002 46468
imp 46469 89
all 46470
imp 46471 89
imp 46472 89
imp 46467 46473
imp 46474 89
imp 46475 89
imp 8973 46476
imp 46477 89
imp 46478 89
imp 8961 46479
imp 46480 89
imp 46481 89
imp 8949 46482
imp 46483 89
imp 46484 89
imp 8937 46485
imp 46486 89
imp 46487 89
imp 43871 46488
imp 46489 89
imp 46490 89
imp 33544 46491
imp 46492 89
imp 46493 89
imp 2617 46494
imp 46495 89
imp 46496 89
all 46497
imp 46498 89
imp 46499 89
all 46500
imp 46501 89
imp 46502 89
all 46503
imp 46504 89
imp 27287 46505
imp 33539 46506
all 46507
all 46508
imp 46509 89
imp 46463 46510
imp 46511 89
imp 46512 89
imp 46461 46513
imp 46514 89
imp 46515 89
imp 46459 46516
imp 46517 89
imp 46518 89
imp 46456 46519
imp 46520 89
= 850 36358
imp 46522 89
all 46523
imp 46524 89
+ 36363 512
= 981 46526
imp 46527 89
all 46528
imp 46529 89
imp 46530 89
imp 46525 46531
imp 46532 89
= 2002 36385
imp 46534 89
all 46535
imp 46536 89
+ 36390 519
= 937 46538
imp 46539 89
all 46540
imp 46541 89
imp 46542 89
imp 46537 46543
imp 46544 89
= 512 1
imp 36410 46546
imp 46545 46547
spec 36442 364 36495
spec 46548 5 46549
mp 46533 46550 3885
subst 1888 112 519 3885 3885
mp 39390 46551 46552
imp 191 12294
imp 11337 46457
imp 752 46555
imp 10722 33993
imp 24288 33999
= 17 6
= 850 921
imp 46560 89
all 46561
imp 46562 89
+ 926 512
= 785 46564
imp 46565 89
all 46566
imp 46567 89
imp 46568 89
imp 46563 46569
imp 46570 89
imp 46571 46488
imp 46572 89
imp 46573 89
imp 33544 46574
imp 46575 89
imp 46576 89
imp 2617 46577
imp 46578 89
imp 46579 89
all 46580
imp 46581 89
imp 46582 89
all 46583
imp 46584 89
imp 46585 89
all 46586
imp 46587 89
imp 34002 46588
imp 46559 46589
all 46590
all 46591
imp 46592 89
imp 46558 46593
imp 46594 89
imp 46595 89
imp 46557 46596
imp 46597 89
imp 46598 89
imp 46556 46599
imp 46600 89
imp 46601 89
imp 46554 46602
imp 46603 89
= 2002 36552
imp 46605 89
all 46606
imp 46607 89
+ 36557 519
= 944 46609
imp 46610 89
all 46611
imp 46612 89
imp 46613 89
imp 46608 46614
imp 46615 89
= 767 36579
imp 46617 89
all 46618
imp 46619 89
+ 36584 690
= 995 46621
imp 46622 89
all 46623
imp 46624 89
imp 46625 89
imp 46620 46626
imp 46627 89
= 519 1
imp 36604 46629
imp 46628 46630
spec 36636 512 36689
spec 46631 17 46632
mp 46616 46633 3885
= 562 1102
imp 46635 89
all 46636
imp 46637 89
+ 1107 127
= 995 46639
imp 46640 89
all 46641
imp 46642 89
imp 46643 89
imp 46638 46644
imp 46645 89
subst 46646 112 519 3885 3885
mp 39525 46634 46647
imp 11705 46555
= 4057 921
imp 46650 89
all 46651
imp 46652 89
+ 926 937
= 785 46654
imp 46655 89
all 46656
imp 46657 89
imp 46658 89
imp 46653 46659
imp 46660 89
imp 46661 46488
imp 46662 89
imp 46663 89
imp 6967 46664
imp 46665 89
imp 46666 89
imp 683 46667
imp 46668 89
imp 46669 89
all 46670
imp 46671 89
imp 46672 89
all 46673
imp 46674 89
imp 46675 89
all 46676
imp 46677 89
imp 34002 46678
imp 34001 46679
all 46680
all 46681
imp 46682 89
imp 34000 46683
imp 46684 89
imp 46685 89
imp 33994 46686
imp 46687 89
imp 46688 89
imp 46649 46689
imp 46690 89
imp 46691 89
imp 33988 46692
imp 46693 89
+ 0 519
= 39446 1
refl 112
law 46697
subst 10856 112 519 3885 46698
spec 3 519 3885
subst 46696 519 112 46699 46700
= 37331 690
imp 46702 89
all 46703
imp 46704 89
= 127 785
imp 11336 46706
imp 11704 46707
= 3219 1255
imp 46709 89
all 46710
imp 46711 89
+ 1261 981
= 1260 46713
imp 46714 89
all 46715
imp 46716 89
imp 46717 89
imp 46712 46718
imp 46719 89
= 3170 835
imp 46721 89
all 46722
imp 46723 89
+ 840 1018
= 792 46725
imp 46726 89
all 46727
imp 46728 89
imp 46729 89
imp 46724 46730
imp 46731 89
imp 46732 89
imp 1320 46733
imp 46734 89
imp 46735 89
imp 1308 46736
imp 46737 89
imp 46738 89
imp 1293 46739
imp 46740 89
imp 46741 89
imp 1281 46742
imp 46743 89
imp 46744 89
imp 46720 46745
imp 46746 89
imp 46747 89
imp 33881 46748
imp 46749 89
imp 46750 89
imp 28666 46751
imp 46752 89
imp 46753 89
all 46754
imp 46755 89
imp 46756 89
all 46757
imp 46758 89
imp 46759 89
all 46760
imp 46761 89
imp 33877 46762
imp 33876 46763
all 46764
all 46765
imp 46766 89
imp 33875 46767
imp 46768 89
imp 46769 89
imp 33869 46770
imp 46771 89
imp 46772 89
imp 46708 46773
imp 46774 89
imp 46775 89
imp 33863 46776
imp 46777 89
imp 11337 5637
imp 11705 46779
= 4057 7946
imp 46781 89
all 46782
imp 46783 89
+ 7951 937
= 2184 46785
imp 46786 89
all 46787
imp 46788 89
imp 46789 89
imp 46784 46790
imp 46791 89
imp 46792 14035
imp 46793 89
imp 46794 89
imp 37431 46795
imp 46796 89
imp 46797 89
imp 28792 46798
imp 46799 89
imp 46800 89
all 46801
imp 46802 89
imp 46803 89
all 46804
imp 46805 89
imp 46806 89
all 46807
imp 46808 89
imp 34002 46809
imp 34001 46810
all 46811
all 46812
imp 46813 89
imp 34212 46814
imp 46815 89
imp 46816 89
imp 34210 46817
imp 46818 89
imp 46819 89
imp 46780 46820
imp 46821 89
imp 46822 89
imp 34206 46823
imp 46824 89
= 20149 757
imp 46826 89
all 46827
imp 46828 89
imp 28350 44210
all 46830
all 46831
imp 28350 44206
all 46833
all 46834
imp 15003 37161
imp 28350 46836
all 46837
all 46838
imp 46661 8998
imp 46840 89
imp 46841 89
imp 37514 46842
imp 46843 89
imp 46844 89
imp 37510 46845
imp 46846 89
imp 46847 89
all 46848
imp 46849 89
imp 46850 89
all 46851
imp 46852 89
imp 46853 89
all 46854
imp 46855 89
imp 34002 46856
imp 34001 46857
all 46858
all 46859
imp 46860 89
imp 34212 46861
imp 46862 89
imp 46863 89
imp 34210 46864
imp 46865 89
imp 46866 89
imp 46780 46867
imp 46868 89
imp 46869 89
imp 34206 46870
imp 46871 89
imp 46839 46872
imp 46835 46873
imp 46832 46874
imp 46829 46875
imp 46825 46876
imp 6959 6520
= 4219 2186
imp 46879 89
all 46880
imp 46881 89
+ 2192 944
= 2191 46883
imp 46884 89
all 46885
imp 46886 89
imp 46887 89
imp 46882 46888
imp 46889 89
imp 46890 14562
imp 46891 89
imp 46892 89
imp 37554 46893
imp 46894 89
imp 46895 89
imp 28970 46896
imp 46897 89
imp 46898 89
all 46899
imp 46900 89
imp 46901 89
all 46902
imp 46903 89
imp 46904 89
all 46905
imp 46906 89
imp 756 46907
imp 34375 46908
all 46909
all 46910
imp 46911 89
imp 34374 46912
imp 46913 89
imp 46914 89
imp 34369 46915
imp 46916 89
imp 46917 89
imp 46878 46918
imp 46919 89
imp 46920 89
imp 34366 46921
imp 46922 89
= 11795 1018
imp 46924 89
all 46925
imp 46926 89
imp 20661 44347
all 46928
all 46929
imp 20661 43826
all 46931
all 46932
imp 20661 43830
all 46934
all 46935
imp 42080 1474
imp 46937 89
imp 46938 89
imp 37622 46939
imp 46940 89
imp 46941 89
imp 37618 46942
imp 46943 89
imp 46944 89
all 46945
imp 46946 89
imp 46947 89
all 46948
imp 46949 89
imp 46950 89
all 46951
imp 46952 89
imp 756 46953
imp 34375 46954
all 46955
all 46956
imp 46957 89
imp 34374 46958
imp 46959 89
imp 46960 89
imp 34369 46961
imp 46962 89
imp 46963 89
imp 46878 46964
imp 46965 89
imp 46966 89
imp 34366 46967
imp 46968 89
imp 46936 46969
imp 46933 46970
imp 46930 46971
imp 46927 46972
imp 46923 46973
all 46974
imp 42176 14837
imp 46976 89
imp 46977 89
imp 29088 46978
imp 46979 89
imp 46980 89
all 46981
imp 46982 89
imp 46983 89
all 46984
imp 46985 89
imp 46986 89
all 46987
imp 46988 89
imp 756 46989
imp 755 46990
all 46991
all 46992
imp 46993 89
imp 754 46994
imp 46995 89
imp 46996 89
imp 745 46997
imp 46998 89
imp 46999 89
imp 6666 47000
imp 47001 89
imp 47002 89
imp 735 47003
imp 47004 89
+ 974 1
= 47006 974
imp 47007 89
all 47008
imp 47009 89
+ 0 1002
= 169 47011
imp 47012 89
all 47013
imp 47014 89
= 7 47011
imp 47016 89
all 47017
imp 47018 89
imp 47019 8672
imp 47020 89
imp 47021 89
imp 47015 47022
imp 47023 89
imp 47024 89
all 47025
imp 47026 89
imp 47027 89
all 47028
imp 47029 89
imp 47030 89
all 47031
imp 47032 89
imp 756 47033
imp 755 47034
all 47035
all 47036
imp 47037 89
imp 754 47038
imp 47039 89
imp 47040 89
imp 745 47041
imp 47042 89
imp 47043 89
imp 6666 47044
imp 47045 89
imp 47046 89
imp 735 47047
imp 47048 89
imp 44209 47049
imp 44213 47050
imp 44217 47051
imp 47010 47052
imp 47005 47053
all 47054
all 47055
= 128 981
imp 47057 89
all 47058
imp 47059 89
imp 37693 881
imp 47061 89
imp 47062 89
imp 37689 47063
imp 47064 89
imp 47065 89
all 47066
imp 47067 89
imp 47068 89
all 47069
imp 47070 89
imp 47071 89
all 47072
imp 47073 89
imp 756 47074
imp 755 47075
all 47076
all 47077
imp 47078 89
imp 754 47079
imp 47080 89
imp 47081 89
imp 745 47082
imp 47083 89
imp 47084 89
imp 2166 47085
imp 47086 89
imp 47087 89
imp 735 47088
imp 47089 89
imp 44353 47090
imp 44350 47091
imp 44346 47092
imp 47060 47093
imp 2300 47094
all 47095
all 47096
all 47097
imp 919 44442
all 47099
all 47100
imp 919 44214
all 47102
all 47103
imp 919 44210
all 47105
all 47106
imp 7312 37718
imp 47108 89
imp 47109 89
imp 735 47110
imp 47111 89
imp 47107 47112
imp 47104 47113
imp 47101 47114
imp 915 47115
imp 29648 47116
all 47117
all 47118
all 47119
all 47120
* 936 958
s 47122
= 7 47123
imp 47124 89
all 47125
imp 47126 89
* 1 47123
+ 47128 5
= 738 47129
imp 47130 89
all 47131
imp 47132 89
imp 47133 89
imp 47127 47134
imp 47135 89
imp 13823 47136
imp 919 47137
all 47138
all 47139
imp 1040 1348
imp 47141 89
imp 47142 89
imp 1036 47143
imp 47144 89
imp 47145 89
all 47146
imp 47147 89
imp 47148 89
all 47149
imp 47150 89
imp 47151 89
all 47152
imp 47153 89
imp 756 47154
imp 755 47155
all 47156
all 47157
imp 47158 89
imp 754 47159
imp 47160 89
imp 47161 89
imp 745 47162
imp 47163 89
imp 47164 89
imp 7457 47165
imp 47166 89
imp 47167 89
imp 735 47168
imp 47169 89
imp 47140 47170
imp 34961 47171
imp 34942 47172
imp 915 47173
imp 29806 47174
all 47175
all 47176
all 47177
all 47178
all 47179
= 808 1020
imp 47181 89
all 47182
imp 47183 89
imp 47184 89
imp 1017 47185
imp 47186 89
imp 14272 47187
imp 919 47188
all 47189
all 47190
= 768 1078
imp 47192 89
all 47193
imp 47194 89
imp 47195 89
imp 1076 47196
imp 47197 89
= 768 1123
imp 47199 89
all 47200
imp 47201 89
imp 47202 89
imp 1121 47203
imp 47204 89
imp 47205 89
imp 14010 47206
imp 47207 89
imp 47208 89
imp 7974 47209
imp 47210 89
imp 47211 89
imp 47198 47212
imp 47213 89
imp 47214 89
imp 13986 47215
imp 47216 89
imp 47217 89
imp 7959 47218
imp 47219 89
imp 47220 89
imp 1040 47221
imp 47222 89
imp 47223 89
imp 1036 47224
imp 47225 89
imp 47226 89
all 47227
imp 47228 89
imp 47229 89
all 47230
imp 47231 89
imp 47232 89
all 47233
imp 47234 89
imp 756 47235
imp 755 47236
all 47237
all 47238
imp 47239 89
imp 754 47240
imp 47241 89
imp 47242 89
imp 745 47243
imp 47244 89
imp 47245 89
imp 7602 47246
imp 47247 89
imp 47248 89
imp 735 47249
imp 47250 89
imp 47191 47251
imp 44718 47252
imp 35044 47253
imp 915 47254
imp 29867 47255
all 47256
all 47257
all 47258
all 47259
all 47260
all 47261
imp 14641 1027
imp 919 47263
all 47264
all 47265
imp 14537 1131
imp 47267 89
imp 47268 89
imp 14525 47269
imp 47270 89
imp 47271 89
imp 1085 47272
imp 47273 89
imp 47274 89
imp 14501 47275
imp 47276 89
imp 47277 89
imp 14489 47278
imp 47279 89
imp 47280 89
imp 1040 47281
imp 47282 89
imp 47283 89
imp 1036 47284
imp 47285 89
imp 47286 89
all 47287
imp 47288 89
imp 47289 89
all 47290
imp 47291 89
imp 47292 89
all 47293
imp 47294 89
imp 756 47295
imp 755 47296
all 47297
all 47298
imp 47299 89
imp 754 47300
imp 47301 89
imp 47302 89
imp 745 47303
imp 47304 89
imp 47305 89
imp 13345 47306
imp 47307 89
imp 47308 89
imp 735 47309
imp 47310 89
imp 47266 47311
imp 34942 47312
imp 34923 47313
imp 915 47314
imp 29982 47315
all 47316
all 47317
all 47318
all 47319
all 47320
all 47321
all 47322
= 775 983
imp 47324 89
all 47325
imp 47326 89
imp 47327 89
imp 980 47328
imp 47329 89
imp 15491 47330
imp 919 47331
all 47332
all 47333
imp 14979 1027
imp 919 47335
all 47336
all 47337
= 2184 1063
imp 47339 89
all 47340
imp 47341 89
imp 47342 89
imp 1061 47343
imp 47344 89
= 2184 1108
imp 47346 89
all 47347
imp 47348 89
imp 47349 89
imp 1106 47350
imp 47351 89
imp 47352 1131
imp 47353 89
imp 47354 89
imp 14797 47355
imp 47356 89
imp 47357 89
imp 1085 47358
imp 47359 89
imp 47360 89
imp 47345 47361
imp 47362 89
imp 47363 89
imp 14758 47364
imp 47365 89
imp 47366 89
imp 1040 47367
imp 47368 89
imp 47369 89
imp 1036 47370
imp 47371 89
imp 47372 89
all 47373
imp 47374 89
imp 47375 89
all 47376
imp 47377 89
imp 47378 89
all 47379
imp 47380 89
imp 756 47381
imp 755 47382
all 47383
all 47384
imp 47385 89
imp 754 47386
imp 47387 89
imp 47388 89
imp 745 47389
imp 47390 89
imp 47391 89
imp 13423 47392
imp 47393 89
imp 47394 89
imp 735 47395
imp 47396 89
imp 47338 47397
imp 47334 47398
imp 35025 47399
imp 915 47400
imp 30138 47401
all 47402
all 47403
all 47404
all 47405
all 47406
all 47407
all 47408
all 47409
imp 15809 990
imp 919 47411
all 47412
all 47413
imp 2227 1134
imp 47415 89
imp 47416 89
imp 1085 47417
imp 47418 89
imp 47419 89
imp 1070 47420
imp 47421 89
imp 47422 89
imp 2183 47423
imp 47424 89
imp 47425 89
imp 1040 47426
imp 47427 89
imp 47428 89
imp 1036 47429
imp 47430 89
imp 47431 89
all 47432
imp 47433 89
imp 47434 89
all 47435
imp 47436 89
imp 47437 89
all 47438
imp 47439 89
imp 756 47440
imp 755 47441
all 47442
all 47443
imp 47444 89
imp 754 47445
imp 47446 89
imp 47447 89
imp 745 47448
imp 47449 89
imp 47450 89
imp 13515 47451
imp 47452 89
imp 47453 89
imp 735 47454
imp 47455 89
imp 35154 47456
imp 47414 47457
imp 35150 47458
imp 915 47459
imp 30318 47460
all 47461
all 47462
all 47463
all 47464
all 47465
all 47466
all 47467
all 47468
all 47469
= 2191 946
imp 47471 89
all 47472
imp 47473 89
imp 47474 89
imp 943 47475
imp 47476 89
imp 16651 47477
imp 919 47478
all 47479
all 47480
imp 16135 990
imp 919 47482
all 47483
all 47484
= 13512 1048
imp 47486 89
all 47487
imp 47488 89
imp 47489 89
imp 1046 47490
imp 47491 89
= 13512 1093
imp 47493 89
all 47494
imp 47495 89
imp 47496 89
imp 1091 47497
imp 47498 89
imp 47499 1134
imp 47500 89
imp 47501 89
imp 1085 47502
imp 47503 89
imp 47504 89
imp 1070 47505
imp 47506 89
imp 47507 89
imp 47492 47508
imp 47509 89
imp 47510 89
imp 1040 47511
imp 47512 89
imp 47513 89
imp 1036 47514
imp 47515 89
imp 47516 89
all 47517
imp 47518 89
imp 47519 89
all 47520
imp 47521 89
imp 47522 89
all 47523
imp 47524 89
imp 756 47525
imp 755 47526
all 47527
all 47528
imp 47529 89
imp 754 47530
imp 47531 89
imp 47532 89
imp 745 47533
imp 47534 89
imp 47535 89
imp 13607 47536
imp 47537 89
imp 47538 89
imp 735 47539
imp 47540 89
imp 35250 47541
imp 47485 47542
imp 47481 47543
imp 915 47544
imp 30520 47545
all 47546
all 47547
all 47548
all 47549
all 47550
all 47551
all 47552
all 47553
all 47554
all 47555
imp 16885 953
imp 919 47557
all 47558
all 47559
imp 13700 1171
imp 47561 89
imp 47562 89
imp 735 47563
imp 47564 89
imp 35354 47565
imp 35350 47566
imp 47560 47567
imp 915 47568
imp 30722 47569
all 47570
all 47571
all 47572
all 47573
all 47574
all 47575
all 47576
all 47577
all 47578
all 47579
all 47580
= 15129 810
imp 47582 89
all 47583
imp 47584 89
imp 47585 89
imp 807 47586
imp 47587 89
= 15129 858
imp 47589 89
all 47590
imp 47591 89
imp 47592 89
imp 856 47593
imp 47594 89
imp 47595 89
imp 30890 47596
imp 47597 89
imp 47598 89
imp 30878 47599
imp 47600 89
imp 47601 89
imp 47588 47602
imp 47603 89
imp 47604 89
imp 30851 47605
imp 47606 89
imp 47607 89
imp 30839 47608
imp 47609 89
imp 47610 89
imp 765 47611
imp 47612 89
imp 47613 89
imp 761 47614
imp 47615 89
imp 47616 89
all 47617
imp 47618 89
imp 47619 89
all 47620
imp 47621 89
imp 47622 89
all 47623
imp 47624 89
imp 756 47625
imp 755 47626
all 47627
all 47628
imp 47629 89
imp 754 47630
imp 47631 89
imp 47632 89
imp 745 47633
imp 47634 89
imp 47635 89
imp 14954 47636
imp 47637 89
imp 47638 89
imp 735 47639
imp 47640 89
imp 17091 953
imp 919 47642
all 47643
all 47644
= 13604 1004
imp 47646 89
all 47647
imp 47648 89
imp 47649 89
imp 1001 47650
imp 47651 89
imp 47652 1027
imp 919 47653
all 47654
all 47655
imp 14954 1171
imp 47657 89
imp 47658 89
imp 735 47659
imp 47660 89
imp 47656 47661
imp 35430 47662
imp 47645 47663
imp 915 47664
imp 47641 47665
all 47666
all 47667
all 47668
all 47669
all 47670
all 47671
all 47672
all 47673
all 47674
all 47675
all 47676
all 47677
imp 31186 866
imp 47679 89
imp 47680 89
imp 31174 47681
imp 47682 89
imp 47683 89
imp 817 47684
imp 47685 89
imp 47686 89
imp 31147 47687
imp 47688 89
imp 47689 89
imp 31135 47690
imp 47691 89
imp 47692 89
imp 765 47693
imp 47694 89
imp 47695 89
imp 761 47696
imp 47697 89
imp 47698 89
all 47699
imp 47700 89
imp 47701 89
all 47702
imp 47703 89
imp 47704 89
all 47705
imp 47706 89
imp 756 47707
imp 755 47708
all 47709
all 47710
imp 47711 89
imp 754 47712
imp 47713 89
imp 47714 89
imp 745 47715
imp 47716 89
imp 47717 89
imp 15132 47718
imp 47719 89
imp 47720 89
imp 735 47721
imp 47722 89
imp 15132 1171
imp 47724 89
imp 47725 89
imp 735 47726
imp 47727 89
imp 1031 47728
imp 35518 47729
imp 35514 47730
imp 915 47731
imp 47723 47732
all 47733
all 47734
all 47735
all 47736
all 47737
all 47738
all 47739
all 47740
all 47741
all 47742
all 47743
all 47744
all 47745
= 16375 794
imp 47747 89
all 47748
imp 47749 89
imp 47750 89
imp 791 47751
imp 47752 89
= 16375 841
imp 47754 89
all 47755
imp 47756 89
imp 47757 89
imp 839 47758
imp 47759 89
imp 47760 866
imp 47761 89
imp 47762 89
imp 31438 47763
imp 47764 89
imp 47765 89
imp 817 47766
imp 47767 89
imp 47768 89
imp 47753 47769
imp 47770 89
imp 47771 89
imp 31399 47772
imp 47773 89
imp 47774 89
imp 765 47775
imp 47776 89
imp 47777 89
imp 761 47778
imp 47779 89
imp 47780 89
all 47781
imp 47782 89
imp 47783 89
all 47784
imp 47785 89
imp 47786 89
all 47787
imp 47788 89
imp 756 47789
imp 755 47790
all 47791
all 47792
imp 47793 89
imp 754 47794
imp 47795 89
imp 47796 89
imp 745 47797
imp 47798 89
imp 47799 89
imp 15466 47800
imp 47801 89
imp 47802 89
imp 735 47803
imp 47804 89
= 15463 966
imp 47806 89
all 47807
imp 47808 89
imp 47809 89
imp 964 47810
imp 47811 89
imp 47812 990
imp 919 47813
all 47814
all 47815
imp 1031 45142
imp 47816 47817
imp 35607 47818
imp 915 47819
imp 47805 47820
all 47821
all 47822
all 47823
all 47824
all 47825
all 47826
all 47827
all 47828
all 47829
all 47830
all 47831
all 47832
all 47833
all 47834
imp 31731 869
imp 47836 89
imp 47837 89
imp 817 47838
imp 47839 89
imp 47840 89
imp 801 47841
imp 47842 89
imp 47843 89
imp 31692 47844
imp 47845 89
imp 47846 89
imp 765 47847
imp 47848 89
imp 47849 89
imp 761 47850
imp 47851 89
imp 47852 89
all 47853
imp 47854 89
imp 47855 89
all 47856
imp 47857 89
imp 47858 89
all 47859
imp 47860 89
imp 756 47861
imp 755 47862
all 47863
all 47864
imp 47865 89
imp 754 47866
imp 47867 89
imp 47868 89
imp 745 47869
imp 47870 89
imp 47871 89
imp 15784 47872
imp 47873 89
imp 47874 89
imp 735 47875
imp 47876 89
imp 1031 45234
imp 994 47878
imp 35693 47879
imp 915 47880
imp 47877 47881
all 47882
all 47883
all 47884
all 47885
all 47886
all 47887
all 47888
all 47889
all 47890
all 47891
all 47892
all 47893
all 47894
all 47895
all 47896
= 17253 777
imp 47898 89
all 47899
imp 47900 89
imp 47901 89
imp 774 47902
imp 47903 89
= 17253 826
imp 47905 89
all 47906
imp 47907 89
imp 47908 89
imp 824 47909
imp 47910 89
imp 47911 869
imp 47912 89
imp 47913 89
imp 817 47914
imp 47915 89
imp 47916 89
imp 801 47917
imp 47918 89
imp 47919 89
imp 47904 47920
imp 47921 89
imp 47922 89
imp 765 47923
imp 47924 89
imp 47925 89
imp 761 47926
imp 47927 89
imp 47928 89
all 47929
imp 47930 89
imp 47931 89
all 47932
imp 47933 89
imp 47934 89
all 47935
imp 47936 89
imp 756 47937
imp 755 47938
all 47939
all 47940
imp 47941 89
imp 754 47942
imp 47943 89
imp 47944 89
imp 745 47945
imp 47946 89
imp 47947 89
imp 16110 47948
imp 47949 89
imp 47950 89
imp 735 47951
imp 47952 89
= 16623 927
imp 47954 89
all 47955
imp 47956 89
imp 47957 89
imp 925 47958
imp 47959 89
imp 47960 953
imp 919 47961
all 47962
all 47963
imp 994 45302
imp 47964 47965
imp 915 47966
imp 47953 47967
all 47968
all 47969
all 47970
all 47971
all 47972
all 47973
all 47974
all 47975
all 47976
all 47977
all 47978
all 47979
all 47980
all 47981
all 47982
all 47983
imp 994 45395
imp 957 47985
imp 915 47986
imp 17475 47987
all 47988
all 47989
all 47990
all 47991
all 47992
all 47993
all 47994
all 47995
all 47996
all 47997
all 47998
all 47999
all 48000
all 48001
all 48002
all 48003
all 48004
spec 1199 785 3885
spec 48005 808 48006
spec 47984 738 48007
spec 47897 958 48008
spec 47835 1002 48009
spec 47746 995 48010
spec 47678 944 48011
spec 47581 937 48012
spec 47556 981 48013
spec 47470 974 48014
spec 47410 1018 48015
spec 47323 757 48016
spec 47262 690 48017
spec 47180 0 48018
spec 47121 519 48019
spec 47098 519 48020
spec 47056 512 48021
spec 46975 364 48022
spec 46877 127 48023
mp 46778 48024 3885
spec 92 519 3885
mp 46705 48025 48026
mp 43829 48027 46261
mp 43833 48028 46233
mp 43837 48029 46202
subst 46694 46695 112 46701 48030
subst 46604 512 17 46648 48031
subst 46521 364 5 46553 48032
subst 46326 127 1 46455 48033
mp 1773 3885 48034
intro 48035
mp 43825 46285 48036
intro 48037
dne 48038
intro 48039
intro 48040
intro 48041
intro 48042
gen 48043
gen 48044
gen 48045
gen 48046
intro 48047
intro 48048
intro 48049
intro 48050
intro 48051
intro 48052
intro 48053
intro 48054
gen 48055
gen 48056
gen 48057
gen 48058
gen 48059
gen 48060
gen 48061
gen 48062
gen 48063
gen 48064
gen 48065
gen 48066
gen 48067
gen 48068
gen 48069
gen 48070
gen 48071
mp 1806 43823 48072
intro 48073
mp 735 3885 3885
mp 741 3885 3885
mp 745 3885 3885
mp 754 3885 3885
= 364 168
= 1969 8231
imp 48080 89
all 48081
imp 48082 89
+ 8236 757
= 1253 48084
imp 48085 89
all 48086
imp 48087 89
imp 48088 89
imp 48083 48089
imp 48090 89
= 2002 8628
imp 48092 89
all 48093
imp 48094 89
+ 8633 519
= 785 48096
imp 48097 89
all 48098
imp 48099 89
imp 48100 89
imp 48095 48101
imp 48102 89
imp 48103 89
imp 8286 48104
imp 48105 89
imp 48106 89
imp 14821 48107
imp 48108 89
imp 48109 89
imp 29680 48110
imp 48111 89
imp 48112 89
imp 8256 48113
imp 48114 89
imp 48115 89
imp 48091 48116
imp 48117 89
imp 48118 89
imp 33544 48119
imp 48120 89
imp 48121 89
imp 2617 48122
imp 48123 89
imp 48124 89
all 48125
imp 48126 89
imp 48127 89
all 48128
imp 48129 89
imp 48130 89
all 48131
imp 48132 89
imp 33540 48133
imp 48079 48134
= 3170 1255
imp 48136 89
all 48137
imp 48138 89
+ 1261 1018
= 1260 48140
imp 48141 89
all 48142
imp 48143 89
imp 48144 89
imp 48139 48145
imp 48146 89
= 767 835
imp 48148 89
all 48149
imp 48150 89
+ 840 690
= 792 48152
imp 48153 89
all 48154
imp 48155 89
imp 48156 89
imp 48151 48157
imp 48158 89
imp 48159 89
imp 1320 48160
imp 48161 89
imp 48162 89
imp 1308 48163
imp 48164 89
imp 48165 89
imp 1293 48166
imp 48167 89
imp 48168 89
imp 1281 48169
imp 48170 89
imp 48171 89
imp 48147 48172
imp 48173 89
imp 48174 89
imp 33652 48175
imp 48176 89
imp 48177 89
imp 28350 48178
imp 48179 89
imp 48180 89
all 48181
imp 48182 89
imp 48183 89
all 48184
imp 48185 89
imp 48186 89
all 48187
imp 48188 89
imp 33648 48189
imp 33647 48190
all 48191
spec 48192 5 3885
spec 48135 1 48193
mp 755 48194 3885
mp 756 48195 3885
+ 981 1018
= 169 48197
imp 48198 89
all 48199
imp 48200 89
= 7 48197
imp 48202 89
all 48203
imp 48204 89
= 818 997
imp 48206 89
all 48207
imp 48208 89
+ 1003 364
= 1002 48210
imp 48211 89
all 48212
imp 48213 89
imp 48214 89
imp 48209 48215
imp 48216 89
imp 8656 33572
imp 48218 89
imp 48219 89
imp 14148 48220
imp 48221 89
imp 48222 89
imp 48217 48223
imp 48224 89
imp 48225 89
imp 33556 48226
imp 48227 89
imp 48228 89
imp 48205 48229
imp 48230 89
imp 48231 89
imp 48201 48232
imp 48233 89
imp 48234 89
all 48235
imp 48236 89
imp 48237 89
all 48238
imp 48239 89
imp 48240 89
all 48241
imp 48242 89
+ 937 974
= 169 48244
imp 48245 89
all 48246
imp 48247 89
= 7 48244
imp 48249 89
all 48250
imp 48251 89
= 850 1042
imp 48253 89
all 48254
imp 48255 89
+ 1047 512
= 958 48257
imp 48258 89
all 48259
imp 48260 89
imp 48261 89
imp 48256 48262
imp 48263 89
= 2002 852
imp 48265 89
all 48266
imp 48267 89
+ 857 519
= 808 48269
imp 48270 89
all 48271
imp 48272 89
imp 48273 89
imp 48268 48274
imp 48275 89
imp 48276 33680
imp 48277 89
imp 48278 89
imp 1691 48279
imp 48280 89
imp 48281 89
imp 48264 48282
imp 48283 89
imp 48284 89
imp 33664 48285
imp 48286 89
imp 48287 89
imp 48252 48288
imp 48289 89
imp 48290 89
imp 48248 48291
imp 48292 89
imp 48293 89
all 48294
imp 48295 89
imp 48296 89
all 48297
imp 48298 89
imp 48299 89
all 48300
imp 48301 89
+ 944 981
= 169 48303
imp 48304 89
all 48305
imp 48306 89
= 7 48303
imp 48308 89
all 48309
imp 48310 89
= 2002 960
imp 48312 89
all 48313
imp 48314 89
+ 965 519
= 738 48316
imp 48317 89
all 48318
imp 48319 89
imp 48320 89
imp 48315 48321
imp 48322 89
= 767 8628
imp 48324 89
all 48325
imp 48326 89
+ 8633 690
= 785 48328
imp 48329 89
all 48330
imp 48331 89
imp 48332 89
imp 48327 48333
imp 48334 89
imp 48335 33801
imp 48336 89
imp 48337 89
imp 8949 48338
imp 48339 89
imp 48340 89
imp 48323 48341
imp 48342 89
imp 48343 89
imp 33785 48344
imp 48345 89
imp 48346 89
imp 48311 48347
imp 48348 89
imp 48349 89
imp 48307 48350
imp 48351 89
imp 48352 89
all 48353
imp 48354 89
imp 48355 89
all 48356
imp 48357 89
imp 48358 89
all 48359
imp 48360 89
= 818 1057
imp 48362 89
all 48363
imp 48364 89
+ 1062 364
= 995 48366
imp 48367 89
all 48368
imp 48369 89
imp 48370 89
imp 48365 48371
imp 48372 89
imp 1100 33677
imp 48374 89
imp 48375 89
imp 48276 48376
imp 48377 89
imp 48378 89
imp 48373 48379
imp 48380 89
imp 48381 89
imp 48264 48382
imp 48383 89
imp 48384 89
imp 33664 48385
imp 48386 89
imp 48387 89
imp 48252 48388
imp 48389 89
imp 48390 89
imp 48248 48391
imp 48392 89
imp 48393 89
all 48394
imp 48395 89
imp 48396 89
all 48397
imp 48398 89
spec 48359 17 3885
+ 981 112
s 48401
+ 48402 1
= 48403 48197
imp 48404 89
all 48405
imp 48406 89
* 48402 958
s 48408
= 1969 48409
imp 48410 89
all 48411
imp 48412 89
* 1 48409
+ 48414 757
= 738 48415
imp 48416 89
all 48417
imp 48418 89
imp 48419 89
imp 48413 48420
imp 48421 89
* 48402 995
s 48423
= 818 48424
imp 48425 89
all 48426
imp 48427 89
* 1 48424
+ 48429 364
= 1002 48430
imp 48431 89
all 48432
imp 48433 89
imp 48434 89
imp 48428 48435
imp 48436 89
* 48402 937
s 48438
= 562 48439
imp 48440 89
all 48441
imp 48442 89
* 1 48439
+ 48444 127
= 944 48445
imp 48446 89
all 48447
imp 48448 89
imp 48449 89
imp 48443 48450
imp 48451 89
imp 39765 33569
imp 48453 89
imp 48454 89
imp 8656 48455
imp 48456 89
imp 48457 89
imp 48452 48458
imp 48459 89
imp 48460 89
imp 48437 48461
imp 48462 89
imp 48463 89
imp 48422 48464
imp 48465 89
imp 48466 89
imp 48205 48467
imp 48468 89
imp 48469 89
imp 48407 48470
imp 48471 89
imp 48472 89
all 48473
imp 48474 89
spec 48397 20174 3885
= 20279 1032
imp 48477 89
all 48478
imp 48479 89
+ 40679 1
= 48481 1032
imp 48482 89
all 48483
imp 48484 89
* 20278 1002
s 48486
= 767 48487
imp 48488 89
all 48489
imp 48490 89
* 1 48487
+ 48492 690
= 958 48493
imp 48494 89
all 48495
imp 48496 89
imp 48497 89
imp 48491 48498
imp 48499 89
* 20278 944
s 48501
= 562 48502
imp 48503 89
all 48504
imp 48505 89
* 1 48502
+ 48507 127
= 995 48508
imp 48509 89
all 48510
imp 48511 89
imp 48512 89
imp 48506 48513
imp 48514 89
* 20278 981
s 48516
= 665 48517
imp 48518 89
all 48519
imp 48520 89
* 1 48517
+ 48522 112
= 937 48523
imp 48524 89
all 48525
imp 48526 89
imp 48527 89
imp 48521 48528
imp 48529 89
* 40679 1002
s 48531
= 818 48532
imp 48533 89
all 48534
imp 48535 89
* 1 48532
+ 48537 364
= 958 48538
imp 48539 89
all 48540
imp 48541 89
imp 48542 89
imp 48536 48543
imp 48544 89
* 40679 944
s 48546
= 665 48547
imp 48548 89
all 48549
imp 48550 89
* 1 48547
+ 48552 112
= 995 48553
imp 48554 89
all 48555
imp 48556 89
imp 48557 89
imp 48551 48558
imp 48559 89
* 40679 981
s 48561
= 850 48562
imp 48563 89
all 48564
imp 48565 89
* 1 48562
+ 48567 512
= 937 48568
imp 48569 89
all 48570
imp 48571 89
imp 48572 89
imp 48566 48573
imp 48574 89
imp 48575 89
imp 48560 48576
imp 48577 89
imp 48578 89
imp 48545 48579
imp 48580 89
imp 48581 89
imp 48530 48582
imp 48583 89
imp 48584 89
imp 48515 48585
imp 48586 89
imp 48587 89
imp 48500 48588
imp 48589 89
imp 48590 89
imp 48485 48591
imp 48592 89
imp 48593 89
imp 48480 48594
imp 48595 89
spec 48473 11795 3885
+ 17 974
s 48598
+ 48599 1
= 48600 1032
imp 48601 89
all 48602
imp 48603 89
= 20279 48599
imp 48605 89
all 48606
imp 48607 89
+ 112 981
s 48609
= 48403 48610
imp 48611 89
all 48612
imp 48613 89
+ 48610 1
= 48615 5
imp 48616 89
all 48617
imp 48618 89
= 48403 5
imp 48620 89
all 48621
imp 48622 89
imp 48619 48623
imp 48614 48624
+ 1018 690
+ 937 127
s 48627
+ 48628 1
= 48629 17
imp 48630 89
all 48631
imp 48632 89
= 48629 5
imp 48634 89
all 48635
imp 48636 89
imp 108 48637
imp 48633 48638
all 48639
+ 5 1018
s 48641
s 20174
spec 125 48643 3885
spec 48640 48642 48644
spec 48625 48626 48645
= 48643 48642
= 20278 1
imp 48648 48623
spec 110 48643 3885
spec 48649 48642 48650
+ 51 48641
= 1 48599
= 48599 1
+ 48641 51
+ 48598 51
= 48656 1
+ 5 11780
spec 40698 1018 40704
+ 5 11792
+ 17 40706
= 48661 25
+ 1 974
= 47006 48663
spec 15 1018 3885
spec 48664 51 48665
refl 48660
law 48667
subst 48662 11792 11780 48666 48668
+ 48598 1
+ 17 47006
= 48670 48671
spec 40722 1018 40723
spec 48672 51 48673
subst 48657 48660 48658 48669 48674
subst 48657 48658 48652 48659 48675
= 1 48656
+ 48641 0
s 48678
+ 48598 0
s 48680
= 48681 193
add0 48641
law 48683
refl 48679
law 48685
subst 48682 48678 48641 48684 48686
addS 48641 0
law 48688
subst 48657 48679 48642 48687 48689
refl 48655
law 48691
subst 48677 48655 48642 48690 48692
subst 48654 48655 48652 48676 48693
refl 48642
law 48695
subst 48653 48642 48652 48694 48696
= 20278 193
spec 48664 5 48665
refl 48643
law 48700
subst 48698 20174 48641 48699 48701
subst 48648 48642 48655 48693 48702
subst 48648 48655 48652 48676 48703
subst 48648 48652 48642 48697 48704
mp 48647 48651 48705
mp 48608 48646 48706
+ 757 974
+ 48708 1
= 48709 1032
imp 48710 89
all 48711
imp 48712 89
= 48600 48708
imp 48714 89
all 48715
imp 48716 89
+ 1018 981
= 48615 48718
imp 48719 89
all 48720
imp 48721 89
+ 48718 1
= 48723 5
imp 48724 89
all 48725
imp 48726 89
imp 48727 48619
imp 48722 48728
+ 127 937
s 48730
+ 48731 1
= 48732 17
imp 48733 89
all 48734
imp 48735 89
= 48732 5
imp 48737 89
all 48738
imp 48739 89
imp 108 48740
imp 48736 48741
all 48742
+ 690 1018
spec 125 48642 3885
spec 48743 48744 48745
spec 48729 48626 48746
= 665 1018
imp 48748 89
all 48749
imp 48750 89
= 40531 5
imp 48752 89
all 48753
imp 48754 89
= 48615 20174
imp 48756 89
all 48757
imp 48758 89
imp 48755 48759
imp 48751 48760
= 722 20266
imp 48762 89
all 48763
imp 48764 89
imp 108 48765
imp 29625 48766
all 48767
spec 40831 690 40832
spec 48768 1018 48769
spec 48761 1018 48770
mp 761 48771 3885
spec 92 1018 3885
mp 47010 48772 48773
mp 48717 48747 48774
= 48744 48626
= 48708 1
imp 48777 48727
spec 110 48744 3885
spec 48778 48626 48779
= 1 1032
spec 48664 690 48665
refl 48626
law 48783
subst 48781 48626 48744 48782 48784
mp 48776 48780 48785
mp 48713 48775 48786
mp 48604 48707 48787
mp 48480 3885 48788
+ 40678 1
= 48790 1032
imp 48791 89
all 48792
imp 48793 89
= 48481 40678
imp 48795 89
all 48796
imp 48797 89
= 40637 5
imp 48799 89
all 48800
imp 48801 89
= 20294 5
imp 48803 89
all 48804
imp 48805 89
imp 48802 48806
imp 40645 48807
= 40596 17
imp 48809 89
all 48810
imp 48811 89
imp 108 40660
imp 48812 48813
all 48814
s 11796
s 11795
spec 125 48817 3885
spec 48815 48816 48818
spec 48808 48626 48819
= 48817 48816
= 40679 1
imp 48822 48806
spec 110 48817 3885
spec 48823 48816 48824
+ 51 11796
= 1 40678
= 40678 1
+ 11796 51
= 40691 1
+ 1 11780
+ 5 216
= 48832 10459
spec 34 1 3885
spec 33 51 48834
spec 48833 1018 48835
+ 1 11792
= 40707 8
refl 48837
law 48839
subst 48838 11792 11780 48666 48840
+ 40677 1
+ 5 47006
= 48842 48843
spec 23 1 3885
spec 22 1018 48845
spec 48844 51 48846
subst 48830 48837 48831 48841 48847
subst 48830 48831 48826 48836 48848
= 1 40691
+ 11796 0
s 48851
= 40730 193
add0 11796
law 48854
refl 48852
law 48856
subst 48853 48851 11796 48855 48857
addS 11796 0
law 48859
subst 48830 48852 48816 48858 48860
refl 48829
law 48862
subst 48850 48829 48816 48861 48863
subst 48828 48829 48826 48849 48864
refl 48816
law 48866
subst 48827 48816 48826 48865 48867
= 40679 193
spec 48664 1 48665
refl 48817
law 48871
subst 48869 11795 11796 48870 48872
subst 48822 48816 48829 48864 48873
subst 48822 48829 48826 48849 48874
subst 48822 48826 48816 48868 48875
mp 48821 48825 48876
mp 48798 48820 48877
= 48790 48708
imp 48879 89
all 48880
imp 48881 89
= 40637 48718
imp 48883 89
all 48884
imp 48885 89
imp 48727 48802
imp 48886 48887
= 40652 17
imp 48889 89
all 48890
imp 48891 89
imp 108 40656
imp 48892 48893
all 48894
spec 125 48816 3885
spec 48895 48744 48896
spec 48888 48626 48897
= 40637 20174
imp 48899 89
all 48900
imp 48901 89
imp 48755 48902
imp 2617 48903
+ 112 17
s 48905
+ 48906 1
= 48907 20266
imp 48908 89
all 48909
imp 48910 89
imp 108 48911
imp 46188 48912
all 48913
spec 731 1 3885
spec 730 690 48915
spec 48914 1018 48916
spec 48904 1018 48917
mp 765 48918 3885
mp 47010 48919 48773
mp 48882 48898 48920
mp 48713 48921 48786
mp 48794 48878 48922
mp 48485 3885 48923
= 7 48409
imp 48925 89
all 48926
imp 48927 89
+ 48414 5
= 738 48929
imp 48930 89
all 48931
imp 48932 89
imp 48933 89
imp 48928 48934
imp 48935 89
imp 45838 48936
imp 46188 48937
spec 34279 5 3885
spec 48938 519 48939
= 20149 1018
imp 48941 89
all 48942
imp 48943 89
= 11795 5
imp 48945 89
all 48946
imp 48947 89
imp 48948 9066
imp 48751 48949
spec 9079 690 9080
spec 48950 757 48951
mp 761 48952 3885
mp 48944 48953 3885
mp 2617 48940 48954
mp 784 48955 3885
mp 48500 3885 48956
= 7 48424
imp 48958 89
all 48959
imp 48960 89
+ 48429 5
= 1002 48962
imp 48963 89
all 48964
imp 48965 89
imp 48966 89
imp 48961 48967
imp 48968 89
imp 45868 48969
imp 46188 48970
spec 34298 5 3885
spec 48971 112 48972
mp 2617 48973 48954
mp 801 48974 3885
mp 48515 3885 48975
= 7 48439
imp 48977 89
all 48978
imp 48979 89
+ 48444 5
= 944 48981
imp 48982 89
all 48983
imp 48984 89
imp 48985 89
imp 48980 48986
imp 48987 89
imp 45808 48988
imp 46188 48989
spec 34317 5 3885
spec 48990 17 48991
mp 2617 48992 48954
mp 817 48993 3885
mp 48530 3885 48994
spec 34279 1 3885
spec 34128 127 48996
imp 48948 186
imp 2617 48998
spec 9455 690 9456
spec 48999 757 49000
mp 765 49001 3885
mp 48944 49002 3885
mp 33544 48997 49003
mp 833 49004 3885
mp 48545 3885 49005
spec 34298 1 3885
spec 34109 17 49007
mp 33544 49008 49003
mp 848 49009 3885
mp 48560 3885 49010
spec 34317 1 3885
spec 34090 364 49012
mp 33544 49013 49003
mp 865 49014 3885
mp 48575 49011 49015
intro 49016
mp 48578 49006 49017
intro 49018
mp 48581 48995 49019
intro 49020
mp 48584 48976 49021
intro 49022
mp 48587 48957 49023
intro 49024
mp 48590 48924 49025
intro 49026
mp 48593 48789 49027
intro 49028
mp 48596 48597 49029
intro 49030
mp 48475 48476 49031
intro 49032
mp 48399 48400 49033
intro 49034
intro 49035
mp 865 3885 3885
intro 49037
intro 49038
mp 867 3885 49039
intro 49040
dne 49041
mp 865 49036 49042
intro 49043
mp 848 3885 3885
intro 49045
intro 49046
mp 867 3885 49047
intro 49048
dne 49049
mp 848 49044 49050
intro 49051
mp 868 3885 3885
intro 49053
intro 49054
mp 870 3885 49055
intro 49056
dne 49057
mp 868 49052 49058
intro 49059
mp 833 3885 3885
intro 49061
intro 49062
mp 870 3885 49063
intro 49064
dne 49065
mp 833 49060 49066
intro 49067
mp 871 3885 3885
intro 49069
intro 49070
mp 873 3885 49071
intro 49072
dne 49073
mp 871 49068 49074
intro 49075
mp 817 3885 3885
intro 49077
intro 49078
mp 873 3885 49079
intro 49080
dne 49081
mp 817 49076 49082
intro 49083
mp 874 3885 3885
intro 49085
intro 49086
mp 876 3885 49087
intro 49088
dne 49089
mp 874 49084 49090
intro 49091
mp 801 3885 3885
intro 49093
intro 49094
mp 876 3885 49095
intro 49096
dne 49097
mp 801 49092 49098
intro 49099
mp 877 3885 3885
intro 49101
intro 49102
mp 879 3885 49103
intro 49104
dne 49105
mp 877 49100 49106
intro 49107
mp 784 3885 3885
intro 49109
intro 49110
mp 879 3885 49111
intro 49112
dne 49113
mp 784 49108 49114
intro 49115
mp 880 3885 3885
intro 49117
intro 49118
mp 882 3885 49119
intro 49120
dne 49121
mp 880 49116 49122
intro 49123
mp 765 3885 3885
intro 49125
intro 49126
mp 882 3885 49127
intro 49128
dne 49129
mp 765 49124 49130
intro 49131
mp 883 3885 3885
intro 49133
intro 49134
mp 885 3885 49135
intro 49136
dne 49137
mp 883 49132 49138
intro 49139
mp 761 3885 3885
intro 49141
intro 49142
mp 885 3885 49143
intro 49144
dne 49145
mp 761 49140 49146
intro 49147
mp 886 49148 3885
mp 48361 3885 49149
intro 49150
gen 49151
mp 888 3885 49152
intro 49153
dne 49154
mp 48302 3885 49155
intro 49156
gen 49157
mp 891 3885 49158
intro 49159
dne 49160
mp 48243 3885 49161
intro 49162
gen 49163
mp 894 48196 49164
intro 49165
dne 49166
intro 49167
intro 49168
gen 49169
gen 49170
mp 1164 48078 49171
intro 49172
mp 1167 48077 49173
intro 49174
mp 1170 48076 49175
intro 49176
mp 1173 48075 49177
intro 49178
intro 49179
mp 899 3885 3885
intro 49181
intro 49182
mp 901 3885 49183
intro 49184
dne 49185
mp 899 49180 49186
intro 49187
intro 48078
intro 49189
mp 901 3885 49190
intro 49191
dne 49192
mp 754 49188 49193
intro 49194
mp 902 3885 3885
intro 49196
intro 49197
mp 904 3885 49198
intro 49199
dne 49200
mp 902 49195 49201
intro 49202
intro 48077
intro 49204
mp 904 3885 49205
intro 49206
dne 49207
mp 745 49203 49208
intro 49209
mp 905 3885 3885
intro 49211
intro 49212
mp 907 3885 49213
intro 49214
dne 49215
mp 905 49210 49216
intro 49217
intro 48076
intro 49219
mp 907 3885 49220
intro 49221
dne 49222
mp 741 49218 49223
intro 49224
mp 908 3885 3885
intro 49226
intro 49227
mp 910 3885 49228
intro 49229
dne 49230
mp 908 49225 49231
intro 49232
intro 48075
intro 49234
mp 910 3885 49235
intro 49236
dne 49237
mp 735 49233 49238
intro 49239
mp 911 49240 3885
intro 49241
intro 49242
intro 49243
intro 49244
intro 49245
gen 49246
gen 49247
gen 49248
gen 49249
gen 49250
gen 49251
gen 49252
gen 49253
gen 49254
gen 49255
gen 49256
gen 49257
gen 49258
gen 49259
gen 49260
gen 49261
gen 49262
gen 49263
gen 49264
mp 1200 48074 49265
intro 49266
= 40050 135
imp 49268 89
all 49269
imp 49270 89
= 722 40049
imp 49272 89
all 49273
imp 49274 89
+ 364 112
s 49276
+ 49277 1
= 49278 40065
imp 49279 89
all 49280
imp 49281 89
= 49278 5
imp 49283 89
all 49284
imp 49285 89
imp 40074 49286
imp 49282 49287
+ 512 127
s 49289
+ 49290 1
= 49291 17
imp 49292 89
all 49293
imp 49294 89
= 49291 5
imp 49296 89
all 49297
imp 49298 89
imp 108 49299
imp 49295 49300
all 49301
spec 125 2104 3885
spec 49302 40017 49303
spec 49288 25 49304
= 2104 40017
= 721 1
imp 49307 49286
spec 110 2104 3885
spec 49308 40017 49309
= 1 40049
s 128
= 562 49312
spec 11 112 3885
spec 49313 5 49314
refl 40017
law 49316
subst 49311 40017 2104 49315 49317
mp 49306 49310 49318
mp 49275 49305 49319
= 818 127
imp 49321 89
all 49322
imp 49323 89
+ 127 5
= 40066 49325
imp 49326 89
all 49327
imp 49328 89
imp 121 49329
imp 49324 49330
= 850 364
imp 49332 89
all 49333
imp 49334 89
+ 849 17
+ 49336 1
= 49337 475
imp 49338 89
all 49339
imp 49340 89
imp 108 49341
imp 49335 49342
all 49343
= 2002 112
imp 49345 89
all 49346
imp 49347 89
+ 2001 17
+ 49349 1
= 49350 135
imp 49351 89
all 49352
imp 49353 89
imp 108 49354
imp 49348 49355
all 49356
all 49357
spec 144 283 3885
spec 49358 17 49359
spec 49344 5 49360
spec 49331 1 49361
mp 720 49362 3885
mp 108 49363 3885
mp 49271 49320 49364
intro 49365
intro 49366
gen 49367
gen 49368
gen 49369
gen 49370
mp 732 49267 49371
intro 49372
imp 363 268
imp 229 49374
all 49375
+ 40821 1
= 49377 5
imp 49378 89
all 49379
imp 49380 89
imp 49381 89
imp 49376 49382
imp 49383 89
imp 49384 89
imp 229 49385
imp 49386 89
imp 49387 89
all 49388
+ 512 112
+ 49390 1
= 49391 5
imp 49392 89
all 49393
imp 49394 89
imp 49395 89
imp 271 49396
imp 49397 89
imp 49398 89
imp 229 49399
imp 49400 89
imp 49401 89
all 49402
imp 49403 89
spec 281 113 3885
spec 49404 5 49405
* 563 5
s 49407
= 562 49408
imp 49409 89
all 49410
imp 49411 89
* 1 49408
+ 49413 127
= 17 49414
imp 49415 89
all 49416
imp 49417 89
imp 49418 89
imp 49412 49419
imp 49420 89
imp 919 40397
all 49422
all 49423
imp 49424 89
imp 49421 49425
imp 49426 89
imp 49427 89
all 49428
imp 49429 89
imp 49430 89
all 49431
imp 49432 89
imp 699 650
imp 683 49434
all 49435
all 49436
imp 49437 89
all 49438
imp 33521 268
imp 229 49440
all 49441
imp 29530 650
imp 919 49443
all 49444
all 49445
imp 49446 89
all 49447
imp 49448 89
imp 9106 49449
imp 49442 49450
imp 229 49451
= 34572 5
imp 49453 89
all 49454
imp 49455 89
imp 1541 650
imp 511 49457
all 49458
all 49459
imp 49460 89
all 49461
imp 49462 89
imp 49456 49463
imp 271 49464
imp 229 49465
all 49466
= 974 521
imp 49468 89
all 49469
imp 49470 89
imp 49471 89
imp 518 49472
imp 49473 89
imp 49474 650
imp 511 49475
all 49476
all 49477
imp 49478 89
all 49479
imp 49480 89
imp 39148 49481
imp 271 49482
imp 229 49483
all 49484
all 49485
spec 663 127 3885
spec 49486 112 49487
spec 49467 17 49488
spec 49452 1 49489
mp 229 49490 3885
mp 49376 49491 3885
= 9058 40821
imp 49493 89
all 49494
imp 49495 89
= 9098 49390
imp 49497 89
all 49498
imp 49499 89
imp 49395 9106
imp 49500 49501
= 34572 17
imp 49503 89
all 49504
imp 49505 89
imp 108 49456
imp 49506 49507
all 49508
spec 125 127 3885
spec 49509 49325 49510
spec 49502 1 49511
= 49325 49325
spec 49494 5 3885
refl 49325
law 49515
mp 49513 49514 49516
intro 49517
mp 49496 49512 49518
mp 49381 49519 3885
mp 9062 49492 49520
imp 2065 89
imp 41127 49522
imp 49523 89
imp 49524 89
all 49525
imp 49526 89
imp 49527 89
all 49528
imp 49529 89
* 563 112
s 49531
= 562 49532
imp 49533 89
all 49534
imp 49535 89
* 1 49532
+ 49537 127
= 5 49538
imp 49539 89
all 49540
imp 49541 89
imp 49542 89
imp 49536 49543
imp 49544 89
= 127 2394
imp 49546 89
all 49547
imp 49548 89
imp 49549 89
imp 2392 49550
imp 49551 89
= 112 2394
imp 49553 89
all 49554
imp 49555 89
imp 49556 89
imp 2392 49557
imp 49558 89
imp 49552 49559
imp 919 49560
all 49561
all 49562
imp 49563 89
imp 49545 49564
imp 49565 89
imp 49566 89
all 49567
imp 33521 416
imp 229 49569
all 49570
= 8 512
imp 49572 89
all 49573
imp 49574 89
imp 49575 497
imp 229 49576
all 49577
* 849 127
s 49579
= 169 49580
imp 49581 89
all 49582
imp 49583 89
* 1 49580
+ 49585 17
= 5 49586
imp 49587 89
all 49588
imp 49589 89
imp 49590 89
imp 49584 49591
imp 49592 89
= 364 521
imp 49594 89
all 49595
imp 49596 89
imp 49597 89
imp 518 49598
imp 49599 89
imp 49600 535
imp 2061 49601
all 49602
all 49603
imp 49604 89
imp 49593 49605
imp 49606 89
imp 49607 89
all 49608
imp 49609 89
imp 264 49610
imp 49578 49611
imp 493 49612
imp 264 368
imp 229 49614
all 49615
= 169 384
imp 49617 89
all 49618
imp 49619 89
+ 9905 17
= 5 49621
imp 49622 89
all 49623
imp 49624 89
imp 49625 89
imp 49620 49626
imp 49627 89
= 512 692
imp 49629 89
all 49630
imp 49631 89
imp 49632 89
imp 689 49633
imp 49634 89
= 112 692
imp 49636 89
all 49637
imp 49638 89
imp 49639 89
imp 689 49640
imp 49641 89
imp 49635 49642
imp 511 49643
all 49644
all 49645
imp 49646 89
imp 49628 49647
imp 49648 89
imp 49649 89
all 49650
imp 49651 89
imp 363 49652
imp 49616 49653
imp 359 49654
all 49655
spec 551 1 3885
spec 550 5 49657
spec 49656 112 49658
spec 49613 17 49659
mp 225 49660 3885
mp 49571 49661 3885
= 49391 17
imp 49663 89
all 49664
imp 49665 89
= 113 49390
imp 49667 89
all 49668
imp 49669 89
+ 519 127
= 128 49671
imp 49672 89
all 49673
imp 49674 89
+ 49671 1
= 49676 5
imp 49677 89
all 49678
imp 49679 89
imp 49680 635
imp 49675 49681
= 9058 17
imp 49683 89
all 49684
imp 49685 89
imp 108 9062
imp 49686 49687
all 49688
spec 125 17 3885
spec 49689 40821 49690
spec 49682 5 49691
+ 17 364
= 49693 40821
spec 49668 364 3885
+ 1 112
= 113 49696
spec 15 17 3885
spec 49697 364 49698
mp 49694 49695 49699
intro 49700
mp 49670 49692 49701
mp 49666 49702 3885
mp 117 49662 49703
= 850 41140
imp 49705 89
all 49706
imp 49707 89
+ 41145 512
= 17 49709
imp 49710 89
all 49711
imp 49712 89
imp 49713 89
imp 49708 49714
imp 49715 89
imp 40116 89
imp 49716 49717
imp 49718 89
imp 49719 89
all 49720
imp 49721 89
imp 49722 89
all 49723
imp 49724 89
spec 49723 1 3885
imp 29530 49559
imp 919 49727
all 49728
all 49729
imp 49730 89
imp 49545 49731
imp 49732 89
spec 49525 17 3885
mp 49545 3885 3885
= 665 690
imp 49736 89
all 49737
imp 49738 89
* 283 512
s 49740
= 7 49741
imp 49742 89
all 49743
imp 49744 89
* 1 49741
+ 49746 5
= 364 49747
imp 49748 89
all 49749
imp 49750 89
imp 49751 89
imp 49745 49752
imp 49753 89
= 127 49747
imp 49755 89
all 49756
imp 49757 89
imp 49758 89
imp 49745 49759
imp 49760 89
imp 49754 49761
imp 49739 49762
= 364 692
imp 49764 89
all 49765
imp 49766 89
imp 49767 89
imp 689 49768
imp 49769 89
imp 49635 49770
imp 761 49771
all 49772
spec 49773 5 3885
spec 49763 1 49774
mp 919 49775 3885
= 7 9872
imp 49777 89
all 49778
imp 49779 89
+ 9877 5
= 1018 49781
imp 49782 89
all 49783
imp 49784 89
imp 49785 89
imp 49780 49786
imp 49787 89
imp 49788 49754
imp 49739 49789
imp 29359 49635
imp 761 49791
all 49792
spec 49793 5 3885
spec 49790 1 49794
mp 919 49795 3885
mp 29530 49796 3885
mp 49552 49776 49797
intro 49798
intro 49799
gen 49800
gen 49801
mp 49730 49735 49802
intro 49803
mp 49733 49734 49804
intro 49805
mp 49527 49726 49806
intro 49807
intro 49808
mp 49563 3885 3885
intro 49810
intro 49811
mp 49565 3885 49812
intro 49813
dne 49814
mp 49563 49809 49815
intro 49816
intro 49735
intro 49818
mp 49565 3885 49819
intro 49820
dne 49821
mp 49545 49817 49822
intro 49823
mp 49566 49824 3885
mp 49725 3885 49825
intro 49826
gen 49827
mp 49568 49704 49828
intro 49829
dne 49830
mp 49530 3885 49831
intro 49832
gen 49833
mp 49439 49521 49834
intro 49835
dne 49836
intro 49837
mp 49381 3885 3885
intro 49839
intro 49840
mp 49383 3885 49841
intro 49842
dne 49843
mp 49381 49838 49844
intro 49845
mp 49376 3885 3885
intro 49847
intro 49848
mp 49383 3885 49849
intro 49850
dne 49851
mp 49376 49846 49852
intro 49853
mp 49384 3885 3885
intro 49855
intro 49856
mp 49386 3885 49857
intro 49858
dne 49859
mp 49384 49854 49860
intro 49861
mp 229 3885 3885
intro 49863
intro 49864
mp 49386 3885 49865
intro 49866
dne 49867
mp 229 49862 49868
intro 49869
mp 49387 49870 3885
mp 49433 3885 49871
intro 49872
gen 49873
mp 49389 49406 49874
intro 49875
dne 49876
gen 49877
gen 49878
gen 49879
gen 49880
mp 716 49373 49881
intro 49882
imp 699 49559
imp 2365 49884
all 49885
all 49886
imp 49887 89
all 49888
imp 49889 89
imp 264 49890
all 49891
= 25 17
imp 49893 89
all 49894
imp 49895 89
spec 49891 5 3885
spec 92 5 3885
mp 49896 49897 49898
intro 49899
= 169 561
imp 49901 89
all 49902
imp 49903 89
imp 49904 49884
all 49905
all 49906
imp 49907 89
all 49908
imp 49909 89
imp 423 49910
imp 49891 49911
all 49912
imp 22873 651
all 49914
all 49915
imp 49916 89
all 49917
imp 49918 89
imp 40228 49919
ind 49891
= 0 318
imp 49922 89
all 49923
imp 49924 89
imp 49925 89
imp 307 49926
imp 49927 89
imp 2401 49928
imp 22873 49929
all 49930
all 49931
spec 49917 0 3885
mp 49932 49933 40246
intro 49934
intro 49935
mp 49920 49921 49936
mp 264 3885 3885
imp 29530 535
imp 40133 49939
all 49940
all 49941
imp 49942 89
all 49943
imp 49944 89
= 519 49747
imp 49946 89
all 49947
imp 49948 89
imp 49949 89
imp 49745 49950
imp 49951 89
imp 49952 89
all 49953
spec 40300 5 40306
imp 1541 49642
imp 40261 49956
all 49957
all 49958
imp 49959 89
all 49960
imp 49961 89
= 169 1596
imp 49963 89
all 49964
imp 49965 89
+ 1601 17
= 5 49967
imp 49968 89
all 49969
imp 49970 89
imp 49971 89
imp 49966 49972
imp 49973 89
imp 49770 49642
imp 683 49975
all 49976
all 49977
imp 49978 89
imp 49974 49979
imp 49980 89
imp 49981 89
all 49982
= 216 364
imp 49984 89
all 49985
imp 49986 89
= 59 512
imp 49988 89
all 49989
imp 49990 89
imp 33521 49991
imp 229 49992
all 49993
* 563 512
s 49995
= 169 49996
imp 49997 89
all 49998
imp 49999 89
* 1 49996
+ 50001 17
= 5 50002
imp 50003 89
all 50004
imp 50005 89
imp 50006 89
imp 50000 50007
imp 50008 89
= 512 29523
imp 50010 89
all 50011
imp 50012 89
imp 50013 89
imp 29522 50014
imp 50015 89
= 112 29523
imp 50017 89
all 50018
imp 50019 89
imp 50020 89
imp 29522 50021
imp 50022 89
imp 50016 50023
imp 919 50024
all 50025
all 50026
imp 50027 89
imp 50009 50028
imp 50029 89
imp 50030 89
all 50031
imp 50032 89
imp 33521 50033
imp 49994 50034
imp 49987 50035
= 216 512
imp 50037 89
all 50038
imp 50039 89
= 59 519
imp 50041 89
all 50042
imp 50043 89
imp 264 50044
imp 229 50045
all 50046
= 5 9893
imp 50048 89
all 50049
imp 50050 89
imp 50051 89
imp 9891 50052
imp 50053 89
= 519 1534
imp 50055 89
all 50056
imp 50057 89
imp 50058 89
imp 1532 50059
imp 50060 89
= 112 1534
imp 50062 89
all 50063
imp 50064 89
imp 50065 89
imp 1532 50066
imp 50067 89
imp 50061 50068
imp 511 50069
all 50070
all 50071
imp 50072 89
imp 50054 50073
imp 50074 89
imp 50075 89
all 50076
imp 50077 89
imp 49575 50078
imp 50047 50079
imp 50040 50080
all 50081
= 690 521
imp 50083 89
all 50084
imp 50085 89
imp 50086 89
imp 518 50087
imp 50088 89
imp 50089 535
imp 511 50090
all 50091
all 50092
imp 50093 89
imp 507 50094
imp 50095 89
imp 50096 89
all 50097
imp 50098 89
imp 264 50099
imp 500 50100
imp 493 50101
all 50102
all 50103
spec 551 5 3885
spec 50104 112 50105
spec 50082 17 50106
spec 50036 1 50107
mp 359 50108 3885
= 8 519
imp 50110 89
all 50111
imp 50112 89
imp 50113 49991
imp 229 50114
spec 50115 1 3885
mp 229 50116 3885
= 128 512
imp 50118 89
all 50119
imp 50120 89
= 25 364
imp 50122 89
all 50123
imp 50124 89
imp 9062 108
imp 50125 50126
spec 125 1 3885
spec 124 112 50128
spec 50127 364 50129
mp 363 50130 3885
mp 50121 50131 3885
mp 49575 50117 50132
intro 50133
intro 50134
gen 50135
mp 371 50109 50136
= 34572 127
imp 50138 89
all 50139
imp 50140 89
imp 39148 108
imp 40896 50142
spec 124 512 50128
spec 50143 112 50144
= 8 690
imp 50146 89
all 50147
imp 50148 89
imp 2507 50149
= 8 757
imp 50151 89
all 50152
imp 50153 89
imp 29530 50154
all 50155
= 1018 318
imp 50157 89
all 50158
imp 50159 89
imp 50160 89
imp 307 50161
imp 50162 89
= 8 1018
imp 50164 89
all 50165
imp 50166 89
imp 50163 50167
all 50168
all 50169
spec 556 512 3885
spec 50170 364 50171
spec 50156 17 50172
spec 50150 1 50173
mp 49952 50174 3885
mp 50113 50145 50175
mp 50141 50176 3885
mp 363 50137 50177
imp 29359 50023
imp 40282 50179
all 50180
all 50181
imp 50182 89
all 50183
imp 50184 89
spec 50183 1 3885
= 5 364
imp 50187 89
= 665 519
imp 50189 89
all 50190
imp 50191 89
* 283 690
s 50193
= 7 50194
imp 50195 89
all 50196
imp 50197 89
* 1 50194
+ 50199 5
= 512 50200
imp 50201 89
all 50202
imp 50203 89
imp 50204 89
imp 50198 50205
imp 50206 89
= 127 50200
imp 50208 89
all 50209
imp 50210 89
imp 50211 89
imp 50198 50212
imp 50213 89
imp 50207 50214
imp 50192 50215
= 364 1534
imp 50217 89
all 50218
imp 50219 89
imp 50220 89
imp 1532 50221
imp 50222 89
imp 50061 50223
imp 2061 50224
all 50225
spec 50226 5 3885
spec 50216 1 50227
mp 683 50228 3885
imp 39868 50207
imp 50192 50230
imp 1522 50061
imp 2061 50232
all 50233
spec 50234 5 3885
spec 50231 1 50235
mp 683 50236 3885
mp 1541 50237 3885
mp 49770 50229 50238
intro 50239
= 25 512
imp 50241 89
all 50242
imp 50243 89
spec 40899 364 40900
spec 20611 364 20612
mp 40261 50246 3885
mp 50244 50245 50247
mp 50188 50248 3885
mp 683 50240 50249
mp 49642 3885 50250
intro 50251
= 169 7032
imp 50253 89
all 50254
imp 50255 89
+ 7037 17
= 127 50257
imp 50258 89
all 50259
imp 50260 89
imp 50261 89
imp 50256 50262
imp 50263 89
subst 6077 5 364 3885 6205
* 849 757
s 50266
= 7 50267
imp 50268 89
all 50269
imp 50270 89
* 1 50267
+ 50272 5
= 1018 50273
imp 50274 89
all 50275
imp 50276 89
imp 50277 89
imp 50271 50278
imp 50279 89
* 2001 690
s 50281
= 7 50282
imp 50283 89
all 50284
imp 50285 89
* 1 50282
+ 50287 5
= 127 50288
imp 50289 89
all 50290
imp 50291 89
imp 50292 89
imp 50286 50293
imp 50294 89
= 562 50267
imp 50296 89
all 50297
imp 50298 89
+ 50272 127
= 1018 50300
imp 50301 89
all 50302
imp 50303 89
imp 50304 89
imp 50299 50305
imp 50306 89
= 818 39353
imp 50308 89
all 50309
imp 50310 89
+ 39358 364
= 974 50312
imp 50313 89
all 50314
imp 50315 89
imp 50316 89
imp 50311 50317
imp 50318 89
imp 39378 5883
imp 50319 50320
all 39392
spec 46428 364 46449
spec 50322 112 50323
spec 50321 1 50324
mp 50307 50325 3885
mp 50280 50326 3885
subst 50295 112 1 50327 3885
intro 50328
refl 364
law 50330
subst 23159 364 5 50265 50331
subst 39834 5 364 50332 3885
mp 50280 50329 50333
subst 50264 364 5 50265 50334
mp 49642 3885 50335
intro 50336
mp 50188 50252 50337
intro 50338
dne 50339
intro 50340
intro 50341
gen 50342
gen 50343
mp 49959 50186 50344
intro 50345
intro 50346
mp 49978 3885 3885
intro 50348
intro 50349
mp 49980 3885 50350
intro 50351
dne 50352
mp 49978 50347 50353
intro 50354
mp 49974 3885 3885
intro 50356
intro 50357
mp 49980 3885 50358
intro 50359
dne 50360
mp 49974 50355 50361
intro 50362
mp 49981 50363 3885
mp 50185 3885 50364
intro 50365
gen 50366
mp 49983 50178 50367
intro 50368
dne 50369
mp 49962 3885 50370
intro 50371
gen 50372
mp 49954 49955 50373
intro 50374
dne 50375
mp 49945 3885 50376
intro 50377
gen 50378
mp 49889 49938 50379
intro 50380
dne 50381
intro 50382
= 25 168
imp 50384 89
all 50385
imp 50386 89
imp 186 108
imp 50387 50388
spec 124 193 50128
spec 50389 17 50390
spec 102 1 3885
mp 102 50391 50392
mp 423 50393 3885
mp 264 50383 50394
intro 50395
intro 50396
gen 50397
mp 49913 49937 50398
mp 49892 49900 50399
intro 50400
intro 50401
intro 50402
gen 50403
gen 50404
gen 50405
gen 50406
mp 664 49883 50407
intro 50408
+ 470 5
= 50410 364
imp 50411 89
all 50412
imp 50413 89
imp 50414 89
imp 616 50415
imp 50416 89
+ 470 17
= 50418 364
imp 50419 89
all 50420
imp 50421 89
imp 50422 89
imp 460 50423
imp 50424 89
= 665 1596
imp 50426 89
all 50427
imp 50428 89
* 1596 1
+ 50430 112
= 50431 512
imp 50432 89
all 50433
imp 50434 89
imp 50435 89
imp 50429 50436
imp 50437 89
+ 50430 5
= 50439 512
imp 50440 89
all 50441
imp 50442 89
imp 50443 89
imp 1600 50444
imp 50445 89
imp 50446 4685
imp 50438 50447
* 49996 1
+ 50449 17
= 50450 519
imp 50451 89
all 50452
imp 50453 89
imp 50454 89
imp 50000 50455
imp 50456 89
= 7 49996
imp 50458 89
all 50459
imp 50460 89
+ 50449 5
= 50462 519
imp 50463 89
all 50464
imp 50465 89
imp 50466 89
imp 50461 50467
imp 50468 89
imp 50469 104
imp 50457 50470
all 50471
= 587 690
imp 50473 89
all 50474
imp 50475 89
imp 50476 89
imp 586 50477
imp 50478 89
= 289 690
imp 50480 89
all 50481
imp 50482 89
imp 50483 89
imp 287 50484
imp 50485 89
imp 50486 104
imp 50479 50487
all 50488
all 50489
spec 606 127 3885
spec 50490 302 50491
spec 50472 5 50492
spec 50448 1 50493
imp 1609 50446
* 514 1
+ 50496 5
= 50497 519
imp 50498 89
all 50499
imp 50500 89
imp 50501 89
imp 518 50502
imp 50503 89
imp 528 50504
all 50505
= 690 318
imp 50507 89
all 50508
imp 50509 89
imp 50510 89
imp 307 50511
imp 50512 89
= 309 690
imp 50514 89
all 50515
imp 50516 89
imp 50517 89
imp 307 50518
imp 50519 89
imp 50513 50520
all 50521
all 50522
spec 611 127 3885
spec 50523 112 50524
spec 50506 17 50525
spec 50495 5 50526
mp 469 50527 3885
mp 50425 50494 50528
spec 50495 1 50526
mp 624 50530 3885
mp 50417 50529 50531
intro 50532
intro 50533
gen 50534
gen 50535
gen 50536
gen 50537
gen 50538
mp 631 50409 50539
intro 50540
mp 307 3885 3885
intro 50542
intro 50543
mp 324 3885 50544
intro 50545
dne 50546
mp 307 3885 50547
mp 322 3885 3885
intro 50549
intro 50550
mp 324 3885 50551
intro 50552
dne 50553
spec 50420 1 3885
* 428 5
+ 50556 17
= 50557 1
refl 127
law 50559
subst 23100 127 318 3885 50560
= 50557 42
= 470 461
spec 66 303 3885
spec 50563 1 50564
refl 309
law 50566
subst 50562 308 317 50565 50567
subst 50558 318 127 50561 50568
mp 310 50555 50569
intro 50570
mp 50422 3885 50571
intro 50572
gen 50573
mp 321 50554 50574
intro 50575
dne 50576
mp 313 50548 50577
intro 50578
intro 50579
gen 50580
gen 50581
gen 50582
gen 50583
mp 612 50541 50584
intro 50585
imp 573 89
all 50587
+ 568 17
= 569 50589
+ 1 127
= 50591 49696
= 127 112
imp 50592 50593
+ 1 364
= 50595 13
= 364 5
imp 50596 50597
all 50598
spec 46 112 3885
spec 50599 17 50600
spec 50594 568 50601
* 563 17
+ 50603 127
= 50604 1
* 563 1
+ 50606 112
+ 50603 112
= 50607 50608
imp 264 4685
imp 121 50610
spec 214 5 3885
spec 50611 1 50612
= 665 563
imp 50614 89
all 50615
imp 50616 89
= 562 849
imp 50618 89
all 50619
imp 50620 89
+ 49407 112
= 50622 512
+ 50606 127
= 50624 512
imp 50625 204
imp 50623 50626
imp 50621 50627
= 818 2001
imp 50629 89
all 50630
imp 50631 89
+ 41113 127
= 50633 519
* 849 1
+ 50635 364
= 50636 519
imp 50637 204
imp 50634 50638
imp 50632 50639
all 50640
= 850 766
imp 50642 89
all 50643
imp 50644 89
+ 41139 364
= 50646 690
* 2001 1
+ 50648 17
= 50649 690
imp 50650 204
imp 50647 50651
imp 50645 50652
all 50653
all 50654
= 562 1968
imp 50656 89
all 50657
imp 50658 89
+ 41375 112
= 50660 757
* 766 1
+ 50662 17
= 50663 757
imp 50664 204
imp 50661 50665
imp 50659 50666
all 50667
all 50668
all 50669
= 569 1018
= 572 1018
imp 50672 204
imp 50671 50673
imp 567 50674
all 50675
all 50676
all 50677
all 50678
spec 581 364 3885
spec 50679 127 50680
spec 50670 17 50681
spec 50655 112 50682
spec 50641 1 50683
spec 50628 5 50684
mp 50617 50685 3885
mp 573 50686 3885
mp 570 50687 3885
mp 108 50613 50688
= 818 849
imp 50690 89
all 50691
imp 50692 89
= 50604 512
= 50607 512
imp 50695 264
imp 50694 50696
imp 50693 50697
= 850 2001
imp 50699 89
all 50700
imp 50701 89
+ 41113 364
= 50703 519
+ 50635 127
= 50705 519
imp 50706 204
imp 50704 50707
imp 50702 50708
all 50709
= 2002 766
imp 50711 89
all 50712
imp 50713 89
+ 41139 512
= 50715 690
imp 50716 50651
imp 50714 50717
all 50718
all 50719
spec 50670 112 50681
spec 50720 17 50721
spec 50710 5 50722
spec 50698 1 50723
mp 567 50724 3885
mp 570 50725 3885
mp 573 50726 3885
mp 204 50689 50727
subst 6077 5 1 50728 6205
subst 3553 1 5 50729 4756
refl 50589
law 50731
subst 50609 5 1 50730 50732
= 1 50622
refl 572
law 50735
subst 50734 572 364 3885 50736
subst 46546 572 50589 50733 50737
subst 50605 364 50589 50738 3885
mp 50590 50602 50739
mp 5719 3885 50740
intro 50741
gen 50742
mp 50588 3885 50743
intro 50744
dne 50745
mp 37 3885 50746
intro 50747
gen 50748
mp 590 3885 50749
intro 50750
dne 50751
intro 50752
mp 598 3885 3885
intro 50754
intro 50755
mp 600 3885 50756
intro 50757
dne 50758
mp 598 50753 50759
intro 50760
mp 287 3885 3885
intro 50762
intro 50763
mp 600 3885 50764
intro 50765
dne 50766
mp 287 50761 50767
intro 50768
mp 601 50769 3885
intro 50770
mp 591 3885 3885
intro 50772
intro 50773
mp 593 3885 50774
intro 50775
dne 50776
mp 591 50771 50777
intro 50778
mp 586 3885 3885
intro 50780
intro 50781
mp 593 3885 50782
intro 50783
dne 50784
mp 586 50779 50785
intro 50786
mp 594 50787 3885
intro 50788
intro 50789
gen 50790
gen 50791
gen 50792
gen 50793
mp 607 50586 50794
intro 50795
s 50604
+ 50797 1
= 50798 50604
imp 50799 89
all 50800
imp 50801 89
spec 181 569 3885
+ 50622 1
= 50804 50604
imp 50805 89
all 50806
imp 50807 89
= 50798 50622
imp 50809 89
all 50810
imp 50811 89
* 849 112
+ 50813 364
s 50814
+ 50815 1
* 849 17
+ 50817 127
= 50816 50818
imp 50819 89
all 50820
imp 50821 89
+ 50818 1
= 50823 5
imp 50824 89
all 50825
imp 50826 89
= 50816 5
imp 50828 89
all 50829
imp 50830 89
imp 50827 50831
imp 50822 50832
* 2001 127
+ 50834 512
s 50835
+ 50836 1
= 50837 17
imp 50838 89
all 50839
imp 50840 89
= 50837 5
imp 50842 89
all 50843
imp 50844 89
imp 108 50845
imp 50841 50846
all 50847
s 569
spec 125 50849 3885
spec 50848 572 50850
spec 50833 569 50851
+ 50603 563
+ 50853 1
= 50854 50622
imp 50855 89
all 50856
imp 50857 89
= 50798 50853
imp 50859 89
all 50860
imp 50861 89
+ 50813 849
= 50816 50863
imp 50864 89
all 50865
imp 50866 89
+ 50863 1
= 50868 5
imp 50869 89
all 50870
imp 50871 89
imp 50872 50831
imp 50867 50873
+ 568 561
spec 50848 50875 50850
spec 50874 572 50876
+ 50603 561
+ 50878 1
= 50879 50853
imp 50880 89
all 50881
imp 50882 89
= 50798 50878
imp 50884 89
all 50885
imp 50886 89
+ 50813 563
= 50816 50888
imp 50889 89
all 50890
imp 50891 89
+ 50888 1
= 50893 5
imp 50894 89
all 50895
imp 50896 89
imp 50897 50831
imp 50892 50898
+ 568 283
spec 50848 50900 50850
spec 50899 50875 50901
= 50849 50900
= 50797 1
imp 50904 50831
spec 110 50849 3885
spec 50905 50900 50906
= 1 50878
addS 568 112
law 50909
refl 50900
law 50911
subst 50908 50900 50849 50910 50912
mp 50903 50907 50913
mp 50887 50902 50914
+ 50603 1
= 50916 50603
imp 50917 89
all 50918
imp 50919 89
+ 50813 1
= 50921 50813
imp 50922 89
all 50923
imp 50924 89
+ 50813 5
= 50893 50926
imp 50927 89
all 50928
imp 50929 89
imp 9095 50930
imp 50925 50931
+ 50834 1
= 50933 50834
imp 50934 89
all 50935
imp 50936 89
+ 50834 17
+ 50938 1
+ 50834 5
= 50939 50940
imp 50941 89
all 50942
imp 50943 89
imp 108 50944
imp 50937 50945
all 50946
* 766 364
+ 50948 1
= 50949 112
imp 50950 89
all 50951
imp 50952 89
+ 50948 17
+ 50954 1
= 50955 135
imp 50956 89
all 50957
imp 50958 89
imp 108 50959
imp 50953 50960
all 50961
all 50962
spec 144 568 3885
spec 50963 568 50964
spec 50947 283 50965
spec 50932 561 50966
spec 92 568 3885
mp 50920 50967 50968
mp 567 50969 3885
mp 50883 50915 50970
mp 50862 50877 50971
+ 49407 1
= 50973 50622
imp 50974 89
all 50975
imp 50976 89
= 50854 49407
imp 50978 89
all 50979
imp 50980 89
= 50868 50817
imp 50982 89
all 50983
imp 50984 89
+ 50817 1
= 50986 5
imp 50987 89
all 50988
imp 50989 89
imp 50990 50872
imp 50985 50991
+ 50834 2001
+ 50993 1
= 50994 17
imp 50995 89
all 50996
imp 50997 89
= 50994 5
imp 50999 89
all 51000
imp 51001 89
imp 108 51002
imp 50998 51003
all 51004
spec 125 50875 3885
spec 51005 571 51006
spec 50992 572 51007
* 563 168
+ 51009 1
= 51010 49407
imp 51011 89
all 51012
imp 51013 89
= 50854 51009
imp 51015 89
all 51016
imp 51017 89
* 849 283
= 50868 51019
imp 51020 89
all 51021
imp 51022 89
+ 51019 1
= 51024 5
imp 51025 89
all 51026
imp 51027 89
imp 51028 50872
imp 51023 51029
* 561 6
spec 51005 51031 51006
spec 51030 571 51032
= 50875 51031
= 50853 1
imp 51035 50872
spec 110 50875 3885
spec 51036 51031 51037
= 1 51009
mulS 561 5
law 51040
refl 51031
law 51042
subst 51039 51031 50875 51041 51043
mp 51034 51038 51044
mp 51018 51033 51045
= 818 563
imp 51047 89
all 51048
imp 51049 89
= 850 849
imp 51051 89
all 51052
imp 51053 89
= 51024 41113
imp 51055 89
all 51056
imp 51057 89
imp 9066 51058
imp 51054 51059
= 2002 2001
imp 51061 89
all 51062
imp 51063 89
* 2001 17
+ 51065 1
= 51066 41139
imp 51067 89
all 51068
imp 51069 89
imp 108 51070
imp 51064 51071
all 51072
= 767 112
imp 51074 89
all 51075
imp 51076 89
* 766 17
+ 51078 1
= 51079 148
imp 51080 89
all 51081
imp 51082 89
imp 108 51083
imp 51077 51084
all 51085
all 51086
spec 157 561 3885
spec 51087 561 51088
spec 51073 6 51089
spec 51060 1 51090
spec 92 561 3885
mp 51050 51091 51092
mp 186 51093 3885
mp 51014 51046 51094
mp 50981 51008 51095
= 572 572
spec 50975 17 3885
mp 51097 51098 50736
intro 51099
mp 50977 51096 51100
mp 50858 50972 51101
mp 50812 50852 51102
= 572 569
= 50622 1
imp 51105 50827
spec 110 572 3885
spec 51106 569 51107
= 1 50604
refl 569
law 51110
subst 51109 569 364 3885 51111
subst 51105 364 569 51112 3885
mp 51104 51108 51113
mp 50808 51103 51114
mp 50802 50803 51115
intro 51116
mp 186 51117 40104
intro 51118
dne 51119
intro 51120
intro 51121
intro 51122
gen 51123
gen 51124
gen 51125
gen 51126
gen 51127
gen 51128
mp 582 50796 51129
intro 51130
imp 3553 89
spec 210 1 3885
spec 209 5 51133
imp 272 264
spec 206 5 3885
spec 51135 1 51136
mp 200 51137 3885
mp 204 51134 51138
imp 4685 121
spec 110 5 3885
spec 51140 1 51141
subst 3553 1 5 3885 4756
mp 104 51142 51143
mp 108 3885 51144
intro 51145
mp 51132 51139 51146
intro 51147
gen 51148
gen 51149
mp 560 51131 51150
intro 51151
+ 5 317
= 51153 127
spec 50123 317 3885
* 5 428
+ 17 51156
= 51157 1
= 25 42
spec 15 5 3885
spec 51159 317 51160
subst 51158 318 127 50561 51161
mp 51154 51155 51162
intro 51163
mp 50125 3885 51164
intro 51165
gen 51166
mp 321 50554 51167
intro 51168
dne 51169
intro 51170
gen 51171
gen 51172
gen 51173
gen 51174
mp 557 51152 51175
intro 51176
* 2774 1
* 1596 17
s 51179
= 51178 51180
imp 51181 89
all 51182
imp 51183 89
imp 7097 51184
all 51185
imp 51186 89
all 51187
imp 204 368
imp 229 51189
all 51190
* 7159 1
* 49741 17
s 51193
= 51192 51194
imp 51195 89
all 51196
imp 51197 89
imp 423 51198
all 51199
imp 51200 89
all 51201
imp 51202 89
imp 51191 51203
imp 359 51204
spec 442 17 3885
spec 51205 5 51206
mp 493 51207 3885
mp 500 51208 3885
+ 1601 112
= 5 51210
imp 51211 89
all 51212
imp 51213 89
imp 51214 89
imp 50429 51215
imp 51216 89
imp 699 49642
imp 683 51218
all 51219
all 51220
imp 51221 89
imp 51217 51222
imp 51223 89
imp 51224 89
all 51225
imp 51226 89
s 50556
* 427 364
+ 51229 17
* 51228 51230
+ 364 51231
= 51232 462
imp 51233 89
all 51234
imp 51235 89
imp 51236 89
imp 460 51237
imp 51238 89
* 49996 112
s 51240
* 49995 519
+ 51242 127
* 51241 51243
+ 519 51244
= 51245 521
imp 51246 89
all 51247
imp 51248 89
imp 51249 89
imp 518 51250
imp 51251 89
imp 528 51252
imp 511 51253
all 51254
all 51255
imp 51256 89
imp 51239 51257
imp 51258 89
s 308
* 302 127
+ 51261 5
* 51260 51262
+ 127 51263
spec 51225 51264 3885
= 25 427
imp 51266 89
all 51267
imp 51268 89
imp 121 20610
spec 175 5 3885
spec 51270 302 51271
= 128 427
imp 51273 89
all 51274
imp 51275 89
= 25 127
imp 51277 89
all 51278
imp 51279 89
= 113 364
imp 51281 89
all 51282
imp 51283 89
imp 9062 121
imp 51284 51285
= 128 17
imp 51287 89
all 51288
imp 51289 89
imp 108 635
imp 51290 51291
all 51292
spec 125 5 3885
spec 51293 112 51294
spec 51286 302 51295
mp 51280 51296 3885
* 51 127
+ 51298 1
= 51299 427
imp 51300 89
all 51301
imp 51302 89
= 128 51298
imp 51304 89
all 51305
imp 51306 89
= 9058 22796
imp 51308 89
all 51309
imp 51310 89
+ 22796 1
= 51312 5
imp 51313 89
all 51314
imp 51315 89
imp 51316 9062
imp 51311 51317
spec 9109 22811 9110
spec 51318 302 51319
= 112 22811
imp 5883 9062
spec 110 112 3885
spec 51322 22811 51323
= 1 51298
spec 56 112 3885
refl 22811
law 51327
subst 51325 22811 112 51326 51328
mp 51321 51324 51329
mp 51307 51320 51330
= 128 127
imp 51332 89
all 51333
imp 51334 89
= 216 283
imp 51336 89
all 51337
imp 51338 89
= 216 561
imp 51340 89
all 51341
imp 51342 89
= 51312 568
imp 51344 89
all 51345
imp 51346 89
imp 9062 51347
imp 51343 51348
= 216 563
imp 51350 89
all 51351
imp 51352 89
* 51 17
+ 51354 1
= 51355 49407
imp 51356 89
all 51357
imp 51358 89
imp 108 51359
imp 51353 51360
all 51361
= 51355 148
imp 51363 89
all 51364
imp 51365 89
imp 108 51366
imp 493 51367
all 51368
all 51369
spec 157 51 3885
spec 51370 168 51371
spec 51362 112 51372
spec 51349 112 51373
spec 220 17 3885
mp 51339 51374 51375
spec 92 112 3885
mp 51335 51376 51377
mp 51303 51331 51378
mp 51276 51297 51379
mp 51269 51272 51380
mp 460 3885 51381
* 1 51262
+ 51383 127
* 51384 303
+ 51385 5
= 51264 51386
spec 51234 51384 3885
s 470
* 51389 51230
+ 364 51390
* 1 51230
+ 51392 364
* 51393 428
+ 51394 17
= 51391 51395
s 50430
* 1595 512
+ 51398 5
* 51397 51399
+ 512 51400
* 1 51399
+ 51402 512
* 51403 1596
+ 51404 5
= 51401 51405
all 51406
s 50449
* 49995 17
+ 51409 5
* 51408 51410
+ 17 51411
* 1 51410
+ 51413 17
* 51414 49996
+ 51415 5
= 51412 51416
all 51417
all 51418
spec 455 302 3885
spec 51419 127 51420
spec 51407 5 51421
spec 51396 1 51422
mp 51387 51388 51423
intro 51424
mp 51236 51382 51425
intro 51426
mp 51239 3885 51427
= 50496 51244
imp 51429 89
all 51430
imp 51431 89
* 9887 1
= 51433 5
imp 51434 89
all 51435
imp 51436 89
+ 690 5
= 51438 9893
imp 51439 89
all 51440
imp 51441 89
imp 51442 89
imp 9891 51443
imp 51444 89
imp 51437 51445
imp 9900 51446
+ 51398 112
* 51180 51448
* 9993 1
= 51450 5
imp 51451 89
all 51452
imp 51453 89
= 40803 9999
imp 51455 89
all 51456
imp 51457 89
imp 51458 89
imp 9997 51459
imp 51460 89
imp 51454 51461
imp 10006 51462
all 51463
= 169 9872
imp 51465 89
all 51466
imp 51467 89
+ 9877 17
= 1018 51469
imp 51470 89
all 51471
imp 51472 89
imp 51473 89
imp 51468 51474
imp 51475 89
* 9872 1
= 51477 5
imp 51478 89
all 51479
imp 51480 89
= 20174 51469
imp 51482 89
all 51483
imp 51484 89
imp 51485 89
imp 51468 51486
imp 51487 89
imp 51481 51488
imp 51476 51489
all 51490
all 51491
= 974 462
imp 51493 89
all 51494
imp 51495 89
imp 51496 89
imp 460 51497
imp 51498 89
= 20266 462
imp 51500 89
all 51501
imp 51502 89
imp 51503 89
imp 460 51504
imp 51505 89
imp 474 51506
imp 51499 51507
all 51508
all 51509
all 51510
spec 488 512 3885
spec 51511 364 51512
spec 51492 5 51513
spec 51464 1 51514
spec 51447 51449 51515
mp 528 51516 3885
= 50496 51241
imp 51518 89
all 51519
imp 51520 89
* 849 519
s 51522
* 51523 127
s 51524
= 51433 51525
imp 51526 89
all 51527
imp 51528 89
* 51525 5
= 51433 51530
imp 51531 89
all 51532
imp 51533 89
imp 51529 51534
= 51450 17
imp 51536 89
all 51537
imp 51538 89
= 51450 69
imp 51540 89
all 51541
imp 51542 89
imp 51539 51543
all 51544
spec 249 2774 3885
spec 51545 51180 51546
spec 51535 51448 51547
* 2759 1
= 51549 51525
imp 51550 89
all 51551
imp 51552 89
imp 6967 51553
spec 51554 5 3885
mp 511 51555 3885
mp 51521 51548 51556
mp 51432 51517 51557
intro 51558
intro 51559
gen 51560
gen 51561
mp 51256 51428 51562
intro 51563
mp 51259 51265 51564
intro 51565
mp 51227 3885 51566
intro 51567
gen 51568
mp 51188 51209 51569
intro 51570
dne 51571
intro 51572
intro 51573
intro 51574
gen 51575
gen 51576
gen 51577
gen 51578
mp 552 51177 51579
intro 51580
mp 460 3885 3885
intro 51582
intro 51583
mp 468 3885 51584
intro 51585
dne 51586
mp 460 3885 51587
mp 466 3885 3885
intro 51589
intro 51590
mp 468 3885 51591
intro 51592
dne 51593
= 28164 51210
imp 51595 89
all 51596
imp 51597 89
= 50430 17
imp 51599 89
all 51600
+ 50001 127
= 40411 51602
imp 51603 89
all 51604
imp 51605 89
* 8 1596
+ 51607 112
= 28164 51608
spec 51604 8 3885
* 18 49996
+ 51611 127
= 49696 51612
* 5 1596
+ 51614 112
refl 512
law 51616
subst 23247 512 51615 3885 51617
* 17 49996
+ 51619 127
+ 51620 1
= 51621 51612
* 49996 5
= 1 51623
refl 50430
law 51625
subst 51624 50430 17 3885 51626
subst 10724 17 50430 51627 10726
+ 51620 51623
= 51629 1
* 127 364
* 1 51631
* 1 364
* 5 51631
* 5 364
+ 51635 112
+ 51634 51636
+ 5 51637
+ 51633 51638
+ 51632 51639
+ 1 51640
= 1 51612
= 51612 1
+ 51634 51635
+ 5 51644
+ 51633 51645
+ 51632 51646
+ 1 51647
+ 51648 112
* 364 512
* 5 51650
* 5 512
* 17 51650
* 17 512
+ 51653 51654
+ 17 51655
+ 51652 51656
+ 51651 51657
+ 5 51658
+ 51659 127
= 51660 1
+ 51647 112
+ 1 51662
+ 51658 127
+ 5 51664
= 51665 8
= 51664 1
+ 51646 112
+ 51632 51668
+ 51657 127
+ 51651 51670
+ 51651 1
= 51671 51672
= 51670 1
+ 51645 112
+ 51633 51675
+ 51656 127
+ 51652 51677
+ 51652 1
= 51678 51679
= 51677 1
+ 51644 112
+ 5 51682
+ 51655 127
+ 17 51684
= 51685 25
+ 51655 1
+ 51654 1
+ 51653 51688
= 51687 51689
* 512 519
* 112 51691
+ 51692 5
+ 51693 1
+ 51692 8
= 51694 51695
all 51696
spec 23 51634 3885
spec 51697 51635 51698
spec 51690 112 51699
refl 51683
law 51701
subst 51686 51682 51637 51700 51702
+ 51656 1
+ 17 51687
= 51704 51705
spec 40722 51644 40723
spec 51706 112 51707
subst 51681 51683 51638 51703 51708
refl 51676
law 51710
subst 51680 51675 51638 51709 51711
+ 51657 1
+ 51652 51704
= 51713 51714
* 17 519
+ 51716 5
+ 51717 1
+ 51716 8
= 51718 51719
all 51720
spec 23 51633 3885
spec 51721 51645 51722
spec 51715 112 51723
subst 51674 51676 51639 51712 51724
refl 51669
law 51726
subst 51673 51668 51639 51725 51727
+ 51658 1
+ 51651 51713
= 51729 51730
* 17 51691
+ 51732 5
+ 51733 1
+ 51732 8
= 51734 51735
all 51736
spec 23 51632 3885
spec 51737 51646 51738
spec 51731 112 51739
subst 51667 51669 51640 51728 51740
refl 51663
law 51742
subst 51666 51662 51640 51741 51743
+ 51659 1
+ 5 51729
= 51745 51746
spec 22 51647 48845
spec 51747 112 51748
subst 51661 51663 51641 51744 51749
= 51612 50591
= 51611 1
+ 51631 364
+ 51 51753
* 13 51754
+ 5 17
+ 51650 512
+ 51 51757
* 51756 51758
= 51759 1
+ 51632 51633
+ 1 51761
+ 51762 51645
+ 51651 51652
+ 5 51764
+ 51765 51656
= 51766 1
+ 51761 51645
+ 1 51768
+ 51764 51656
+ 5 51770
= 51771 8
+ 51764 1
+ 51651 51679
= 51773 51774
spec 51737 51633 51738
spec 51775 51645 51776
refl 51769
law 51778
subst 51772 51768 51647 51777 51779
+ 51765 1
+ 5 51773
= 51781 51782
spec 22 51761 48845
spec 51783 51645 51784
subst 51767 51769 51648 51780 51785
* 1 51754
* 5 51754
+ 51787 51788
* 5 51758
* 17 51758
+ 51790 51791
= 51792 1
+ 51762 51788
+ 51765 51791
= 51795 51781
= 51791 1
* 5 51
* 5 51753
+ 51798 51799
* 17 51
* 17 51757
+ 51801 51802
= 51803 1
+ 5 51799
+ 17 51802
= 51806 25
+ 51650 1
* 17 51808
+ 51653 70
= 51809 51810
* 112 8
+ 148 238
= 51812 51813
all 51814
spec 74 5 3885
spec 51815 51631 51816
spec 51811 364 51817
refl 51805
law 51819
subst 51807 51799 51644 51818 51820
+ 1 51802
= 51803 51822
spec 53 5 3885
refl 51800
law 51825
subst 51823 51798 5 51824 51826
subst 51804 51805 51645 51821 51827
* 17 216
+ 51801 70
= 51829 51830
spec 51815 51 51816
spec 51831 51753 51832
subst 51797 51800 51645 51828 51833
refl 51794
law 51835
subst 51796 51788 51645 51834 51836
+ 1 51791
= 51792 51838
= 51790 1
* 1 51753
+ 52 51841
* 5 51757
+ 51798 51843
= 51844 1
+ 1 51841
+ 5 51843
= 51847 8
* 5 51808
+ 51651 59
= 51849 51850
spec 74 1 3885
spec 73 51631 51852
spec 51851 364 51853
refl 51846
law 51855
subst 51848 51841 51761 51854 51856
+ 1 51843
= 51844 51858
spec 53 1 3885
refl 51842
law 51861
subst 51859 52 1 51860 51862
subst 51845 51846 51762 51857 51863
* 5 216
+ 51798 59
= 51865 51866
spec 73 51 51852
spec 51867 51753 51868
subst 51840 51842 51762 51864 51869
refl 51789
law 51871
subst 51839 51787 51762 51870 51872
subst 51793 51794 51763 51837 51873
* 51756 1
+ 59 70
= 51875 51876
spec 80 1 3885
spec 79 5 51878
spec 51877 51754 51879
subst 51760 51789 51763 51874 51880
subst 51760 51763 51648 51786 51881
* 13 1596
* 51756 49996
= 51884 51875
= 49996 1
+ 51753 51
+ 51757 51
= 51888 1
+ 51 364
+ 51631 51890
+ 51650 216
+ 51 51808
= 51892 51893
+ 51691 8
+ 51691 1
+ 5 51896
= 51895 51897
all 51898
spec 34 51631 3885
spec 51899 51 51900
spec 51894 364 51901
+ 364 51
+ 51631 51903
+ 512 51
+ 51650 51905
= 51906 51808
+ 1 512
= 9098 51908
spec 15 364 3885
spec 51909 51 51910
refl 51904
law 51912
subst 51907 51903 51890 51911 51913
+ 51757 1
+ 51650 9098
= 51915 51916
+ 51691 5
+ 51918 1
= 51919 51895
all 51920
spec 23 51631 3885
spec 51921 364 51922
spec 51917 51 51923
subst 51889 51904 51891 51914 51924
subst 51889 51891 51754 51902 51925
s 51753
= 1 51888
+ 51753 0
s 51929
+ 51757 0
s 51931
= 51932 193
add0 51753
law 51934
refl 51930
law 51936
subst 51933 51929 51753 51935 51937
addS 51753 0
law 51939
subst 51889 51930 51927 51938 51940
refl 51887
law 51942
subst 51928 51887 51927 51941 51943
= 49996 193
= 49995 1
+ 51 127
* 51947 364
* 51890 512
= 51949 1
+ 364 51631
spec 51909 51631 51910
+ 22796 51631
* 51 512
+ 51954 51650
+ 1 51650
= 51955 51956
spec 56 364 3885
refl 51953
law 51959
subst 51957 22796 364 51958 51960
* 51890 1
* 364 1
+ 55 51963
= 51962 51964
* 10457 1
+ 55 59
= 51966 51967
all 51968
spec 80 51 3885
spec 51969 127 51970
spec 51965 364 51971
subst 51950 51953 51951 51961 51972
subst 51950 51951 51753 51952 51973
* 1 512
= 49995 51975
= 563 1
+ 127 51
= 9058 50595
spec 15 127 3885
spec 51979 51 51980
= 1 51903
= 51903 1
+ 127 0
s 51984
+ 364 0
s 51986
= 51987 193
add0 127
law 51989
refl 51985
law 51991
subst 51988 51984 127 51990 51992
addS 127 0
law 51994
subst 51983 51985 561 51993 51995
refl 51978
law 51997
subst 51982 51978 561 51996 51998
subst 51977 51978 51947 51981 51999
refl 1595
law 52001
subst 51976 561 51947 52000 52002
subst 51946 51948 51753 51974 52003
refl 1596
law 52005
subst 51945 1595 51753 52004 52006
subst 51886 51927 51887 51944 52007
subst 51886 51887 51754 51926 52008
refl 51883
law 52010
subst 51885 1596 51754 52009 52011
= 51611 50001
spec 51159 1 51160
refl 51607
law 52015
subst 52013 8 13 52014 52016
subst 51752 51883 51755 52012 52017
subst 51752 51755 51648 51882 52018
refl 51608
law 52020
subst 51751 51607 51648 52019 52021
subst 51643 51649 51641 51750 52022
subst 51642 51608 51641 52023 52021
+ 51638 51762
+ 51654 127
+ 51653 52026
+ 17 52027
+ 52028 51765
= 52029 1
+ 51633 51637
+ 51632 52031
+ 1 52032
+ 5 52033
+ 51652 52027
+ 51651 52035
+ 5 52036
+ 17 52037
= 52038 1
+ 5 52032
+ 1 52040
+ 17 52036
+ 5 52042
= 52043 8
= 52042 1
+ 5 52031
+ 51632 52046
+ 17 52035
+ 51651 52048
= 52049 51672
+ 17 51679
+ 51652 25
= 52051 52052
spec 40702 51633 40703
spec 52053 51637 52054
refl 52047
law 52056
subst 52050 52046 51639 52055 52057
+ 17 51672
+ 51651 25
= 52059 52060
spec 40702 51632 40703
spec 52061 52031 52062
subst 52045 52047 51640 52058 52063
refl 52041
law 52065
subst 52044 52040 51640 52064 52066
spec 40702 1 40703
spec 32 52032 52068
subst 52039 52041 51641 52067 52069
+ 51637 51762
+ 5 52071
+ 52027 51765
+ 17 52073
= 52074 25
= 52073 1
+ 51633 51636
+ 51632 52077
+ 1 52078
+ 51634 52079
+ 51652 52026
+ 51651 52081
+ 5 52082
+ 51653 52083
= 52084 1
+ 51634 52078
+ 1 52086
+ 51653 52082
+ 5 52088
= 52089 8
= 52088 1
+ 51634 52077
+ 51632 52092
+ 51653 52081
+ 51651 52094
= 52095 51672
+ 51653 51679
+ 51653 1
+ 51652 52098
= 52097 52099
+ 51692 1
+ 5 52101
= 51695 52102
all 52103
spec 34 51634 3885
spec 52104 51633 52105
spec 52100 51636 52106
refl 52093
law 52108
subst 52096 52092 52031 52107 52109
+ 51653 51672
+ 51651 52098
= 52111 52112
spec 52104 51632 52105
spec 52113 52077 52114
subst 52091 52093 52032 52110 52115
refl 52087
law 52117
subst 52090 52086 52032 52116 52118
+ 51653 8
+ 5 52098
= 52120 52121
spec 52104 1 52105
spec 52122 52078 52123
subst 52085 52087 52033 52119 52124
+ 51636 51762
+ 51634 52126
+ 52026 51765
+ 51653 52128
= 52129 52098
= 52128 1
+ 51633 112
+ 51632 52132
+ 1 52133
+ 51635 52134
+ 51652 127
+ 51651 52136
+ 5 52137
+ 51654 52138
= 52139 1
+ 51635 52133
+ 1 52141
+ 51654 52137
+ 5 52143
= 52144 8
= 52143 1
+ 51635 52132
+ 51632 52147
+ 51654 52136
+ 51651 52149
= 52150 51672
+ 51654 51679
+ 51652 51688
= 52152 52153
* 112 519
+ 52155 8
+ 52155 1
+ 5 52157
= 52156 52158
all 52159
spec 34 51635 3885
spec 52160 51633 52161
spec 52154 112 52162
refl 52148
law 52164
subst 52151 52147 52077 52163 52165
+ 51654 51672
+ 51651 51688
= 52167 52168
spec 52160 51632 52161
spec 52169 52132 52170
subst 52146 52148 52078 52166 52171
refl 52142
law 52173
subst 52145 52141 52078 52172 52174
+ 51654 8
+ 5 51688
= 52176 52177
spec 52160 1 52161
spec 52178 52133 52179
subst 52140 52142 52079 52175 52180
+ 112 51762
+ 51635 52182
+ 127 51765
+ 51654 52184
= 52185 51688
= 52184 1
+ 112 51761
+ 1 52188
+ 127 51764
+ 5 52190
= 52191 8
= 52190 1
+ 112 51633
+ 51632 52194
+ 127 51652
+ 51651 52196
= 52197 51672
= 128 50591
spec 15 112 3885
spec 52199 51633 52200
refl 52195
law 52202
subst 52198 52194 52132 52201 52203
+ 127 51672
+ 51651 128
= 52205 52206
+ 364 8
+ 5 9058
= 52208 52209
all 52210
spec 34 112 3885
spec 52211 51632 52212
spec 52207 51633 52213
subst 52193 52195 52133 52204 52214
refl 52189
law 52216
subst 52192 52188 52133 52215 52217
+ 127 8
+ 5 128
= 52219 52220
spec 52211 1 52212
spec 52221 51761 52222
subst 52187 52189 52134 52218 52223
refl 52183
law 52225
subst 52186 52182 52134 52224 52226
+ 52026 1
+ 51654 128
= 52228 52229
+ 52155 5
+ 52231 1
= 52232 52156
all 52233
spec 23 51635 3885
spec 52234 112 52235
spec 52230 51762 52236
subst 52131 52183 52135 52227 52237
subst 52131 52135 52079 52181 52238
refl 52127
law 52240
subst 52130 52126 52079 52239 52241
+ 52027 1
+ 51653 52228
= 52243 52244
spec 51697 51636 51698
spec 52245 51762 52246
subst 52076 52127 52080 52242 52247
subst 52076 52080 52033 52125 52248
refl 52072
law 52250
subst 52075 52071 52033 52249 52251
+ 52028 1
+ 17 52243
= 52253 52254
spec 40722 51637 40723
spec 52255 51762 52256
subst 52030 52072 52034 52252 52257
subst 52030 52034 51641 52070 52258
+ 51638 50430
+ 52028 51623
= 52261 52253
= 51623 1
* 51754 1
* 51758 5
= 52265 1
* 51753 1
+ 55 52267
* 51757 5
+ 22826 52269
= 52270 1
+ 1 52267
+ 5 52269
= 52273 8
= 52269 1
* 51631 1
+ 52276 51963
* 51650 5
* 512 5
+ 52278 52279
= 52280 1
+ 51632 51963
+ 51651 52279
= 52283 51672
* 512 1
= 52285 51975
spec 66 364 3885
spec 52286 1 52287
refl 52282
law 52289
subst 52284 51963 51633 52288 52290
+ 1 52279
= 52280 52292
= 52278 1
* 127 51633
* 364 51652
= 52296 1
* 1 127
* 52298 364
* 51635 1
* 5 51963
= 52300 52301
spec 86 1 3885
spec 85 127 52303
spec 52302 364 52304
* 127 1
* 52306 364
* 364 5
* 52308 512
= 52309 51975
= 51963 51633
spec 66 127 3885
spec 52311 1 52312
refl 52307
law 52314
subst 52310 52306 52298 52313 52315
= 1 52309
* 52308 1
* 364 59
= 52318 52319
* 52279 1
* 512 59
= 52321 52322
all 52323
spec 86 127 3885
spec 52324 1 52325
spec 52320 364 52326
subst 52317 52307 52295 52327 52315
subst 52297 52307 52299 52316 52328
subst 52297 52299 51632 52305 52329
* 127 51963
* 364 52279
= 52332 51963
refl 52331
law 52334
subst 52333 51963 51633 52288 52335
* 51650 1
* 364 52285
= 52337 52338
spec 52324 364 52325
spec 52339 1 52340
subst 52294 52331 52295 52336 52341
subst 52294 52295 51632 52330 52342
refl 52277
law 52344
subst 52293 52276 51632 52343 52345
subst 52281 52282 51761 52291 52346
* 51757 1
+ 52337 52285
= 52348 52349
* 51918 1
* 51691 1
+ 52352 59
= 52351 52353
all 52354
spec 80 51631 3885
spec 52355 364 52356
spec 52350 1 52357
subst 52275 52277 51761 52347 52358
refl 52272
law 52360
subst 52274 52267 51761 52359 52361
+ 1 52269
= 52270 52363
spec 56 1 3885
refl 52268
law 52366
subst 52364 55 1 52365 52367
subst 52271 52272 51762 52362 52368
* 51758 1
+ 55 52348
= 52370 52371
spec 51969 51753 51970
spec 52372 1 52373
subst 52266 52268 51762 52369 52374
= 51623 64
subst 52376 1596 51754 52009 51626
subst 52263 52264 51762 52375 52377
refl 52260
law 52379
subst 52262 50430 51762 52378 52380
+ 1 51623
= 51629 52382
= 51620 1
= 51620 50591
= 51619 1
= 51619 70
refl 51614
law 52388
subst 52387 1596 51754 52009 52389
subst 52386 51788 51645 51834 52390
refl 51615
law 52392
subst 52385 51614 51645 52391 52393
subst 52384 51675 51638 51709 52394
+ 51615 50430
refl 52396
law 52397
subst 52383 51615 51638 52395 52398
subst 51630 52260 52025 52381 52399
subst 51630 52025 51641 52259 52400
subst 51630 51641 51608 52024 52401
subst 51622 50430 17 51628 52402
subst 51613 51615 512 51618 52403
mp 51609 51610 52404
intro 52405
mp 51606 3885 52406
intro 52407
gen 52408
mp 51601 3885 52409
intro 52410
dne 52411
mp 51598 3885 52412
intro 52413
gen 52414
mp 465 51594 52415
intro 52416
dne 52417
mp 479 51588 52418
intro 52419
intro 52420
intro 52421
gen 52422
gen 52423
gen 52424
gen 52425
gen 52426
mp 489 51581 52427
intro 52428
* 127 112
+ 52430 17
* 666 52431
+ 112 52432
= 52433 1
* 5 112
* 1 52435
* 17 112
* 1 52437
* 112 112
* 17 52439
* 1 52440
+ 17 52437
+ 5 52442
+ 52441 52443
+ 52438 52444
+ 52436 52445
+ 64 52446
* 5 52431
+ 52448 112
* 52449 561
+ 52450 17
= 1 52451
= 52451 1
+ 52441 52442
+ 52438 52454
+ 52436 52455
+ 64 52456
+ 52457 5
* 5 17
* 17 127
* 5 52460
* 112 127
* 5 52462
* 127 127
* 112 52464
* 5 52465
+ 112 52462
+ 52466 52467
+ 52463 52468
+ 52461 52469
+ 52459 52470
+ 52471 17
= 52472 1
+ 52456 5
+ 64 52474
+ 52470 17
+ 52459 52476
+ 52459 1
= 52477 52478
= 52476 1
+ 52455 5
+ 52436 52481
+ 52469 17
+ 52461 52483
+ 52461 1
= 52484 52485
= 52483 1
+ 52454 5
+ 52438 52488
+ 52468 17
+ 52463 52490
+ 52463 1
= 52491 52492
= 52490 1
+ 52442 5
+ 52441 52495
+ 52467 17
+ 52466 52497
+ 52466 1
= 52498 52499
= 52497 1
+ 5 52437
+ 17 52502
+ 112 25
+ 17 113
= 52504 52505
all 52221
spec 34 17 3885
spec 52507 5 52508
spec 52506 52437 52509
+ 52437 5
+ 17 52511
+ 52462 17
+ 112 52513
= 52514 113
+ 52462 1
+ 1 52462
= 52516 52517
spec 15 52437 3885
spec 52518 5 52519
refl 52512
law 52521
subst 52515 52511 52502 52520 52522
+ 52467 1
+ 112 52516
= 52524 52525
+ 49325 1
= 52527 52219
all 52528
spec 23 17 3885
spec 52529 52437 52530
spec 52526 5 52531
subst 52501 52512 52503 52523 52532
subst 52501 52503 52443 52510 52533
refl 52496
law 52535
subst 52500 52495 52443 52534 52536
+ 52468 1
+ 52466 52524
= 52538 52539
* 364 364
* 127 52541
* 17 52542
+ 52543 5
+ 52544 1
+ 52543 8
= 52545 52546
all 52547
spec 23 52441 3885
spec 52548 52442 52549
spec 52540 5 52550
subst 52494 52496 52444 52537 52551
refl 52489
law 52553
subst 52493 52488 52444 52552 52554
+ 52469 1
+ 52463 52538
= 52556 52557
* 17 51631
+ 52559 5
+ 52560 1
+ 52559 8
= 52561 52562
all 52563
spec 23 52438 3885
spec 52564 52454 52565
spec 52558 5 52566
subst 52487 52489 52445 52555 52567
refl 52482
law 52569
subst 52486 52481 52445 52568 52570
+ 52470 1
+ 52461 52556
= 52572 52573
* 112 364
* 17 52575
+ 52576 5
+ 52577 1
+ 52576 8
= 52578 52579
all 52580
spec 23 52436 3885
spec 52581 52455 52582
spec 52574 5 52583
subst 52480 52482 52446 52571 52584
refl 52475
law 52586
subst 52479 52474 52446 52585 52587
+ 52471 1
+ 52459 52572
= 52589 52590
+ 52511 1
+ 52437 8
= 52592 52593
all 52594
spec 23 64 3885
spec 52595 52456 52596
spec 52591 5 52597
subst 52473 52475 52447 52588 52598
= 52451 42
= 52450 1
+ 52438 17
+ 64 52602
+ 51 112
* 52603 52604
+ 52463 112
+ 52459 52606
* 52607 51947
= 52608 1
+ 64 52436
+ 52610 52455
+ 52459 52461
+ 52612 1
+ 52459 52485
= 52613 52614
spec 52595 52436 52596
spec 52615 52455 52616
* 64 52604
* 52602 52604
+ 52618 52619
* 52459 51947
* 52606 51947
+ 52621 52622
= 52623 1
+ 52610 52619
+ 52612 52622
= 52626 52613
= 52622 1
+ 52438 52441
+ 52629 52442
+ 52463 52466
+ 52631 1
+ 52463 52499
= 52632 52633
spec 52564 52441 52565
spec 52634 52442 52635
* 52438 52604
* 17 52604
+ 52637 52638
* 52463 51947
* 112 51947
+ 52640 52641
= 52642 1
+ 52629 52638
+ 52631 52641
= 52645 52632
= 52641 1
+ 51801 52437
* 112 51
+ 52649 52462
= 52650 52517
spec 53 17 3885
refl 52648
law 52653
subst 52651 51801 17 52652 52654
* 112 216
+ 52649 238
= 52656 52657
* 127 8
* 127 5
+ 52660 52306
= 52659 52661
all 52662
spec 74 17 3885
spec 52663 51 52664
spec 52658 112 52665
subst 52647 52648 52442 52655 52666
refl 52644
law 52668
subst 52646 52638 52442 52667 52669
+ 1 52641
= 52642 52671
= 52640 1
* 52438 51
* 52438 112
+ 52674 52675
* 52463 51
* 52463 127
+ 52677 52678
= 52679 1
+ 52438 52675
+ 52463 52678
= 52682 52492
= 52678 1
* 52437 112
* 1 52685
* 52462 127
* 5 52687
= 52688 59
* 52462 1
* 112 52306
= 52690 52691
* 52660 1
* 127 59
= 52693 52694
all 52695
spec 86 17 3885
spec 52696 112 52697
spec 52692 112 52698
refl 52686
law 52700
subst 52689 52685 52440 52699 52701
* 52463 1
* 5 52690
= 52703 52704
spec 85 52437 52303
spec 52705 112 52706
subst 52684 52686 52441 52702 52707
refl 52681
law 52709
subst 52683 52675 52441 52708 52710
+ 1 52678
= 52679 52712
spec 53 52438 3885
refl 52676
law 52715
subst 52713 52674 52438 52714 52716
subst 52680 52681 52629 52711 52717
* 52463 216
+ 52677 52703
= 52719 52720
* 52559 8
* 52559 5
* 52559 1
+ 52723 52724
= 52722 52725
all 52726
spec 74 52438 3885
spec 52727 51 52728
spec 52721 112 52729
subst 52673 52676 52629 52718 52730
refl 52639
law 52732
subst 52672 52637 52629 52731 52733
subst 52643 52644 52630 52670 52734
* 52606 1
+ 52703 238
= 52736 52737
* 52560 1
+ 52724 59
= 52739 52740
all 52741
spec 80 52438 3885
spec 52742 17 52743
spec 52738 52604 52744
subst 52628 52639 52630 52735 52745
subst 52628 52630 52455 52636 52746
refl 52625
law 52748
subst 52627 52619 52455 52747 52749
+ 1 52622
= 52623 52751
= 52621 1
* 64 51
* 64 112
+ 52754 52755
* 52459 51
* 52459 127
+ 52757 52758
= 52759 1
+ 64 52755
+ 52459 52758
= 52762 52478
* 52459 1
* 5 70
= 52764 52765
spec 85 5 52303
spec 52766 112 52767
refl 52761
law 52769
subst 52763 52755 52436 52768 52770
+ 1 52758
= 52759 52772
spec 53 64 3885
refl 52756
law 52775
subst 52773 52754 64 52774 52776
subst 52760 52761 52610 52771 52777
* 52459 216
+ 52757 52764
= 52779 52780
* 52437 8
* 52437 5
* 52437 1
+ 52783 52784
= 52782 52785
all 52786
spec 74 64 3885
spec 52787 51 52788
spec 52781 112 52789
subst 52753 52756 52610 52778 52790
refl 52620
law 52792
subst 52752 52618 52610 52791 52793
subst 52624 52625 52611 52750 52794
* 52607 1
+ 52764 52736
= 52796 52797
* 52511 1
+ 52784 59
= 52799 52800
all 52801
spec 80 64 3885
spec 52802 52602 52803
spec 52798 52604 52804
subst 52609 52620 52611 52795 52805
subst 52609 52611 52457 52617 52806
* 52603 283
* 52607 561
= 52809 52796
= 561 1
+ 112 51
spec 52199 51 52200
= 1 51978
= 51978 1
+ 112 0
s 52816
= 51985 193
add0 112
law 52819
refl 52817
law 52821
subst 52818 52816 112 52820 52822
addS 112 0
law 52824
subst 52815 52817 283 52823 52825
refl 52812
law 52827
subst 52814 52812 283 52826 52828
subst 52811 52812 52604 52813 52829
refl 52808
law 52831
subst 52810 283 52604 52830 52832
* 1 561
= 52450 52834
= 52449 1
+ 64 52438
+ 52837 17
+ 52459 52463
+ 52839 1
+ 52459 52492
= 52840 52841
spec 52595 52438 52596
spec 52842 17 52843
= 52449 49696
= 52448 1
* 1 52502
* 5 25
+ 52459 59
= 52848 52849
spec 73 5 51852
spec 52850 52437 52851
= 52448 59
= 52431 1
= 52431 42
= 52306 52298
spec 66 112 3885
spec 52856 17 52857
refl 445
law 52859
subst 52855 348 52437 52858 52860
subst 52854 52511 52502 52520 52861
refl 448
law 52863
subst 52853 445 52502 52862 52864
subst 52846 52847 52837 52852 52865
refl 449
law 52867
subst 52845 448 52837 52866 52868
subst 52836 52838 52603 52844 52869
refl 450
law 52871
subst 52835 449 52603 52870 52872
subst 52601 52808 52605 52833 52873
subst 52601 52605 52457 52807 52874
refl 451
law 52876
subst 52600 450 52457 52875 52877
subst 52453 52458 52447 52599 52878
subst 52452 451 52447 52879 52877
+ 52441 52502
+ 52438 52881
+ 52436 52882
+ 64 52883
+ 17 52884
+ 17 52462
+ 52466 52886
+ 52463 52887
+ 52461 52888
+ 52459 52889
+ 112 52890
= 52891 1
+ 17 52883
+ 64 52893
+ 112 52889
+ 52459 52895
= 52896 52478
= 52895 1
+ 17 52882
+ 52436 52899
+ 112 52888
+ 52461 52901
= 52902 52485
= 52901 1
+ 17 52881
+ 52438 52905
+ 112 52887
+ 52463 52907
= 52908 52492
= 52907 1
+ 52441 52503
+ 112 52886
+ 52466 52912
= 52913 52499
refl 52911
law 52915
subst 52914 52503 52443 52510 52916
+ 112 52499
+ 52466 113
= 52918 52919
spec 52507 52441 52508
spec 52920 52502 52921
subst 52910 52911 52444 52917 52922
refl 52906
law 52924
subst 52909 52905 52444 52923 52925
+ 112 52492
+ 52463 113
= 52927 52928
spec 52507 52438 52508
spec 52929 52881 52930
subst 52904 52906 52445 52926 52931
refl 52900
law 52933
subst 52903 52899 52445 52932 52934
+ 112 52485
+ 52461 113
= 52936 52937
spec 52507 52436 52508
spec 52938 52882 52939
subst 52898 52900 52446 52935 52940
refl 52894
law 52942
subst 52897 52893 52446 52941 52943
+ 112 52478
+ 52459 113
= 52945 52946
spec 52507 64 52508
spec 52947 52883 52948
subst 52892 52894 52447 52944 52949
= 52433 113
= 52432 1
* 1 112
+ 1 52953
+ 51 52954
* 52955 52502
* 5 127
+ 5 52957
+ 51 52958
* 52959 52886
= 52960 1
+ 52436 52629
+ 64 52962
+ 52502 52963
+ 52461 52631
+ 52459 52965
+ 52886 52966
= 52967 1
+ 52441 52437
+ 52438 52969
+ 52436 52970
+ 64 52971
+ 5 52972
+ 52466 52462
+ 52463 52974
+ 52461 52975
+ 52459 52976
+ 17 52977
= 52978 1
+ 5 52971
+ 64 52980
+ 17 52976
+ 52459 52982
= 52983 52478
= 52982 1
+ 5 52970
+ 52436 52986
+ 17 52975
+ 52461 52988
= 52989 52485
= 52988 1
+ 5 52969
+ 52438 52992
+ 17 52974
+ 52463 52994
= 52995 52492
+ 17 52499
+ 52466 25
= 52997 52998
spec 40702 52441 40703
spec 52999 52437 53000
refl 52993
law 53002
subst 52996 52992 52881 53001 53003
+ 17 52492
+ 52463 25
= 53005 53006
spec 40702 52438 40703
spec 53007 52969 53008
subst 52991 52993 52882 53004 53009
refl 52987
law 53011
subst 52990 52986 52882 53010 53012
+ 17 52485
+ 52461 25
= 53014 53015
spec 40702 52436 40703
spec 53016 52970 53017
subst 52985 52987 52883 53013 53018
refl 52981
law 53020
subst 52984 52980 52883 53019 53021
+ 17 52478
+ 52459 25
= 53023 53024
spec 40702 64 40703
spec 53025 52971 53026
subst 52979 52981 52884 53022 53027
+ 52437 52963
+ 5 53029
+ 52462 52966
+ 17 53031
= 53032 25
= 53031 1
+ 52437 52962
+ 64 53035
+ 52462 52965
+ 52459 53037
= 53038 52478
= 53037 1
+ 52437 52629
+ 52436 53041
+ 52462 52631
+ 52461 53043
= 53044 52485
= 53043 1
+ 52437 52441
+ 52438 53047
+ 52462 52466
+ 52463 53049
= 53050 52492
spec 52518 52441 52519
refl 53048
law 53053
subst 53051 53047 52969 53052 53054
+ 52462 52492
+ 52463 52516
= 53056 53057
+ 51631 8
+ 51631 1
+ 5 53060
= 53059 53061
all 53062
spec 34 52437 3885
spec 53063 52438 53064
spec 53058 52441 53065
subst 53046 53048 52970 53055 53066
refl 53042
law 53068
subst 53045 53041 52970 53067 53069
+ 52462 52485
+ 52461 52516
= 53071 53072
spec 53063 52436 53064
spec 53073 52629 53074
subst 53040 53042 52971 53070 53075
refl 53036
law 53077
subst 53039 53035 52971 53076 53078
+ 52462 52478
+ 52459 52516
= 53080 53081
spec 53063 64 53064
spec 53082 52962 53083
subst 53034 53036 52972 53079 53084
refl 53030
law 53086
subst 53033 53029 52972 53085 53087
+ 52886 1
+ 17 52516
= 53089 53090
spec 40722 52437 40723
spec 53091 52963 53092
subst 52968 53030 52973 53088 53093
subst 52968 52973 52884 53028 53094
* 51 52502
* 52954 52502
+ 53096 53097
* 51 52886
* 52958 52886
+ 53099 53100
= 53101 1
+ 52502 53097
+ 52886 53100
= 53104 53089
= 53100 1
+ 52436 52441
+ 52837 53107
+ 52461 52466
+ 52839 53109
= 53110 1
+ 52438 53107
+ 64 53112
+ 52463 53109
+ 52459 53114
= 53115 52478
+ 52463 52485
+ 52461 52492
= 53117 53118
+ 52559 1
+ 5 53120
= 52562 53121
all 53122
spec 34 52438 3885
spec 53123 52436 53124
spec 53119 52441 53125
refl 53113
law 53127
subst 53116 53112 52962 53126 53128
spec 52842 53107 52843
subst 53111 53113 52963 53129 53130
* 52953 52502
+ 52847 53132
* 5 52886
* 52957 52886
+ 53134 53135
= 53136 1
+ 52837 53132
+ 52839 53135
= 53139 52840
= 53135 1
* 52953 5
* 52953 52437
+ 53142 53143
* 52957 17
* 52957 52462
+ 53145 53146
= 53147 1
+ 52436 53143
+ 52461 53146
= 53150 52485
= 53146 1
* 112 52437
* 1 53153
* 127 52462
* 5 53155
= 53156 59
= 53155 1
* 348 112
* 52430 127
= 53160 52298
refl 53159
law 53162
subst 53161 348 52437 52858 53163
= 1 53160
* 52430 1
* 127 238
= 53166 53167
all 52320
spec 86 112 3885
spec 53169 17 53170
spec 53168 112 53171
subst 53165 53159 53153 53172 53163
subst 53158 53159 52685 53164 53173
subst 53158 52685 52440 52699 53174
refl 53154
law 53176
subst 53157 53153 52440 53175 53177
* 52957 1
* 5 52306
= 53179 53180
spec 85 112 52303
spec 53181 52437 53182
subst 53152 53154 52441 53178 53183
refl 53149
law 53185
subst 53151 53143 52441 53184 53186
+ 1 53146
= 53147 53188
= 53145 1
* 1 148
* 5 146
= 53192 59
spec 52856 5 52857
refl 53191
law 53195
subst 53193 148 52435 53194 53196
spec 53181 5 53182
subst 53190 53191 52436 53197 53198
refl 53144
law 53200
subst 53189 53142 52436 53199 53201
subst 53148 53149 53107 53187 53202
* 52957 25
+ 53145 53179
= 53204 53205
* 17 364
* 53207 8
* 53207 5
* 53207 1
+ 53209 53210
= 53208 53211
all 53212
spec 74 52953 3885
spec 53213 5 53214
spec 53206 52437 53215
subst 53141 53144 53107 53203 53216
refl 53138
law 53218
subst 53140 53132 53107 53217 53219
+ 1 53135
= 53136 53221
refl 53133
law 53223
subst 53222 52847 52837 52852 53224
subst 53137 53138 53108 53220 53225
* 52958 1
+ 59 53179
= 53227 53228
spec 79 52953 51878
spec 53229 52502 53230
subst 53106 53133 53108 53226 53231
subst 53106 53108 52963 53131 53232
refl 53103
law 53234
subst 53105 53097 52963 53233 53235
+ 1 53100
= 53101 53237
= 53099 1
* 51 52437
+ 22826 53240
* 51 52462
+ 51354 53242
= 53243 1
+ 5 53240
+ 17 53242
= 53246 25
spec 56 52437 3885
refl 53245
law 53249
subst 53247 53240 52437 53248 53250
+ 1 53242
= 53243 53252
spec 56 5 3885
refl 53241
law 53255
subst 53253 22826 5 53254 53256
subst 53244 53245 52502 53251 53257
* 51 25
+ 51354 55
= 53259 53260
* 51 8
+ 22826 55
= 53262 53263
all 53264
spec 74 51 3885
spec 53265 5 53266
spec 53261 52437 53267
subst 53239 53241 52502 53258 53268
refl 53098
law 53270
subst 53238 53096 52502 53269 53271
subst 53102 53103 52964 53236 53272
* 52959 1
+ 55 53227
= 53274 53275
spec 51969 52954 51970
spec 53276 52502 53277
subst 52961 53098 52964 53273 53278
subst 52961 52964 52884 53095 53279
* 52955 445
* 52959 52431
= 53282 53274
refl 53281
law 53284
subst 53283 445 52502 52862 53285
* 1 52431
= 52432 53287
= 666 1
+ 52954 51
+ 52958 51
= 53291 1
+ 51 52953
+ 1 53293
spec 48833 52953 48835
+ 52953 51
+ 1 53296
+ 52957 51
+ 5 53298
= 53299 8
+ 52957 1
+ 1 52957
= 53301 53302
spec 15 52953 3885
spec 53303 51 53304
refl 53297
law 53306
subst 53300 53296 53293 53305 53307
+ 52958 1
+ 5 53301
= 53309 53310
spec 22 52953 48845
spec 53311 51 53312
subst 53292 53297 53294 53308 53313
subst 53292 53294 52955 53295 53314
s 52954
= 1 53291
+ 52954 0
s 53318
+ 52958 0
s 53320
= 53321 193
add0 52954
law 53323
refl 53319
law 53325
subst 53322 53318 52954 53324 53326
addS 52954 0
law 53328
subst 53292 53319 53316 53327 53329
refl 53290
law 53331
subst 53317 53290 53316 53330 53332
= 666 193
= 568 1
* 52604 1
* 51947 5
= 53337 1
+ 55 238
+ 22826 52660
= 53340 1
+ 1 238
+ 5 52660
= 53343 8
spec 52856 1 52857
refl 53342
law 53346
subst 53344 238 52953 53345 53347
+ 1 52660
= 53340 53349
refl 53339
law 53351
subst 53350 55 1 52365 53352
subst 53341 53342 52954 53348 53353
* 51947 1
+ 55 52306
= 53355 53356
spec 51969 112 51970
spec 53357 1 53358
subst 53338 53339 52954 53354 53359
= 568 64
refl 288
law 53362
subst 53361 283 52604 52830 53363
subst 53335 53336 52954 53360 53364
refl 444
law 53366
subst 53334 288 52954 53365 53367
subst 53289 53316 53290 53333 53368
subst 53289 53290 52955 53315 53369
refl 446
law 53371
subst 53288 444 52955 53370 53372
subst 52952 53281 52956 53286 53373
subst 52952 52956 52884 53280 53374
refl 447
law 53376
subst 52951 446 52884 53375 53377
subst 52434 52885 52447 52950 53378
subst 52434 52447 451 52880 53379
gen 53380
gen 53381
gen 53382
gen 53383
mp 456 52429 53384
intro 53385
imp 423 51184
all 53387
imp 53388 89
all 53389
imp 53390 89
imp 204 53391
all 53392
spec 53392 1 3885
spec 92 1 3885
mp 92 53394 53395
intro 53396
imp 287 51184
all 53398
imp 53399 89
all 53400
imp 53401 89
imp 379 53402
imp 53392 53403
all 53404
imp 22877 434
all 53406
imp 53407 89
all 53408
imp 53409 89
imp 97 53410
ind 53392
* 2791 1
* 303 0
s 53414
= 53413 53415
imp 53416 89
all 53417
imp 53418 89
imp 22877 53419
all 53420
spec 53408 0 3885
spec 181 1 3885
imp 97 186
imp 22873 53424
spec 9455 0 9456
spec 53425 1 53426
mp 22877 53427 3885
mp 97 53428 22495
mp 180 53423 53429
intro 53430
dne 53431
intro 53432
gen 53433
mp 53421 53422 53434
intro 53435
intro 53436
mp 53411 53412 53437
spec 50389 5 50390
mp 102 53439 50392
mp 379 53440 3885
mp 204 3885 53441
= 7 561
imp 53443 89
all 53444
imp 53445 89
* 49996 17
s 53447
= 51192 53448
imp 53449 89
all 53450
imp 53451 89
imp 53446 53452
all 53453
imp 53454 89
all 53455
imp 53456 89
* 384 5
= 53458 51397
imp 53459 89
all 53460
imp 53461 89
imp 53462 89
all 53463
= 113 112
imp 53465 89
all 53466
imp 53467 89
* 514 5
= 53469 51408
imp 53470 89
all 53471
imp 53472 89
imp 53473 89
all 53474
imp 53475 89
imp 7097 53476
imp 51335 53477
imp 49994 53478
imp 49987 53479
imp 49575 50044
imp 229 53481
all 53482
* 685 5
s 51433
= 53484 53485
imp 53486 89
all 53487
imp 53488 89
imp 53489 89
all 53490
imp 53491 89
imp 379 53492
imp 50125 53493
imp 53483 53494
imp 50040 53495
all 53496
= 216 519
imp 53498 89
all 53499
imp 53500 89
= 59 690
imp 53502 89
all 53503
imp 53504 89
imp 363 53505
imp 229 53506
all 53507
* 6993 5
* 50194 1
s 53510
= 53509 53511
imp 53512 89
all 53513
imp 53514 89
imp 53515 89
all 53516
imp 53517 89
imp 379 53518
imp 375 53519
imp 53508 53520
imp 53501 53521
all 53522
all 53523
spec 400 112 3885
spec 53524 17 53525
spec 53497 17 53526
spec 53480 5 53527
mp 359 53528 3885
mp 371 53529 3885
spec 92 17 3885
mp 53468 53530 53531
mp 2409 53532 3885
= 7 563
imp 53534 89
all 53535
imp 53536 89
* 51523 17
s 53538
= 51549 53539
imp 53540 89
all 53541
imp 53542 89
imp 53537 53543
all 53544
imp 53545 89
all 53546
imp 53547 89
= 7 849
imp 53549 89
all 53550
imp 53551 89
* 7032 1
* 50282 17
s 53554
= 53553 53555
imp 53556 89
all 53557
imp 53558 89
imp 53552 53559
all 53560
imp 53561 89
all 53562
imp 53563 89
* 127 53539
+ 53565 17
* 51523 53566
s 53567
= 51549 53568
imp 53569 89
all 53570
imp 53571 89
imp 53537 53572
all 53573
* 17 51397
+ 53575 1
spec 53562 53576 3885
* 6993 1
= 53578 5
imp 53579 89
all 53580
imp 53581 89
s 51623
* 51241 53583
* 112 53583
+ 53585 5
* 49996 53586
s 53587
= 1 53568
* 51523 1
s 53590
* 127 53591
+ 53592 1
* 51523 53593
s 53594
* 51525 53591
= 53595 53596
* 50282 1
s 53598
* 5 53599
+ 53600 1
* 50282 53601
s 53602
* 50282 5
s 53604
* 53605 53599
= 53603 53606
all 53607
spec 411 49996 3885
spec 53608 112 53609
spec 53597 5 53610
refl 53588
law 53612
subst 53589 53588 53584 53611 53613
imp 10856 89
* 51525 53539
= 51549 53616
imp 53617 89
all 53618
imp 53619 89
* 50282 364
s 53621
= 53578 53622
imp 53623 89
all 53624
imp 53625 89
* 53622 5
= 53578 53627
imp 53628 89
all 53629
imp 53630 89
imp 53626 53631
= 51477 17
imp 53633 89
all 53634
imp 53635 89
= 51477 69
imp 53637 89
all 53638
imp 53639 89
imp 53636 53640
all 53641
* 193 512
s 53643
spec 249 53644 3885
spec 53642 51241 53645
spec 53632 53583 53646
= 53553 53622
imp 53648 89
all 53649
imp 53650 89
imp 6967 53651
spec 53652 1 3885
spec 209 127 51133
spec 251 127 20440
mp 53537 53655 3885
mp 33521 53654 53656
mp 53615 53657 3885
mp 7207 53653 53658
mp 51553 53647 53659
mp 53620 3885 53660
intro 53661
* 50282 112
s 53663
* 53622 53664
= 53553 53665
imp 53666 89
all 53667
imp 53668 89
subst 3553 1 127 3885 4756
* 849 690
s 53671
* 53672 1
= 53673 5
imp 53674 89
all 53675
imp 53676 89
* 53583 51241
= 1 53616
* 51525 1
* 1 51525
= 53680 53681
spec 66 51241 3885
spec 53682 53583 53683
refl 53584
law 53685
subst 53679 53584 53678 53684 53686
* 563 519
s 53688
* 53689 1
= 53690 53539
imp 53691 89
all 53692
imp 53693 89
= 53673 53664
imp 53695 89
all 53696
imp 53697 89
* 53664 5
= 53673 53699
imp 53700 89
all 53701
imp 53702 89
imp 53698 53703
* 2001 757
s 53705
* 53706 1
= 53707 17
imp 53708 89
all 53709
imp 53710 89
= 53707 69
imp 53712 89
all 53713
imp 53714 89
imp 53711 53715
all 53716
spec 249 10008 3885
spec 53717 53583 53718
spec 53704 51241 53719
* 10008 17
= 53721 53583
spec 53692 17 3885
mp 53722 53723 3885
intro 53724
mp 53694 53720 53725
subst 53677 53678 53584 53687 53726
subst 53669 127 1 53670 53727
mp 53620 3885 53728
intro 53729
mp 53615 53662 53730
intro 53731
dne 53732
subst 53582 53584 53588 53614 53733
intro 53734
gen 53735
mp 53574 53577 53736
intro 53737
mp 53564 3885 53738
intro 53739
gen 53740
mp 53461 3885 53741
intro 53742
dne 53743
mp 53548 3885 53744
intro 53745
gen 53746
mp 53464 53533 53747
intro 53748
dne 53749
mp 53457 3885 53750
intro 53751
gen 53752
mp 53390 53442 53753
intro 53754
dne 53755
intro 53756
intro 53757
gen 53758
mp 53405 53438 53759
mp 53393 53397 53760
intro 53761
intro 53762
gen 53763
gen 53764
mp 443 53386 53765
intro 53766
s 148
* 17 53768
+ 53769 5
* 112 53770
s 53771
= 53772 1
* 17 17
* 5 53774
* 1 53775
* 1 17
+ 53777 52459
+ 53776 53778
+ 51 53779
s 348
* 53781 53768
= 1 53782
= 53782 1
+ 51 52459
+ 51 53777
* 53785 53786
+ 51 52437
+ 51 52435
* 53788 53789
= 53790 1
+ 53776 52459
+ 53786 53792
* 5 52440
+ 53794 52437
+ 53789 53795
= 53796 1
+ 53777 53792
+ 51 53798
+ 52435 53795
+ 51 53800
= 53801 216
+ 53794 1
+ 52435 53803
+ 52435 1
+ 53794 53805
= 53804 53806
+ 52460 8
+ 52460 1
+ 5 53809
= 53808 53810
all 53811
spec 34 53777 3885
spec 53812 53776 53813
spec 53807 52459 53814
refl 53799
law 53816
subst 53802 53798 53779 53815 53817
+ 53789 1
+ 51 53805
= 53819 53820
spec 10461 53777 10462
spec 53821 53792 53822
subst 53797 53799 53780 53818 53823
* 51 53786
* 52459 53786
+ 53825 53826
* 51 53789
* 52437 53789
+ 53828 53829
= 53830 1
+ 53786 53826
+ 53789 53829
= 53833 53819
= 53829 1
+ 52459 53776
+ 52437 1
+ 1 52437
= 53837 53838
spec 15 52459 3885
spec 53839 53776 53840
* 52459 53777
+ 52757 53842
* 52437 51
* 52437 52435
+ 53844 53845
= 53846 1
+ 52459 53842
+ 52437 53845
= 53849 53837
= 53845 1
* 1 53774
* 5 53852
* 5 52439
* 17 53854
= 53855 1
* 64 53774
spec 52766 53774 52767
* 59 53774
* 69 52439
* 1 52439
= 53860 53861
= 70 53777
spec 66 5 3885
spec 53863 1 53864
refl 53859
law 53866
subst 53862 59 64 53865 53867
= 1 53860
* 148 1
* 112 59
= 53870 53871
all 53872
spec 86 5 3885
spec 53873 1 53874
spec 84 53774 53875
subst 53869 53859 53853 53876 53867
subst 53856 53859 53857 53868 53877
subst 53856 53857 53776 53858 53878
* 17 53777
* 5 53880
* 112 52435
* 17 53882
= 53883 70
= 53882 1
* 53777 17
* 52435 1
* 5 238
= 53887 53888
spec 85 17 52303
spec 53889 17 53890
* 70 17
* 148 112
= 53893 52953
= 238 52953
spec 66 17 3885
spec 53895 1 53896
refl 53892
law 53898
subst 53894 70 53777 53897 53899
= 1 53893
spec 52696 1 52697
spec 53872 17 53902
subst 53901 53892 53880 53903 53899
subst 53885 53892 53886 53900 53904
subst 53885 53886 53852 53891 53905
refl 53881
law 53907
subst 53884 53880 53852 53906 53908
* 17 238
= 52784 53910
spec 53873 17 53874
spec 53911 53777 53912
subst 53851 53881 53853 53909 53913
subst 53851 53853 53776 53879 53914
refl 53848
law 53916
subst 53850 53842 53776 53915 53917
+ 1 53845
= 53846 53919
spec 53 52459 3885
refl 53843
law 53922
subst 53920 52757 52459 53921 53923
subst 53847 53848 53836 53918 53924
* 52437 216
+ 53844 52784
= 53926 53927
* 52462 8
* 52462 5
+ 53930 52690
= 53929 53931
all 53932
spec 74 52459 3885
spec 53933 51 53934
spec 53928 53777 53935
subst 53835 53843 53836 53925 53936
subst 53835 53836 53792 53841 53937
refl 53832
law 53939
subst 53834 53826 53792 53938 53940
+ 1 53829
= 53830 53942
= 53828 1
* 51 51
* 51 53777
+ 53945 53946
* 51 52435
+ 53945 53948
= 53949 1
+ 51 53946
+ 51 53948
= 53952 216
spec 56 53777 3885
refl 53951
law 53955
subst 53953 53946 53777 53954 53956
+ 1 53948
= 53949 53958
spec 56 51 3885
refl 53947
law 53961
subst 53959 53945 51 53960 53962
subst 53950 53951 53786 53957 53963
* 51 216
+ 53945 55
= 53965 53966
spec 53265 51 53266
spec 53967 53777 53968
subst 53944 53947 53786 53964 53969
refl 53827
law 53971
subst 53943 53825 53786 53970 53972
subst 53831 53832 53793 53941 53973
* 53788 1
+ 55 52784
= 53975 53976
spec 51969 52459 51970
spec 53977 53786 53978
subst 53791 53827 53793 53974 53979
subst 53791 53793 53780 53824 53980
* 53785 402
* 53788 53768
= 53983 53975
= 53768 1
+ 53777 51
+ 1 52435
= 53805 53987
spec 15 53777 3885
spec 53988 51 53989
s 53777
+ 52435 51
= 1 53992
= 53992 1
+ 53777 0
s 53995
+ 52435 0
s 53997
= 53998 193
add0 53777
law 54000
refl 53996
law 54002
subst 53999 53995 53777 54001 54003
addS 53777 0
law 54005
subst 53994 53996 53991 54004 54006
refl 53986
law 54008
subst 53993 53986 53991 54007 54009
= 53768 193
refl 402
law 54012
subst 54011 70 53777 53897 54013
subst 53985 53991 53986 54010 54014
subst 53985 53986 53786 53990 54015
refl 53982
law 54017
subst 53984 402 53786 54016 54018
* 1 53768
= 53782 54020
= 53781 1
+ 52459 51
spec 53839 51 53840
s 52459
+ 52437 51
= 1 54026
= 54026 1
+ 52459 0
s 54029
+ 52437 0
s 54031
= 54032 193
add0 52459
law 54034
refl 54030
law 54036
subst 54033 54029 52459 54035 54037
addS 52459 0
law 54039
subst 54028 54030 54025 54038 54040
refl 54023
law 54042
subst 54027 54023 54025 54041 54043
= 53781 193
spec 53895 5 53896
refl 407
law 54047
subst 54045 69 52459 54046 54048
subst 54022 54025 54023 54044 54049
subst 54022 54023 53785 54024 54050
refl 408
law 54052
subst 54021 407 53785 54051 54053
subst 53784 53982 53787 54019 54054
subst 53784 53787 53780 53981 54055
subst 53783 408 53780 54056 54053
+ 53779 51
+ 52435 52437
+ 53794 54059
+ 54060 51
= 54061 1
+ 51 53778
+ 53776 54063
+ 53794 216
+ 51 53803
= 54065 54066
* 17 52465
+ 54068 8
+ 54068 1
+ 5 54070
= 54069 54071
all 54072
spec 34 53776 3885
spec 54073 51 54074
spec 54067 53778 54075
+ 53778 51
+ 53776 54077
+ 54059 51
+ 53794 54079
= 54080 53803
= 54079 1
+ 53777 53785
+ 52435 216
= 54084 53820
spec 53812 51 53813
spec 54085 52459 54086
+ 53777 54023
+ 52435 54026
= 54089 53805
refl 54088
law 54091
subst 54090 54023 53785 54024 54092
+ 54059 1
+ 52435 53837
= 54094 54095
+ 52460 5
+ 54097 1
= 54098 53808
all 54099
spec 23 53777 3885
spec 54100 52459 54101
spec 54096 51 54102
subst 54082 54088 54083 54093 54103
subst 54082 54083 54063 54087 54104
refl 54078
law 54106
subst 54081 54077 54063 54105 54107
+ 54060 1
+ 53794 54094
= 54109 54110
+ 54068 5
+ 54112 1
= 54113 54069
all 54114
spec 23 53776 3885
spec 54115 53778 54116
spec 54111 51 54117
subst 54062 54078 54064 54108 54118
subst 54062 54064 53780 54076 54119
s 53779
= 1 54061
+ 53779 0
s 54123
+ 54060 0
s 54125
= 54126 193
add0 53779
law 54128
refl 54124
law 54130
subst 54127 54123 53779 54129 54131
addS 53779 0
law 54133
subst 54062 54124 54121 54132 54134
refl 54058
law 54136
subst 54122 54058 54121 54135 54137
= 53772 193
= 53771 1
* 1 52459
+ 54141 5
+ 1 54142
* 17 54143
* 5 52437
+ 54145 17
+ 5 54146
* 112 54147
= 54148 1
* 17 54142
+ 70 54150
* 112 54146
+ 148 54152
= 54153 1
+ 53777 54150
+ 52435 54152
= 54156 53805
= 54152 1
* 17 54141
+ 54159 69
* 112 54145
+ 54161 348
= 54162 1
+ 53776 69
+ 53794 348
= 54165 53803
refl 54164
law 54167
subst 54166 69 52459 54046 54168
+ 1 348
= 54162 54170
= 54161 1
* 17 52459
* 1 54173
* 5 53153
= 54175 59
= 53153 1
* 52459 17
spec 53911 17 53912
* 69 17
= 53159 52953
refl 54180
law 54182
subst 54181 69 52459 54046 54183
= 1 53159
* 348 1
* 112 70
= 54186 54187
spec 52696 5 52697
spec 54188 17 54189
subst 54185 54180 54173 54190 54183
subst 54177 54180 54178 54184 54191
subst 54177 54178 53775 54179 54192
refl 54174
law 54194
subst 54176 54173 53775 54193 54195
* 53777 52459
spec 53889 52459 53890
* 70 52459
* 148 52437
= 54200 52438
refl 54199
law 54202
subst 54201 70 53777 53897 54203
= 1 54200
spec 53872 52459 53902
subst 54205 54199 54159 54206 54203
subst 54172 54199 54197 54204 54207
subst 54172 54197 54174 54198 54208
subst 54172 54174 53776 54196 54209
refl 54160
law 54211
subst 54171 54159 53776 54210 54212
subst 54163 54164 53792 54169 54213
+ 54145 1
* 112 54215
+ 54161 238
= 54216 54217
spec 52663 54141 52664
spec 54218 5 54219
subst 54158 54160 53792 54214 54220
refl 54155
law 54222
subst 54157 54150 53792 54221 54223
+ 1 54152
= 54153 54225
refl 54151
law 54227
subst 54226 70 53777 53897 54228
subst 54154 54155 53798 54224 54229
spec 52663 1 52664
spec 51814 54142 54231
subst 54149 54151 53798 54230 54232
subst 54149 53798 53779 53815 54233
= 53771 238
= 53770 1
+ 54142 1
+ 54146 5
= 54238 1
+ 54141 13
+ 54145 8
+ 5 54215
= 54241 54242
* 17 52462
+ 54244 8
+ 54244 1
+ 5 54246
= 54245 54247
all 54248
spec 34 54141 3885
spec 54249 1 54250
spec 54243 5 54251
+ 54141 8
+ 54145 18
= 54254 54215
refl 54253
law 54256
subst 54255 8 13 52014 54257
+ 54146 1
+ 54145 25
= 54259 54260
+ 54244 5
+ 54262 1
= 54263 54245
all 54264
spec 23 54141 3885
spec 54265 5 54266
spec 54261 1 54267
subst 54239 54253 54240 54258 54268
subst 54239 54240 54143 54252 54269
= 53770 13
= 53769 1
* 5 53786
* 17 53789
= 54274 1
+ 5 54141
spec 51159 54141 51160
* 5 53777
+ 51798 54278
* 17 52435
+ 51801 54280
= 54281 1
+ 5 54278
+ 17 54280
= 54284 25
= 54280 1
* 64 17
spec 52766 17 52767
* 59 17
* 69 112
= 54290 52953
refl 54289
law 54292
subst 54291 59 64 53865 54293
= 1 54290
spec 84 17 53875
subst 54295 54289 54278 54296 54293
subst 54286 54289 54287 54294 54297
subst 54286 54287 54141 54288 54298
refl 54283
law 54300
subst 54285 54278 54141 54299 54301
+ 1 54280
= 54281 54303
refl 54279
law 54305
subst 54304 51798 5 51824 54306
subst 54282 54283 54276 54302 54307
spec 51831 53777 51832
subst 54275 54279 54276 54308 54309
subst 54275 54276 54142 54277 54310
= 53769 70
refl 403
law 54313
subst 54312 402 53786 54016 54314
subst 54272 54273 54142 54311 54315
refl 404
law 54317
subst 54271 403 54142 54316 54318
subst 54236 54237 54143 54270 54319
refl 405
law 54321
subst 54235 404 54143 54320 54322
subst 54140 54144 53779 54234 54323
refl 406
law 54325
subst 54139 405 53779 54324 54326
subst 53773 54121 54058 54138 54327
subst 53773 54058 53780 54120 54328
subst 53773 53780 408 54057 54329
gen 54330
gen 54331
gen 54332
mp 412 53767 54333
intro 54334
* 49741 5
* 10008 1
s 54337
= 54336 54338
imp 54339 89
all 54340
imp 54341 89
imp 54342 89
all 54343
imp 54344 89
= 58 364
imp 54346 89
all 54347
spec 49993 193 3885
mp 220 54349 24311
= 113 127
imp 54351 89
all 54352
imp 54353 89
imp 635 186
imp 2365 54355
spec 9455 17 9456
spec 54356 112 54357
+ 193 5
= 54359 17
spec 421 5 3885
+ 6 17
= 54362 1
+ 51 13
+ 168 5
= 1 54365
= 54365 1
+ 51 17
+ 54368 5
= 54369 1
+ 51 18
= 54371 216
refl 10459
law 54373
subst 54372 8 13 52014 54374
+ 54368 1
= 54376 40697
spec 10461 5 10462
spec 54377 1 54378
subst 54370 10459 54364 54375 54379
= 54365 13
spec 51159 51 51160
+ 17 51
= 1 54383
= 54383 1
+ 17 0
s 54386
= 54387 193
add0 5
law 54389
refl 10528
law 54391
subst 54388 10527 5 54390 54392
addS 5 0
law 54394
subst 54385 10528 6 54393 54395
refl 10492
law 54397
subst 54384 10492 6 54396 54398
subst 20615 10492 10457 54382 54399
refl 7
law 54401
subst 54381 6 10457 54400 54402
subst 54367 10458 54364 54380 54403
subst 54366 7 54364 54404 54402
+ 216 5
spec 10460 5 10500
= 54362 42
refl 54359
law 54409
subst 54408 193 216 10541 54410
subst 54363 54406 54364 54407 54411
subst 54363 54364 7 54405 54412
subst 54363 7 17 3885 54413
mp 54360 54361 54414
intro 54415
mp 423 54358 54416
mp 54354 54417 3885
mp 7097 54350 54418
* 1581 5
s 53690
= 54420 54421
imp 54422 89
all 54423
imp 54424 89
imp 54425 89
all 54426
imp 54427 89
* 49741 1
* 49740 49740
* 49740 54430
s 54431
= 54429 54432
imp 54433 89
all 54434
= 216 49740
imp 54436 89
all 54437
imp 54438 89
spec 346 380 3885
= 216 568
imp 54441 89
all 54442
imp 54443 89
imp 229 54444
imp 51343 54445
spec 236 168 3885
spec 54446 364 54447
mp 51339 54448 51375
mp 50040 54449 3885
mp 54439 54440 54450
* 563 690
s 54452
* 54453 5
s 53673
= 54454 54455
imp 54456 89
all 54457
imp 54458 89
imp 54459 89
all 54460
imp 54461 89
* 561 17
* 561 1580
* 54463 54464
+ 54465 5
* 1581 54466
= 54467 54421
imp 54468 89
all 54469
imp 54470 89
* 283 5
* 283 49740
* 54472 54473
+ 54474 1
spec 54460 54475 3885
* 49741 54475
* 10008 54474
s 54478
= 54477 54479
spec 54469 54474 3885
= 54467 1
* 49741 54474
+ 54483 54429
* 1581 54465
+ 54485 54420
= 54486 1
+ 54483 54432
* 1580 1580
* 1580 54489
s 54490
+ 54485 54491
= 54492 1
* 513 54474
s 54494
+ 54483 54495
* 9886 54465
s 54497
+ 54485 54498
= 54499 1
+ 49741 513
* 54501 54474
s 54502
+ 1581 9886
* 54504 54465
s 54505
* 1 54465
s 54507
= 54506 54508
= 1 53689
= 53689 1
+ 283 168
* 54512 512
s 54513
+ 561 283
* 54515 519
s 54516
= 54517 1
+ 49740 513
s 54519
= 1 54504
+ 1581 1
+ 1580 1
s 54523
= 54522 54524
spec 11 49740 3885
spec 54525 513 54526
refl 54501
law 54528
subst 54521 54501 54520 54527 54529
= 54517 193
* 54515 1
+ 571 288
= 54532 54533
* 40030 1
+ 50606 59
= 54535 54536
all 54537
spec 80 283 3885
spec 54538 168 54539
spec 54534 512 54540
refl 54514
law 54542
subst 54531 54513 54519 54541 54543
subst 54518 54520 54501 54530 54544
* 1 519
s 54546
= 53689 54547
+ 283 17
s 54549
= 1 54515
addS 283 17
law 54552
refl 54512
law 54554
subst 54551 54512 54550 54553 54555
= 563 193
+ 561 112
= 1 54558
refl 54549
law 54560
subst 54559 54549 127 3885 54561
refl 561
law 54563
subst 54557 127 54549 54562 54564
subst 51977 54550 54512 54556 54565
refl 10008
law 54567
subst 54548 561 54512 54566 54568
subst 54511 54514 54501 54545 54569
subst 54510 10008 54501 54570 54568
refl 54503
law 54572
subst 54509 54501 10008 54571 54573
+ 54483 54494
s 54575
+ 54485 54497
s 54577
= 54578 193
= 1 54505
* 54504 1
* 1581 1
* 9886 1
+ 54582 54583
= 54581 54584
+ 54453 5
* 54586 1
* 54453 1
+ 54588 59
= 54587 54589
all 54590
spec 80 49741 3885
spec 54591 513 54592
spec 54585 54474 54593
refl 54502
law 54595
subst 54580 54502 54575 54594 54596
refl 54576
law 54598
subst 54579 54575 54502 54597 54599
addS 54483 54494
law 54601
subst 54500 54576 54503 54600 54602
subst 54500 54503 54479 54574 54603
+ 54485 193
= 54492 54605
= 1 54497
= 54497 1
* 168 54472
* 512 54473
* 54609 54610
* 519 54464
* 1 54612
= 54613 54490
* 283 54463
= 1 54615
= 54615 1
* 168 5
* 283 54618
* 283 17
* 561 54620
= 54621 571
refl 54619
law 54623
subst 54622 54618 512 3885 54624
+ 54145 52435
+ 52459 54626
+ 5 54627
= 1 54621
= 54621 1
+ 5 52459
* 52604 54631
* 51947 52442
= 54633 1
+ 54631 54626
+ 52442 1
+ 17 53837
= 54636 54637
spec 40722 52459 40723
spec 54638 54626 54639
* 51 54631
* 112 54631
+ 54641 54642
* 51 52442
* 127 52442
+ 54644 54645
= 54646 1
+ 54631 54642
+ 52442 54645
= 54649 54636
= 54645 1
+ 52435 54145
+ 1 52460
= 53809 54653
spec 15 52435 3885
spec 54654 54145 54655
* 112 52459
+ 148 54657
* 127 52437
+ 146 54659
= 54660 1
+ 52435 54657
+ 52460 54659
= 54663 53809
= 54659 1
* 5 348
* 17 52430
= 54667 70
refl 54666
law 54669
subst 54668 348 52437 52858 54670
* 52435 17
* 52460 1
* 17 52306
= 54673 54674
spec 53873 112 53874
spec 54675 17 54676
* 148 17
* 146 112
= 54679 52953
refl 54678
law 54681
subst 54680 148 52435 53194 54682
= 1 54679
* 146 1
* 127 70
= 54685 54686
spec 53169 5 53170
spec 54687 17 54688
subst 54684 54678 54657 54689 54682
subst 54665 54678 54672 54683 54690
subst 54665 54672 54666 54677 54691
subst 54665 54666 54145 54671 54692
refl 54662
law 54694
subst 54664 54657 54145 54693 54695
+ 1 54659
= 54660 54697
refl 54658
law 54699
subst 54698 148 52435 53194 54700
subst 54661 54662 54652 54696 54701
* 127 25
+ 146 52306
= 54703 54704
* 364 8
+ 52308 51963
= 54706 54707
all 54708
spec 74 112 3885
spec 54709 5 54710
spec 54705 52459 54711
subst 54651 54658 54652 54702 54712
subst 54651 54652 54626 54656 54713
refl 54648
law 54715
subst 54650 54642 54626 54714 54716
+ 1 54645
= 54646 54718
= 54644 1
* 51 52459
+ 22826 54721
+ 51354 53240
= 54723 1
+ 5 54721
+ 17 53240
= 54726 25
spec 56 52459 3885
refl 54725
law 54729
subst 54727 54721 52459 54728 54730
+ 1 53240
= 54723 54732
refl 54722
law 54734
subst 54733 22826 5 53254 54735
subst 54724 54725 54631 54731 54736
spec 53261 52459 53267
subst 54720 54722 54631 54737 54738
refl 54643
law 54740
subst 54719 54641 54631 54739 54741
subst 54647 54648 54635 54717 54742
spec 53357 54631 53358
subst 54634 54643 54635 54743 54744
subst 54634 54635 54628 54640 54745
* 52604 54618
* 51947 54620
= 54748 53355
= 54620 1
* 54368 5
* 52604 17
= 54752 1
+ 22826 69
+ 51354 348
= 54755 1
+ 5 69
+ 17 348
= 54758 25
refl 54757
law 54760
subst 54759 69 52459 54046 54761
= 54755 54170
refl 54754
law 54764
subst 54763 22826 5 53254 54765
subst 54756 54757 54631 54762 54766
= 53336 53339
spec 51969 17 51970
spec 54768 5 54769
subst 54753 54754 54631 54767 54770
= 54620 53777
= 283 1
spec 49697 51 49698
= 1 52812
= 52812 1
= 52817 193
add0 17
law 54778
refl 54387
law 54780
subst 54777 54386 17 54779 54781
addS 17 0
law 54783
subst 54776 54387 168 54782 54784
refl 54383
law 54786
subst 54775 54383 168 54785 54787
subst 54773 54383 54368 54774 54788
refl 54618
law 54790
subst 54772 168 54368 54789 54791
subst 54750 54751 54631 54771 54792
refl 54747
law 54794
subst 54749 54618 54631 54793 54795
* 1 54620
= 54621 54797
subst 54798 283 52604 52830 54624
subst 54630 54747 54632 54796 54799
subst 54630 54632 54628 54746 54800
subst 54629 54619 54628 54801 54624
+ 5 52435
* 54368 54803
+ 17 52460
* 52604 54805
= 54806 1
+ 52459 54145
+ 54803 54808
+ 52437 54244
+ 54805 54810
= 54811 1
+ 52435 54808
+ 5 54813
+ 52460 54810
+ 17 54815
= 54816 25
= 54815 1
+ 52459 54652
+ 52460 54244
+ 52437 54820
= 54821 53837
refl 54819
law 54823
subst 54822 54652 54626 54656 54824
+ 52460 53837
+ 52437 53809
= 54826 54827
+ 52575 8
+ 52575 1
+ 5 54830
= 54829 54831
all 54832
spec 34 52435 3885
spec 54833 52459 54834
spec 54828 54145 54835
subst 54818 54819 54627 54825 54836
refl 54814
law 54838
subst 54817 54813 54627 54837 54839
+ 54805 1
+ 17 53809
= 54841 54842
spec 40722 52435 40723
spec 54843 54808 54844
subst 54812 54814 54628 54840 54845
* 51 54803
* 17 54803
+ 54847 54848
* 51 54805
* 112 54805
+ 54850 54851
= 54852 1
+ 54803 54848
+ 54805 54851
= 54855 54841
= 54851 1
+ 69 54280
* 112 52460
+ 348 54859
= 54860 1
+ 52459 54280
+ 52437 54859
= 54863 53837
= 54859 1
* 52459 112
spec 53911 112 53912
* 348 127
= 54868 52298
refl 54290
law 54870
subst 54869 69 52459 54046 54871
= 1 54868
spec 54188 112 54189
subst 54873 54290 54280 54874 54871
subst 54865 54290 54866 54872 54875
subst 54865 54866 54145 54867 54876
refl 54862
law 54878
subst 54864 54280 54145 54877 54879
+ 1 54859
= 54860 54881
refl 54858
law 54883
subst 54882 69 52459 54046 54884
subst 54861 54862 54808 54880 54885
* 112 25
+ 348 238
= 54887 54888
spec 52663 5 52664
spec 54889 52435 54890
subst 54857 54858 54808 54886 54891
refl 54854
law 54893
subst 54856 54848 54808 54892 54894
+ 1 54851
= 54852 54896
= 54850 1
+ 22826 53948
* 51 52460
+ 51354 54900
= 54901 1
+ 5 53948
+ 17 54900
= 54904 25
spec 56 52435 3885
refl 54903
law 54907
subst 54905 53948 52435 54906 54908
+ 1 54900
= 54901 54910
refl 54899
law 54912
subst 54911 22826 5 53254 54913
subst 54902 54903 54803 54909 54914
spec 53261 52435 53267
subst 54898 54899 54803 54915 54916
refl 54849
law 54918
subst 54897 54847 54803 54917 54919
subst 54853 54854 54809 54895 54920
spec 54768 54803 54769
subst 54807 54849 54809 54921 54922
subst 54807 54809 54628 54846 54923
* 54368 54472
* 52604 54463
= 54926 53336
= 54463 1
* 52604 5
* 51947 17
= 54930 1
+ 22826 148
+ 51354 146
= 54933 1
+ 5 148
+ 17 146
= 54936 25
refl 54935
law 54938
subst 54937 148 52435 53194 54939
+ 1 146
= 54933 54941
refl 54932
law 54943
subst 54942 22826 5 53254 54944
subst 54934 54935 54803 54940 54945
spec 53357 5 53358
subst 54931 54932 54803 54946 54947
= 54463 53777
refl 54472
law 54950
subst 54949 283 52604 52830 54951
subst 54928 54929 54803 54948 54952
refl 54925
law 54954
subst 54927 54472 54803 54953 54955
* 1 54463
= 54615 54957
refl 54609
law 54959
subst 54958 168 54368 54789 54960
subst 54617 54925 54804 54956 54961
subst 54617 54804 54628 54924 54962
subst 54617 54628 54619 54802 54963
subst 54617 54619 49740 54625 54964
subst 54616 54609 49740 54965 54960
* 1580 1
= 54967 54490
= 1 54612
= 54612 1
* 512 283
* 54971 49740
* 519 561
* 54973 1580
* 1 1580
= 54974 54975
* 519 1
= 54977 54546
spec 66 512 3885
spec 54978 283 54979
refl 54972
law 54981
subst 54976 54971 49740 54980 54982
= 1 54974
* 54973 1
* 519 571
= 54985 54986
* 690 5
* 54988 1
* 690 59
= 54989 54990
all 54991
spec 86 512 3885
spec 54992 283 54993
spec 54987 49740 54994
subst 54984 54972 54610 54995 54982
subst 54970 54972 54430 54983 54996
refl 54610
law 54998
subst 54969 54610 54430 54997 54999
refl 54431
law 55001
subst 54968 54430 54610 55000 55002
subst 54614 49740 54609 54966 55003
* 54463 1
* 9886 55005
* 54615 54977
= 55006 55007
* 9992 59
* 690 1
* 568 55010
= 55009 55011
all 55012
* 50603 59
* 49407 70
= 55014 55015
all 55016
all 55017
spec 354 168 3885
spec 55018 512 55019
spec 55013 54472 55020
spec 55008 54473 55021
subst 54608 54611 54431 55004 55022
refl 54494
law 55024
subst 54607 54494 54431 55023 55025
refl 54488
law 55027
subst 54606 54431 54494 55026 55028
subst 54493 54496 54479 54604 55029
+ 54485 1
= 54486 55031
refl 54484
law 55033
subst 55032 54429 54432 3885 55034
subst 54487 54488 54479 55030 55035
+ 54465 1
* 1581 55037
+ 54485 54582
= 55038 55039
* 54453 8
+ 54454 54588
= 55041 55042
all 55043
spec 74 49741 3885
spec 55044 54474 55045
spec 55040 1 55046
subst 54482 54484 54479 55036 55047
mp 54480 54481 55048
intro 55049
mp 54471 54476 55050
intro 55051
mp 54462 3885 55052
intro 55053
gen 55054
mp 54435 54451 55055
intro 55056
dne 55057
mp 54428 3885 55058
intro 55059
gen 55060
mp 54348 54419 55061
intro 55062
dne 55063
mp 54345 3885 55064
intro 55065
gen 55066
mp 378 3885 55067
intro 55068
dne 55069
intro 55070
intro 55071
intro 55072
intro 55073
gen 55074
gen 55075
gen 55076
gen 55077
mp 401 54335 55078
intro 55079
* 52430 69
= 55081 1
* 112 83
* 112 69
* 127 55084
= 55085 1
* 112 52765
* 146 148
= 1 55088
spec 54687 70 54688
refl 350
law 55091
subst 55089 350 55087 55090 55092
= 55085 52306
= 55084 1
* 17 148
= 1 55096
= 55096 1
= 55096 70
refl 52765
law 55100
subst 55099 70 53777 53897 55101
subst 55098 54278 54141 54299 55102
subst 55097 52765 54141 55103 55101
* 17 64
= 54657 1
* 1 69
= 54666 59
refl 55107
law 55109
subst 55108 69 52459 54046 55110
* 53777 5
spec 53889 5 53890
* 70 5
= 54678 53777
refl 55114
law 55116
subst 55115 70 53777 53897 55117
= 1 54678
spec 53872 5 53902
subst 55119 55114 55105 55120 55117
subst 55106 55114 55112 55118 55121
subst 55106 55112 55107 55113 55122
subst 55106 55107 54141 55111 55123
= 55084 238
refl 83
law 55126
subst 55125 59 64 53865 55127
subst 55095 55105 54141 55124 55128
subst 55095 54141 52765 55104 55129
refl 55083
law 55131
subst 55094 83 52765 55130 55132
subst 55086 55087 350 55093 55133
spec 53168 59 53171
subst 55082 55083 350 55134 55135
gen 55136
gen 55137
gen 55138
gen 55139
mp 355 55080 55140
intro 55141
spec 337 1 3885
mp 229 55143 3885
* 168 1
* 17 53774
s 55146
= 55145 55147
imp 55148 89
all 55149
imp 55150 89
s 59
* 6 55152
= 55153 341
spec 55149 55152 3885
s 64
* 193 55156
* 1 1
* 1 55158
s 55159
= 55157 55160
subst 6077 5 193 3885 6205
* 6 5
s 55163
* 10445 55164
= 55165 1
+ 55158 55159
+ 55158 55167
+ 55158 55168
+ 1 55169
+ 1 55170
+ 1 55171
+ 51 55172
+ 51 55173
* 193 193
* 193 55175
s 55176
* 6 6
* 6 55178
s 55179
= 1 55180
= 55180 1
+ 55173 51
+ 339 340
+ 339 55184
+ 339 55185
+ 5 55186
+ 5 55187
+ 5 55188
+ 51 55189
+ 55190 51
= 55191 1
+ 55172 51
+ 51 55193
+ 55189 51
+ 51 55195
= 55196 216
= 55195 1
+ 51 55171
+ 1 55199
spec 48833 55171 48835
+ 55171 51
+ 1 55202
+ 55188 51
+ 5 55204
= 55205 8
= 55204 1
+ 51 55170
+ 1 55208
spec 48833 55170 48835
+ 55170 51
+ 1 55211
+ 55187 51
+ 5 55213
= 55214 8
= 55213 1
+ 51 55169
+ 1 55217
spec 48833 55169 48835
+ 55169 51
+ 1 55220
+ 55186 51
+ 5 55222
= 55223 8
= 55222 1
+ 51 55168
+ 55158 55226
+ 339 216
+ 339 1
+ 51 55229
= 55228 55230
+ 53774 8
+ 53774 1
+ 5 55233
= 55232 55234
all 55235
spec 34 55158 3885
spec 55236 51 55237
spec 55231 55168 55238
+ 55168 51
+ 55158 55240
+ 55185 51
+ 339 55242
= 55243 55229
= 55242 1
+ 51 55167
+ 55158 55246
spec 55231 55167 55238
+ 55167 51
+ 55158 55249
+ 55184 51
+ 339 55251
= 55252 55229
= 55251 1
+ 51 55159
+ 55158 55255
spec 55231 55159 55238
+ 55159 51
+ 55158 55258
+ 340 51
+ 339 55260
= 55261 55229
+ 340 1
+ 1 340
= 55263 55264
spec 15 55159 3885
spec 55265 51 55266
refl 55259
law 55268
subst 55262 55258 55255 55267 55269
+ 55184 1
+ 339 55263
= 55271 55272
+ 53774 5
+ 55274 1
= 55275 55232
all 55276
spec 23 55158 3885
spec 55277 55159 55278
spec 55273 51 55279
subst 55254 55259 55256 55270 55280
subst 55254 55256 55246 55257 55281
refl 55250
law 55283
subst 55253 55249 55246 55282 55284
+ 55185 1
+ 339 55271
= 55286 55287
spec 55277 55167 55278
spec 55288 51 55289
subst 55245 55250 55247 55285 55290
subst 55245 55247 55226 55248 55291
refl 55241
law 55293
subst 55244 55240 55226 55292 55294
+ 55186 1
+ 339 55286
= 55296 55297
spec 55277 55168 55278
spec 55298 51 55299
subst 55225 55241 55227 55295 55300
subst 55225 55227 55217 55239 55301
refl 55221
law 55303
subst 55224 55220 55217 55302 55304
+ 55187 1
+ 5 55296
= 55306 55307
spec 22 55169 48845
spec 55308 51 55309
subst 55216 55221 55218 55305 55310
subst 55216 55218 55208 55219 55311
refl 55212
law 55313
subst 55215 55211 55208 55312 55314
+ 55188 1
+ 5 55306
= 55316 55317
spec 22 55170 48845
spec 55318 51 55319
subst 55207 55212 55209 55315 55320
subst 55207 55209 55199 55210 55321
refl 55203
law 55323
subst 55206 55202 55199 55322 55324
+ 55189 1
+ 5 55316
= 55326 55327
spec 22 55171 48845
spec 55328 51 55329
subst 55198 55203 55200 55325 55330
subst 55198 55200 55173 55201 55331
refl 55194
law 55333
subst 55197 55193 55173 55332 55334
+ 55190 1
+ 51 55326
= 55336 55337
spec 10461 55172 10462
spec 55338 51 55339
subst 55192 55194 55174 55335 55340
s 55173
= 1 55191
+ 55173 0
s 55344
+ 55190 0
s 55346
= 55347 193
add0 55173
law 55349
refl 55345
law 55351
subst 55348 55344 55173 55350 55352
addS 55173 0
law 55354
subst 55192 55345 55342 55353 55355
refl 55183
law 55357
subst 55343 55183 55342 55356 55358
= 55180 193
= 55179 1
+ 1 55158
+ 1 55362
+ 51 55363
* 216 55364
+ 5 339
+ 5 55366
+ 51 55367
* 10457 55368
= 55369 1
+ 1 55168
+ 55364 55371
+ 5 55185
+ 55368 55373
= 55374 1
+ 55363 55371
+ 51 55376
+ 55367 55373
+ 51 55378
= 55379 216
= 55378 1
+ 55362 55371
+ 1 55382
+ 55366 55373
+ 5 55384
= 55385 8
= 55384 1
+ 55158 55371
+ 1 55388
+ 339 55373
+ 5 55390
= 55391 8
+ 339 8
+ 5 55229
= 55393 55394
spec 55236 1 55237
spec 55395 55168 55396
refl 55389
law 55398
subst 55392 55388 55170 55397 55399
+ 55366 1
= 55401 55394
spec 22 55158 48845
spec 55402 55371 55403
subst 55387 55389 55171 55400 55404
refl 55383
law 55406
subst 55386 55382 55171 55405 55407
+ 55367 1
+ 5 55401
= 55409 55410
spec 22 55362 48845
spec 55411 55371 55412
subst 55381 55383 55172 55408 55413
refl 55377
law 55415
subst 55380 55376 55172 55414 55416
+ 55368 1
+ 51 55409
= 55418 55419
spec 10461 55363 10462
spec 55420 55371 55421
subst 55375 55377 55173 55417 55422
* 51 55364
* 1 55364
+ 55424 55425
* 51 55368
* 5 55368
+ 55427 55428
= 55429 1
+ 55364 55425
+ 55368 55428
= 55432 55418
= 55428 1
* 1 55363
+ 52 55435
* 5 55367
+ 51798 55437
= 55438 1
+ 1 55435
+ 5 55437
= 55441 8
= 55437 1
* 1 55362
+ 55158 55444
* 5 55366
+ 339 55446
= 55447 55229
* 5 8
+ 339 59
= 55449 55450
spec 73 1 51852
spec 55451 55158 55452
refl 55445
law 55454
subst 55448 55444 55167 55453 55455
spec 55451 55362 55452
subst 55443 55445 55168 55456 55457
refl 55440
law 55459
subst 55442 55435 55168 55458 55460
+ 1 55437
= 55438 55462
refl 55436
law 55464
subst 55463 52 1 51860 55465
subst 55439 55440 55371 55461 55466
spec 51867 55363 51868
subst 55434 55436 55371 55467 55468
refl 55431
law 55470
subst 55433 55425 55371 55469 55471
+ 1 55428
= 55429 55473
= 55427 1
* 51 55363
+ 53945 55476
* 51 55367
+ 53945 55478
= 55479 1
+ 51 55476
+ 51 55478
= 55482 216
= 55478 1
* 51 55362
+ 55 55485
* 51 55366
+ 22826 55487
= 55488 1
+ 1 55485
+ 5 55487
= 55491 8
= 55487 1
* 51 55158
+ 55 55494
* 51 339
+ 22826 55496
= 55497 1
+ 1 55494
+ 5 55496
= 55500 8
spec 56 55158 3885
refl 55499
law 55503
subst 55501 55494 55158 55502 55504
+ 1 55496
= 55497 55506
refl 55495
law 55508
subst 55507 55 1 52365 55509
subst 55498 55499 55362 55505 55510
spec 53265 1 53266
spec 53264 55158 55512
subst 55493 55495 55362 55511 55513
refl 55490
law 55515
subst 55492 55485 55362 55514 55516
+ 1 55487
= 55488 55518
refl 55486
law 55520
subst 55519 55 1 52365 55521
subst 55489 55490 55363 55517 55522
spec 53264 55362 55512
subst 55484 55486 55363 55523 55524
refl 55481
law 55526
subst 55483 55476 55363 55525 55527
+ 1 55478
= 55479 55529
refl 55477
law 55531
subst 55530 53945 51 53960 55532
subst 55480 55481 55364 55528 55533
spec 53967 55363 53968
subst 55475 55477 55364 55534 55535
refl 55426
law 55537
subst 55474 55424 55364 55536 55538
subst 55430 55431 55372 55472 55539
spec 51969 1 51970
spec 51968 55364 55541
subst 55370 55426 55372 55540 55542
subst 55370 55372 55173 55423 55543
* 216 55175
* 10457 55178
= 55546 51966
= 55178 1
* 216 216
* 10457 10457
= 55550 1
+ 216 55362
spec 10460 55362 10500
* 1 216
+ 53965 55554
* 51 10457
* 5 10457
+ 55556 55557
= 55558 1
+ 216 55554
+ 10457 55557
= 55561 10458
= 55557 1
+ 52 55158
+ 51798 339
+ 1 339
= 55565 55566
refl 55564
law 55568
subst 55567 52 1 51860 55569
spec 51867 1 51868
subst 55563 55564 55362 55570 55571
refl 55560
law 55573
subst 55562 55554 55362 55572 55574
+ 1 55557
= 55558 55576
= 55556 1
+ 53945 22826
= 55579 1
+ 51 55
+ 51 22826
= 55582 216
refl 55581
law 55584
subst 55583 55 1 52365 55585
+ 1 22826
= 55579 55587
refl 53966
law 55589
subst 55588 53945 51 53960 55590
subst 55580 55581 216 55586 55591
spec 53967 1 53968
subst 55578 53966 216 55592 55593
refl 55555
law 55595
subst 55577 53965 216 55594 55596
subst 55559 55560 55552 55575 55597
spec 51968 216 55541
subst 55551 55555 55552 55598 55599
subst 55551 55552 55364 55553 55600
* 216 193
* 10457 6
= 55603 51966
refl 55602
law 55605
subst 55604 193 216 10541 55606
* 1 6
= 55178 55608
refl 55175
law 55610
subst 55609 193 216 10541 55611
subst 55548 55602 55549 55607 55612
subst 55548 55549 55364 55601 55613
refl 55545
law 55615
subst 55547 55175 55364 55614 55616
* 1 55178
= 55179 55618
refl 55176
law 55620
subst 55619 193 216 10541 55621
subst 55361 55545 55365 55617 55622
subst 55361 55365 55173 55544 55623
refl 55177
law 55625
subst 55360 55176 55173 55624 55626
subst 55182 55342 55183 55359 55627
subst 55182 55183 55174 55341 55628
subst 55181 55177 55174 55629 55626
+ 51 55362
* 10450 55631
+ 51 55366
* 26406 55633
= 55634 1
+ 1 55371
+ 51 55636
+ 55631 55637
+ 5 55373
+ 51 55639
+ 55633 55640
= 55641 1
+ 55362 55637
+ 51 55643
+ 55366 55640
+ 51 55645
= 55646 216
= 55645 1
+ 55158 55637
+ 1 55649
+ 339 55640
+ 5 55651
= 55652 8
= 55651 1
+ 55158 55636
+ 51 55655
+ 339 55639
+ 51 55657
= 55658 216
= 55657 1
spec 55395 55371 55396
subst 55660 55389 55171 55400 55661
refl 55656
law 55663
subst 55659 55655 55171 55662 55664
spec 55231 55636 55238
subst 55654 55656 55199 55665 55666
refl 55650
law 55668
subst 55653 55649 55199 55667 55669
spec 55402 55637 55403
subst 55648 55650 55200 55670 55671
subst 55648 55200 55173 55201 55672
refl 55644
law 55674
subst 55647 55643 55173 55673 55675
+ 55633 1
+ 51 55401
= 55677 55678
spec 10461 55362 10462
spec 55679 55637 55680
subst 55642 55644 55174 55676 55681
* 51 55631
* 216 55631
+ 55683 55684
* 51 55633
* 10457 55633
+ 55686 55687
= 55688 1
+ 55631 55684
+ 55633 55687
= 55691 55677
= 55687 1
+ 1 55167
+ 55631 55694
+ 5 55184
+ 55633 55696
= 55697 1
+ 55362 55694
+ 51 55699
+ 55366 55696
+ 51 55701
= 55702 216
= 55701 1
+ 55158 55694
+ 1 55705
+ 339 55696
+ 5 55707
= 55708 8
spec 55395 55167 55396
refl 55706
law 55711
subst 55709 55705 55371 55710 55712
spec 55402 55694 55403
subst 55704 55706 55636 55713 55714
refl 55700
law 55716
subst 55703 55699 55636 55715 55717
spec 55679 55694 55680
subst 55698 55700 55637 55718 55719
* 1 55631
+ 55683 55721
* 5 55633
+ 55686 55723
= 55724 1
+ 55631 55721
+ 55633 55723
= 55727 55677
= 55723 1
+ 52 55444
+ 51798 55446
= 55731 1
+ 1 55444
+ 5 55446
= 55734 8
refl 55733
law 55736
subst 55735 55444 55167 55453 55737
+ 1 55446
= 55731 55739
refl 55730
law 55741
subst 55740 52 1 51860 55742
subst 55732 55733 55694 55738 55743
spec 51867 55362 51868
subst 55729 55730 55694 55744 55745
refl 55726
law 55747
subst 55728 55721 55694 55746 55748
+ 1 55723
= 55724 55750
= 55686 1
+ 53945 55485
+ 53945 55487
= 55754 1
+ 51 55485
+ 51 55487
= 55757 216
refl 55756
law 55759
subst 55758 55485 55362 55514 55760
= 55754 55518
refl 55753
law 55763
subst 55762 53945 51 53960 55764
subst 55755 55756 55631 55761 55765
spec 53967 55362 53968
subst 55752 55753 55631 55766 55767
refl 55722
law 55769
subst 55751 55683 55631 55768 55770
subst 55725 55726 55695 55749 55771
spec 51968 55631 55541
subst 55693 55722 55695 55772 55773
subst 55693 55695 55637 55720 55774
refl 55690
law 55776
subst 55692 55684 55637 55775 55777
+ 1 55687
= 55688 55779
refl 55685
law 55781
subst 55780 55683 55631 55768 55782
subst 55689 55690 55638 55778 55783
* 26406 1
+ 55 51966
= 55785 55786
spec 51969 216 51970
spec 55787 55631 55788
subst 55635 55685 55638 55784 55789
subst 55635 55638 55174 55682 55790
* 193 1
s 55792
* 10450 55793
* 26406 55164
= 55795 55785
= 55164 1
+ 55362 51
+ 55366 51
= 55799 1
+ 51 55158
+ 1 55801
spec 48833 55158 48835
+ 55158 51
+ 1 55804
+ 339 51
+ 5 55806
= 55807 8
= 55229 55566
spec 15 55158 3885
spec 55809 51 55810
refl 55805
law 55812
subst 55808 55804 55801 55811 55813
spec 55402 51 55403
subst 55800 55805 55802 55814 55815
subst 55800 55802 55631 55803 55816
s 55362
= 1 55799
+ 55362 0
s 55820
+ 55366 0
s 55822
= 55823 193
add0 55362
law 55825
refl 55821
law 55827
subst 55824 55820 55362 55826 55828
addS 55362 0
law 55830
subst 55800 55821 55818 55829 55831
refl 55798
law 55833
subst 55819 55798 55818 55832 55834
= 55164 193
= 55163 1
* 216 1
* 10457 5
= 55839 1
+ 55 55158
+ 22826 339
= 55842 55566
refl 55841
law 55844
subst 55843 55 1 52365 55845
spec 51968 1 55541
subst 55840 55841 55362 55846 55847
= 55163 64
refl 55792
law 55850
subst 55849 193 216 10541 55851
subst 55837 55838 55362 55848 55852
refl 55793
law 55854
subst 55836 55792 55362 55853 55855
subst 55797 55818 55798 55835 55856
subst 55797 55798 55631 55817 55857
refl 55794
law 55859
subst 55796 55793 55631 55858 55860
* 1 55164
= 55165 55862
* 10443 55793
refl 55864
law 55865
subst 55863 10443 10450 10546 55866
subst 55166 55794 55632 55861 55867
subst 55166 55632 55174 55791 55868
subst 55166 55174 55177 55630 55869
subst 55161 193 5 55162 55870
mp 55154 55155 55871
intro 55872
mp 55151 3885 55873
intro 55874
gen 55875
mp 196 55144 55876
intro 55877
dne 55878
intro 55879
gen 55880
mp 347 55142 55881
intro 55882
spec 198 1 3885
spec 19689 1 19690
mp 229 55885 3885
mp 10287 55886 22767
intro 55887
mp 192 55884 55888
intro 55889
gen 55890
mp 338 55883 55891
intro 55892
imp 316 89
all 55894
= 50410 17
imp 55896 89
all 55897
imp 55898 89
imp 55899 89
imp 616 55900
imp 55901 89
imp 55902 89
all 55903
imp 55904 89
* 193 5
spec 300 55906 3885
spec 55905 17 55907
imp 624 89
all 55909
imp 55910 89
spec 55909 1 3885
imp 50417 624
* 381 1
+ 55914 5
= 55915 512
imp 55916 89
all 55917
imp 55918 89
imp 55919 89
imp 2392 55920
imp 55921 89
imp 55922 2401
all 55923
= 309 519
imp 55925 89
all 55926
imp 55927 89
imp 55928 89
imp 307 55929
imp 55930 89
= 519 318
imp 55932 89
all 55933
imp 55934 89
imp 55935 89
imp 307 55936
imp 55937 89
imp 55931 55938
all 55939
all 55940
spec 329 112 3885
spec 55941 17 55942
spec 55924 5 55943
spec 55913 1 55944
mp 316 55945 3885
mp 325 55912 55946
intro 55947
mp 55911 3885 55948
intro 55949
gen 55950
mp 55895 55908 55951
intro 55952
dne 55953
gen 55954
gen 55955
gen 55956
mp 336 55893 55957
intro 55958
mp 315 3885 50544
intro 55960
dne 55961
mp 307 3885 55962
mp 313 3885 3885
intro 55964
intro 55965
mp 315 3885 55966
intro 55967
dne 55968
spec 464 1 3885
= 1 50557
subst 55971 309 127 3885 50567
subst 40994 309 318 50568 55972
mp 319 55970 55973
intro 55974
mp 466 3885 55975
intro 55976
gen 55977
mp 312 55969 55978
intro 55979
dne 55980
mp 322 55963 55981
intro 55982
intro 55983
gen 55984
gen 55985
gen 55986
gen 55987
mp 330 55959 55988
intro 55989
= 289 168
imp 55991 89
all 55992
imp 55993 89
imp 55994 89
imp 287 55995
imp 55996 89
imp 55997 89
all 55998
imp 55999 89
imp 299 56000
all 56001
= 7 168
imp 56003 89
all 56004
imp 56005 89
+ 55145 5
= 56007 0
imp 56008 89
all 56009
imp 56010 89
imp 56011 89
imp 56006 56012
imp 56013 89
imp 56014 89
all 56015
imp 56016 89
ind 299
+ 58 0
= 56019 0
imp 56020 89
all 56021
imp 56022 89
imp 56023 89
imp 220 56024
imp 56025 89
spec 56015 0 3885
mp 220 3885 24311
* 193 0
+ 56029 0
= 56030 0
spec 56021 0 3885
+ 22917 0
= 56033 1
mul0 193
law 56035
add0 56029
law 56037
subst 56034 56029 0 56036 56038
mp 56031 56032 56039
intro 56040
mp 56023 56028 56041
intro 56042
mp 56026 56027 56043
intro 56044
mp 56017 56018 56045
+ 571 5
= 56047 283
imp 56048 89
all 56049
imp 56050 89
imp 56051 89
imp 53446 56052
imp 56053 89
imp 56054 89
all 56055
imp 56056 89
mp 293 3885 3885
intro 56058
intro 56059
mp 295 3885 56060
intro 56061
dne 56062
+ 50606 5
= 56064 561
imp 56065 89
all 56066
imp 56067 89
imp 56068 89
imp 53537 56069
imp 56070 89
imp 56071 89
all 56072
imp 56073 89
= 6 283
imp 56075 89
+ 25840 1
= 56077 561
imp 56078 89
all 56079
imp 56080 89
+ 571 168
= 56082 283
imp 56083 89
all 56084
imp 56085 89
imp 56086 89
imp 56081 56087
imp 56088 89
spec 56072 6 3885
imp 20615 89
+ 25929 1
= 56092 5
imp 56093 89
all 56094
imp 56095 89
imp 56091 56096
imp 9066 56097
spec 210 6 3885
spec 56098 283 56099
mp 49904 56100 3885
mp 56076 56101 3885
mp 56081 3885 56102
+ 288 6
= 56104 168
spec 56084 1 3885
+ 568 168
= 56107 1
s 289
s 50589
= 56110 193
refl 56109
law 56112
subst 56111 289 17 3885 56113
addS 288 5
law 56115
subst 56108 56109 168 56114 56116
mp 56105 56106 56117
intro 56118
mp 56086 56103 56119
intro 56120
mp 56089 56090 56121
intro 56122
mp 56074 3885 56123
intro 56124
+ 571 0
= 56126 283
imp 56127 89
all 56128
imp 56129 89
imp 56130 89
imp 51343 56131
imp 56132 89
spec 56072 0 3885
spec 220 112 3885
mp 51343 3885 56135
* 283 193
+ 56137 0
= 56138 168
spec 56128 193 3885
+ 51031 0
= 56141 1
+ 288 283
= 50875 1
+ 64 1
+ 64 168
= 56145 56146
= 1 561
refl 6
law 56149
subst 46286 6 283 3885 56150
refl 283
law 56152
subst 56148 283 6 56151 56153
+ 58 6
refl 56155
law 56156
subst 56147 6 283 56154 56157
subst 56144 56104 168 56117 56158
mulS 283 1
law 56160
add0 56137
law 56162
subst 56142 56137 56143 56161 56163
subst 56142 56143 168 56159 56164
mp 56139 56140 56165
intro 56166
mp 56130 56136 56167
intro 56168
mp 56133 56134 56169
intro 56170
mp 56074 3885 56171
intro 56172
mp 56076 56125 56173
intro 56174
dne 56175
mp 56074 3885 56176
intro 56177
gen 56178
mp 292 56063 56179
intro 56180
dne 56181
intro 56182
mp 295 3885 50764
intro 56184
dne 56185
mp 287 56183 56186
mp 56057 3885 56187
intro 56188
gen 56189
mp 298 3885 56190
intro 56191
dne 56192
intro 56193
gen 56194
mp 56002 56046 56195
gen 56196
mp 301 55990 56197
intro 56198
= 8 283
imp 56200 89
all 56201
imp 56202 89
imp 56203 268
imp 229 56204
all 56205
imp 56206 272
imp 56207 89
imp 56208 89
imp 229 56209
imp 56210 89
imp 56211 89
all 56212
imp 56213 89
imp 280 56214
all 56215
= 8 0
imp 56217 89
all 56218
imp 56219 89
imp 56220 268
imp 229 56221
all 56222
imp 56223 200
imp 56224 89
imp 56225 89
imp 229 56226
imp 56227 89
imp 56228 89
all 56229
imp 56230 89
ind 280
= 59 168
imp 56233 89
all 56234
imp 56235 89
imp 56220 56236
imp 229 56237
all 56238
imp 102 89
imp 56239 56240
imp 56241 89
imp 56242 89
imp 220 56243
imp 56244 89
spec 56229 193 3885
= 216 0
imp 56247 89
all 56248
imp 56249 89
spec 181 0 3885
spec 26385 1 26386
spec 26384 0 56252
mp 229 56253 3885
mp 56220 56254 3885
mp 56250 56251 56255
intro 56256
dne 56257
intro 56258
intro 56259
gen 56260
mp 56239 3885 56261
mp 102 56262 50392
intro 56263
mp 56242 56028 56264
intro 56265
mp 56245 56246 56266
intro 56267
mp 56231 56232 56268
= 8 561
imp 56270 89
all 56271
imp 56272 89
imp 56273 268
imp 229 56274
all 56275
imp 635 89
imp 56276 56277
imp 56278 89
imp 56279 89
imp 229 56280
imp 56281 89
imp 56282 89
all 56283
imp 56284 89
* 5 168
= 216 56286
imp 56287 89
all 56288
imp 56289 89
* 17 283
= 59 56291
imp 56292 89
all 56293
imp 56294 89
imp 56203 56295
imp 229 56296
all 56297
= 113 56286
imp 56299 89
all 56300
imp 56301 89
imp 56302 89
imp 56298 56303
imp 56304 89
imp 56305 89
imp 56290 56306
imp 56307 89
spec 56283 55608 3885
spec 236 1 3885
spec 235 6 56310
mp 229 56311 3885
mp 27482 56312 27484
mp 56290 3885 56313
imp 46286 89
= 70 112
imp 56316 89
all 56317
imp 56318 89
= 70 148
imp 56320 89
all 56321
imp 56322 89
imp 56319 56323
spec 249 1 3885
spec 248 5 56325
spec 56324 168 56326
imp 363 416
imp 229 56328
spec 56329 1 3885
mp 229 56330 3885
spec 251 17 20440
spec 209 168 51133
mp 56203 56333 3885
mp 56315 56334 3885
mp 287 56332 56335
mp 264 56331 56336
mp 268 56327 56337
mp 56295 3885 56338
intro 56339
= 64 56286
spec 56293 5 3885
= 53777 56291
subst 3553 1 168 3885 4756
* 1 283
= 288 56345
spec 66 168 3885
spec 56346 5 56347
subst 56343 168 1 56344 56348
mp 56341 56342 56349
intro 56350
mp 56295 3885 56351
intro 56352
mp 56315 56340 56353
intro 56354
dne 56355
intro 56356
intro 56357
gen 56358
mp 56298 3885 56359
= 8 56286
imp 56361 89
all 56362
imp 56363 89
spec 49689 1 49690
spec 51292 55608 56365
mp 121 56366 3885
spec 259 1 3885
spec 258 6 56368
mp 27482 56369 27484
mp 56364 56367 56370
mp 56302 56360 56371
intro 56372
mp 56305 56314 56373
intro 56374
mp 56308 56309 56375
intro 56376
intro 56377
mp 121 3885 3885
intro 56379
intro 56380
mp 273 3885 56381
intro 56382
dne 56383
mp 121 56378 56384
intro 56385
mp 271 3885 3885
intro 56387
intro 56388
mp 273 3885 56389
intro 56390
dne 56391
mp 271 56386 56392
intro 56393
mp 274 3885 3885
intro 56395
intro 56396
mp 276 3885 56397
intro 56398
dne 56399
mp 274 56394 56400
intro 56401
mp 276 3885 49865
intro 56403
dne 56404
mp 229 56402 56405
intro 56406
mp 277 56407 3885
mp 56285 3885 56408
intro 56409
gen 56410
mp 279 3885 56411
intro 56412
dne 56413
intro 56414
gen 56415
mp 56216 56269 56416
gen 56417
mp 282 56199 56418
intro 56419
+ 51801 1
= 56421 69
imp 56422 89
all 56423
imp 56424 89
= 25 51801
imp 56426 89
all 56427
imp 56428 89
= 113 52649
imp 56430 89
all 56431
imp 56432 89
+ 52649 1
= 56434 5
imp 56435 89
all 56436
imp 56437 89
imp 56438 121
imp 56433 56439
spec 51293 51798 51294
spec 56440 59 56441
= 5 51798
spec 51140 51798 51141
= 1 51801
refl 51798
law 56446
subst 56445 51798 5 51824 56447
mp 56443 56444 56448
mp 56429 56442 56449
= 56434 148
imp 56451 89
all 56452
imp 56453 89
imp 229 56454
imp 53468 56455
= 147 52660
imp 56457 89
all 56458
imp 56459 89
imp 108 56460
imp 51335 56461
all 56462
= 9058 112
imp 56464 89
all 56465
imp 56466 89
* 364 17
+ 56468 1
= 56469 148
imp 56470 89
all 56471
imp 56472 89
imp 108 56473
imp 56467 56474
all 56475
all 56476
spec 157 5 3885
spec 56477 5 56478
spec 56463 51 56479
spec 56456 1 56480
mp 49896 56481 49898
mp 229 56482 3885
mp 56425 56450 56483
intro 56484
gen 56485
gen 56486
mp 260 56420 56487
intro 56488
+ 54383 1
= 56490 10492
imp 56491 89
all 56492
imp 56493 89
= 52527 18
imp 56495 89
all 56496
imp 56497 89
imp 56498 51290
all 56499
spec 166 5 3885
spec 56500 1 56501
spec 164 51 56502
= 169 10492
imp 56504 89
all 56505
imp 56506 89
= 56490 168
imp 56508 89
all 56509
imp 56510 89
+ 52812 1
= 56512 283
imp 56513 89
all 56514
imp 56515 89
= 56512 5
imp 56517 89
all 56518
imp 56519 89
imp 9066 56520
imp 56516 56521
+ 51978 1
= 56523 17
imp 56524 89
all 56525
imp 56526 89
= 56523 5
imp 56528 89
all 56529
imp 56530 89
imp 108 56531
imp 56527 56532
all 56533
spec 125 10492 3885
spec 56534 6 56535
spec 56522 10490 56536
= 10492 6
imp 54385 56520
spec 110 10492 3885
spec 56539 6 56540
subst 46286 6 10457 54400 56150
subst 54385 10457 6 56542 54382
mp 56538 56541 56543
mp 56511 56537 56544
= 7 10492
imp 56546 89
all 56547
imp 56548 89
= 665 168
imp 56550 89
all 56551
imp 56552 89
imp 186 9066
imp 56553 56554
spec 9079 193 9080
spec 56555 10490 56556
mp 173 56557 3885
= 193 10490
spec 20443 10490 20444
subst 10523 10490 216 10496 10539
subst 10522 216 10490 56561 10541
mp 56559 56560 56562
mp 56549 56558 56563
mp 56507 56545 56564
mp 56494 56503 56565
intro 56566
gen 56567
gen 56568
mp 253 56489 56569
intro 56570
= 52306 348
imp 56572 89
all 56573
imp 56574 89
* 112 64
= 56576 69
spec 56573 64 3885
* 127 52459
= 56579 1
* 238 5
* 52660 17
= 56582 53777
refl 56581
law 56584
subst 56583 238 17 3885 56585
= 1 56582
spec 53169 1 53170
spec 52695 5 56588
subst 56587 56581 56576 56589 56585
subst 56580 56581 69 56586 56590
mp 56577 56578 56591
intro 56592
mp 56575 3885 56593
intro 56594
gen 56595
mp 241 3885 56596
intro 56597
dne 56598
intro 56599
gen 56600
gen 56601
gen 56602
mp 250 56571 56603
intro 56604
+ 53945 1
= 56606 69
imp 56607 89
all 56608
imp 56609 89
= 216 53945
imp 56611 89
all 56612
imp 56613 89
= 56606 5
imp 56615 89
all 56616
imp 56617 89
imp 56618 229
imp 56614 56619
spec 26385 53945 26386
spec 56620 59 56621
= 51 53945
imp 10271 229
spec 110 51 3885
spec 56624 53945 56625
= 1 53945
refl 53945
law 56628
subst 56627 53945 51 53960 56629
mp 56623 56626 56630
mp 56614 56622 56631
= 56606 148
imp 56633 89
all 56634
imp 56635 89
imp 229 56636
imp 493 56637
= 51355 52660
imp 56639 89
all 56640
imp 56641 89
imp 108 56642
imp 359 56643
all 56644
spec 51370 5 51371
spec 56645 51 56646
spec 56638 1 56647
mp 225 56648 3885
mp 229 56649 3885
mp 56610 56632 56650
intro 56651
intro 56652
gen 56653
gen 56654
mp 237 56605 56655
intro 56656
spec 26393 1 26394
mp 97 56658 22495
gen 56659
mp 221 56657 56660
intro 56661
spec 9079 1 9080
spec 9454 5 56663
spec 40899 1 40900
mp 108 56665 3885
mp 187 56666 3885
mp 186 56664 56667
mp 204 56668 3885
mp 40223 40224 56669
intro 56670
dne 56671
intro 56672
intro 56673
gen 56674
gen 56675
mp 215 56662 56676
intro 56677
mp 192 55884 3885
spec 718 1 3885
= 40023 1
= 1 133
refl 135
law 56683
subst 56682 135 17 3885 56684
subst 10724 17 135 56685 10726
= 40023 128
+ 51 49696
+ 112 193
+ 127 6
= 1 56690
= 56690 1
+ 112 216
+ 127 10457
= 56694 1
+ 51 113
+ 51 49325
= 56697 216
spec 52199 1 52200
refl 56696
law 56700
subst 56698 113 49696 56699 56701
+ 127 216
+ 51 128
= 56703 56704
spec 52211 51 52212
spec 56705 1 56706
subst 56695 56696 56688 56702 56707
= 56690 128
refl 56689
law 56710
subst 56709 193 216 10541 56711
subst 56692 56693 56688 56708 56712
subst 56691 56689 56688 56713 56711
+ 52604 1
+ 51947 5
= 56716 1
+ 51947 1
= 56718 56704
spec 10461 112 10462
spec 56719 1 56720
subst 56717 56696 56688 56702 56721
= 40023 13
refl 665
law 56724
subst 56723 283 52604 52830 56725
subst 56681 56715 56688 56722 56726
subst 56681 56688 56689 56714 56727
subst 56687 193 5 55162 56728
subst 56681 135 17 56686 56729
mp 2110 56680 56730
intro 56731
mp 720 3885 56732
intro 56733
gen 56734
mp 196 56679 56735
intro 56736
dne 56737
mp 2113 3885 56738
intro 56739
= 112 113
= 1 52816
refl 54386
law 56743
subst 56742 54386 17 54779 56744
subst 56741 0 1 22767 56745
subst 10308 25 5 3885 56746
mp 37 3885 56747
intro 56748
dne 56749
mp 2113 3885 56750
intro 56751
mp 192 56740 56752
intro 56753
dne 56754
mp 2113 3885 56755
intro 56756
gen 56757
mp 107 3885 56758
intro 56759
dne 56760
intro 56761
intro 56762
gen 56763
gen 56764
mp 211 56678 56765
intro 56766
= 8 168
imp 56768 89
all 56769
imp 56770 89
imp 2100 56771
all 56772
imp 206 56773
all 56774
imp 97 89
imp 56776 56220
all 56777
ind 206
mp 97 3885 22495
intro 56780
dne 56781
intro 56782
gen 56783
mp 56778 56779 56784
= 25 283
imp 56786 89
all 56787
imp 56788 89
spec 175 1 3885
spec 174 17 56790
imp 56277 363
spec 56792 1 3885
= 562 6
imp 56794 89
all 56795
imp 56796 89
imp 635 56797
spec 175 17 3885
spec 56798 1 56799
mp 121 56800 3885
subst 9076 193 5 55162 56801
mp 2113 3885 56802
intro 56803
mp 272 56793 56804
mp 264 56791 56805
subst 56273 193 5 55162 56806
mp 56789 3885 56807
intro 56808
gen 56809
mp 196 56679 56810
intro 56811
dne 56812
mp 56771 3885 56813
intro 56814
spec 97 6 3885
subst 56203 0 1 22767 56816
mp 56771 3885 56817
intro 56818
mp 192 56815 56819
intro 56820
dne 56821
intro 56822
gen 56823
intro 56824
gen 56825
mp 56775 56785 56826
mp 207 56767 56827
intro 56828
imp 27281 89
= 6 193
imp 56831 89
all 56832
imp 56833 89
imp 56830 56834
imp 198 56835
all 56836
imp 10927 89
imp 10940 89
all 56839
imp 56840 89
imp 56838 56841
ind 198
dne 12360
intro 56844
mp 56842 56843 56845
spec 56832 1 3885
mp 27276 56847 27452
intro 56848
intro 56849
intro 56850
gen 56851
mp 56837 56846 56852
mp 199 56829 56853
intro 56854
mp 186 56664 3885
spec 110 1 3885
spec 109 5 56857
subst 6077 5 1 3885 6205
mp 3553 56858 56859
mp 204 56856 56860
mp 40223 40224 56861
intro 56862
intro 56863
gen 56864
gen 56865
mp 190 56855 56866
intro 56867
nz 1
law 56869
+ 5 193
= 56871 10527
+ 1 6
= 56873 10525
= 6 0
imp 56874 56875
+ 1 168
= 56877 13
= 168 5
imp 56878 56879
all 56880
spec 46 193 3885
spec 56881 0 56882
spec 56876 5 56883
+ 17 6
= 56885 1
= 1 54386
refl 10527
law 56888
subst 56887 10527 5 54390 56889
subst 54367 5 10527 56890 3885
+ 17 10457
= 56892 1
spec 40698 1 40704
subst 56893 10459 54364 54375 56894
= 56885 25
refl 56871
law 56897
subst 56896 193 216 10541 56898
subst 56886 48832 54364 56895 56899
subst 56886 54364 7 54405 56900
subst 56886 7 10527 56891 56901
mp 56872 56884 56902
mp 27281 56870 56903
mp 89 3885 56904
intro 56905
gen 56906
mp 179 3885 56907
intro 56908
dne 56909
intro 56910
gen 56911
mp 182 56868 56912
intro 56913
spec 56551 1 3885
= 40017 193
= 1 135
refl 25
law 56918
subst 56917 25 5 3885 56919
subst 6077 5 25 56920 6205
+ 51 42
= 1 2104
= 2104 1
+ 42 51
+ 5 112
+ 56926 51
= 56927 1
+ 1 54368
spec 48833 17 48835
+ 1 54383
+ 5 52812
= 56932 8
refl 56931
law 56934
subst 56933 54383 54368 54774 56935
+ 56926 1
= 56937 40700
spec 22 17 48845
spec 56938 51 56939
subst 56928 56931 56929 56936 56940
subst 56928 56929 56922 56930 56941
s 42
= 1 56927
+ 42 0
s 56945
+ 56926 0
s 56947
= 56948 193
add0 42
law 56950
refl 56946
law 56952
subst 56949 56945 42 56951 56953
addS 42 0
law 56955
subst 56928 56946 56943 56954 56956
refl 56925
law 56958
subst 56944 56925 56943 56957 56959
= 2104 193
spec 49697 1 49698
refl 40078
law 56963
subst 56961 25 42 56962 56964
subst 56924 56943 56925 56960 56965
subst 56924 56925 56922 56942 56966
subst 56923 40078 56922 56967 56964
+ 52604 5
= 56969 1
+ 51 135
= 56971 216
refl 40697
law 56973
subst 56972 25 42 56962 56974
= 56715 56696
spec 10461 17 10462
spec 56976 1 56977
subst 56970 40697 56922 56975 56978
= 40017 13
refl 169
law 56981
subst 56980 168 54368 54789 56982
subst 40083 54376 56922 56979 56983
subst 40083 56922 40078 56968 56984
subst 56916 25 5 56921 56985
mp 170 56915 56986
intro 56987
mp 56553 3885 56988
intro 56989
gen 56990
mp 107 3885 56991
intro 56992
dne 56993
intro 56994
gen 56995
gen 56996
mp 176 56914 56997
intro 56998
spec 130 1 3885
+ 113 5
= 57001 18
= 52527 113
= 49325 112
imp 57003 57004
= 49377 8
= 40821 5
imp 57006 57007
all 57008
spec 40 113 3885
spec 57009 17 57010
spec 57005 5 57011
+ 49325 17
= 57013 1
+ 1 56926
+ 133 5
= 1 57016
= 57016 1
+ 17 127
+ 57019 5
= 57020 1
+ 5 49696
spec 32 112 52068
+ 17 49325
= 57024 25
refl 40700
law 57026
subst 57025 113 49696 56699 57027
+ 57019 1
+ 17 128
= 57029 57030
spec 40722 112 40723
spec 57031 1 57032
subst 57021 40700 57022 57028 57033
subst 57021 57022 57015 57023 57034
= 57016 13
spec 52199 5 52200
refl 159
law 57038
subst 57036 135 56926 57037 57039
subst 57018 56937 57015 57035 57040
subst 57017 159 57015 57041 57039
+ 49696 5
+ 5 127
+ 57044 17
= 57045 1
+ 1 135
+ 5 133
= 57048 8
refl 57047
law 57050
subst 57049 135 56926 57037 57051
+ 57044 1
= 57053 52220
spec 22 112 48845
spec 57054 5 57055
subst 57046 57047 57015 57052 57056
= 57013 42
refl 57001
law 57059
subst 57058 113 49696 56699 57060
subst 57014 57043 57015 57057 57061
subst 57014 57015 159 57042 57062
subst 57014 159 18 3885 57063
mp 57002 57012 57064
mp 114 57000 57065
intro 57066
mp 132 3885 57067
intro 57068
gen 57069
mp 162 3885 57070
intro 57071
dne 57072
intro 57073
gen 57074
gen 57075
gen 57076
mp 167 56999 57077
intro 57078
* 364 112
+ 57080 1
= 57081 146
imp 57082 89
all 57083
imp 57084 89
* 512 127
+ 57086 1
= 57087 57080
imp 57088 89
all 57089
imp 57090 89
+ 52435 52306
+ 57080 57092
= 57093 146
spec 57089 57092 3885
+ 52460 64
+ 57086 57096
= 57097 52953
= 1 28164
refl 475
law 57100
subst 57099 475 127 3885 57101
subst 23100 127 475 57102 50560
* 28164 5
+ 52460 57104
+ 57086 57105
* 28164 1
= 57106 57107
= 1 49325
refl 113
law 57110
subst 57109 113 17 3885 57111
subst 10724 17 113 57112 10726
= 57106 1
+ 52435 52575
+ 51633 57115
+ 64 57116
* 475 113
* 28164 49325
= 1 57119
= 57119 1
+ 5 364
* 57122 49696
+ 17 512
* 57124 57044
= 57125 1
+ 64 52435
+ 51633 52575
+ 57127 57128
+ 52459 52460
* 127 512
+ 51652 57131
+ 57130 57132
= 57133 1
+ 52435 57128
+ 64 57135
+ 52460 57132
+ 52459 57137
= 57138 52478
+ 52460 51679
+ 51652 53809
= 57140 57141
spec 54833 51633 54834
spec 57142 52575 57143
refl 57136
law 57145
subst 57139 57135 57116 57144 57146
+ 57130 1
+ 52459 53809
= 57148 57149
spec 52595 52435 52596
spec 57150 57128 57151
subst 57134 57136 57117 57147 57152
* 5 49696
* 364 49696
+ 57154 57155
* 17 57044
* 512 57044
+ 57157 57158
= 57159 1
+ 57127 57155
+ 57130 57158
= 57162 57148
= 57158 1
+ 51963 57080
+ 52279 57086
= 57166 1
+ 51633 57080
+ 51652 57086
= 57169 51679
spec 52286 112 52287
refl 57168
law 57172
subst 57170 57080 52575 57171 57173
+ 1 57086
= 57166 57175
refl 57165
law 57177
subst 57176 51963 51633 52288 57178
subst 57167 57168 57128 57174 57179
* 512 8
+ 52279 52285
= 57181 57182
* 519 8
* 519 5
+ 57185 54977
= 57184 57186
all 57187
spec 74 364 3885
spec 57188 1 57189
spec 57183 112 57190
subst 57164 57165 57128 57180 57191
refl 57161
law 57193
subst 57163 57155 57128 57192 57194
+ 1 57158
= 57159 57196
= 57157 1
+ 59 52435
+ 69 52460
= 57200 54653
refl 57199
law 57202
subst 57201 59 64 53865 57203
spec 51815 1 51816
spec 72 112 57205
subst 57198 57199 57127 57204 57206
refl 57156
law 57208
subst 57197 57154 57127 57207 57209
subst 57160 57161 57129 57195 57210
* 57124 1
+ 70 52285
= 57212 57213
* 135 1
+ 238 59
= 57215 57216
all 57217
spec 80 5 3885
spec 57218 364 57219
spec 57214 49696 57220
subst 57126 57156 57129 57211 57221
subst 57126 57129 57117 57153 57222
* 57122 113
* 57124 49325
= 57225 57212
refl 57224
law 57227
subst 57226 113 49696 56699 57228
* 1 49325
= 57119 57230
spec 51909 5 51910
refl 57118
law 57233
subst 57231 475 57122 57232 57234
subst 57121 57224 57123 57229 57235
subst 57121 57123 57117 57223 57236
subst 57120 57118 57117 57237 57234
+ 51633 52435
+ 64 57239
+ 52575 57240
+ 51652 52460
+ 52459 57242
+ 57131 57243
= 57244 1
+ 52575 57239
+ 64 57246
+ 57131 57242
+ 52459 57248
= 57249 52478
= 57248 1
+ 52575 52435
+ 51633 57252
+ 57131 52460
+ 51652 57254
= 57255 51679
+ 57131 1
+ 1 57131
= 57257 57258
spec 15 52575 3885
spec 57259 52435 57260
refl 57253
law 57262
subst 57256 57252 57115 57261 57263
+ 57131 51679
+ 51652 57257
= 57265 57266
* 364 519
+ 57268 8
+ 57268 1
+ 5 57270
= 57269 57271
all 57272
spec 34 52575 3885
spec 57273 51633 57274
spec 57267 52435 57275
subst 57251 57253 57116 57264 57276
refl 57247
law 57278
subst 57250 57246 57116 57277 57279
+ 57131 52478
+ 52459 57257
= 57281 57282
spec 57273 64 57274
spec 57283 57239 57284
subst 57245 57247 57117 57280 57285
* 475 1
+ 52435 57287
+ 52575 57288
+ 57131 57105
= 57290 57257
= 57105 1
+ 64 51633
+ 52435 57293
+ 52459 51652
+ 52460 57295
= 57296 1
+ 52435 51633
+ 64 57298
+ 52460 51652
+ 52459 57300
= 57301 52478
spec 54654 51633 54655
refl 57299
law 57304
subst 57302 57298 57239 57303 57305
+ 52460 52478
= 57307 57149
spec 54833 64 54834
spec 57308 51633 57309
subst 57297 57299 57240 57306 57310
= 57105 53809
= 57104 1
* 57122 1
* 57124 5
= 57315 1
+ 59 51963
+ 69 52279
= 57318 1
+ 64 51963
+ 52459 52279
= 57321 52478
refl 57320
law 57323
subst 57322 51963 51633 52288 57324
= 57318 52292
refl 57317
law 57327
subst 57326 59 64 53865 57328
subst 57319 57320 57293 57325 57329
spec 57214 1 57220
subst 57316 57317 57293 57330 57331
= 57104 64
refl 57287
law 57334
subst 57333 475 57122 57232 57335
subst 57313 57314 57293 57332 57336
refl 57288
law 57338
subst 57312 57287 57293 57337 57339
subst 57292 57294 57240 57311 57340
refl 57289
law 57342
subst 57291 57288 57240 57341 57343
+ 1 57105
= 57106 57345
+ 57080 57288
refl 57347
law 57348
subst 57346 57080 52575 57171 57349
subst 57114 57289 57241 57344 57350
subst 57114 57241 57117 57286 57351
subst 57114 57117 57118 57238 57352
subst 57108 113 17 57113 57353
subst 57098 475 127 57103 57354
mp 57094 57095 57355
intro 57356
mp 57091 3885 57357
intro 57358
gen 57359
mp 116 3885 57360
intro 57361
dne 57362
mp 57085 3885 57363
intro 57364
gen 57365
mp 131 3885 57366
intro 57367
dne 57368
intro 57369
intro 57370
gen 57371
gen 57372
gen 57373
gen 57374
mp 158 57079 57375
intro 57376
+ 49276 1
= 57378 133
imp 57379 89
all 57380
imp 57381 89
+ 49289 1
= 57383 49276
imp 57384 89
all 57385
imp 57386 89
+ 49276 8
= 57388 133
spec 57385 8 3885
+ 49289 18
= 57391 49696
+ 28164 1
= 57391 57393
= 57391 1
+ 112 364
+ 5 57396
+ 1 57397
+ 475 113
+ 28164 49325
= 1 57400
= 57400 1
+ 57122 49696
+ 57124 57044
= 57404 1
+ 1 57396
+ 5 57406
spec 32 57396 52068
+ 364 49696
+ 5 57409
+ 512 57044
+ 17 57411
= 57412 25
= 57411 1
+ 1 49276
+ 5 49289
= 57416 8
spec 51909 112 51910
refl 57415
law 57419
subst 57417 49276 57396 57418 57420
+ 512 8
+ 5 9098
= 57422 57423
+ 519 8
+ 5 34572
= 57425 57426
all 57427
spec 34 364 3885
spec 57428 1 57429
spec 57424 112 57430
subst 57414 57415 57406 57421 57431
refl 57410
law 57433
subst 57413 57409 57406 57432 57434
+ 57124 1
+ 17 9098
= 57436 57437
spec 40722 364 40723
spec 57438 49696 57439
subst 57405 57410 57407 57435 57440
subst 57405 57407 57398 57408 57441
+ 57122 113
+ 57124 49325
= 57444 57436
refl 57443
law 57446
subst 57445 113 49696 56699 57447
+ 1 49325
= 57400 57449
refl 57399
law 57451
subst 57450 475 57122 57232 57452
subst 57402 57443 57403 57448 57453
subst 57402 57403 57398 57442 57454
subst 57401 57399 57398 57455 57452
+ 57396 13
+ 127 512
+ 57458 51756
= 57459 1
+ 1 57122
+ 112 57461
+ 5 57124
+ 127 57463
= 57464 1
+ 112 57122
+ 1 57466
+ 127 57124
+ 5 57468
= 57469 8
+ 127 25
= 57471 57030
spec 52211 5 52212
spec 57472 364 57473
refl 57467
law 57475
subst 57470 57466 57397 57474 57476
spec 52221 57122 52222
subst 57465 57467 57398 57477 57478
+ 364 13
+ 112 57480
+ 512 51756
+ 127 57482
= 57483 128
= 57482 1
+ 1 475
+ 5 28164
= 57487 8
refl 57486
law 57489
subst 57488 475 57122 57232 57490
spec 57424 5 57430
subst 57485 57486 57461 57491 57492
refl 57481
law 57494
subst 57484 57480 57461 57493 57495
+ 57458 1
+ 127 9098
= 57497 57498
+ 475 1
= 57500 52208
all 57501
spec 23 112 3885
spec 57502 364 57503
spec 57499 13 57504
subst 57460 57481 57462 57496 57505
subst 57460 57462 57398 57479 57506
+ 57396 8
+ 57458 18
= 57509 57497
refl 57508
law 57511
subst 57510 8 13 52014 57512
+ 1 18
= 57391 57514
refl 57388
law 57516
subst 57515 49276 57396 57418 57517
subst 57395 57508 57457 57513 57518
subst 57395 57457 57398 57507 57519
subst 57395 57398 57399 57456 57520
subst 57394 113 17 57113 57521
subst 57392 475 127 57103 57522
mp 57389 57390 57523
intro 57524
mp 57387 3885 57525
intro 57526
gen 57527
mp 116 3885 57528
intro 57529
dne 57530
mp 57382 3885 57531
intro 57532
gen 57533
mp 131 3885 57534
intro 57535
dne 57536
intro 57537
intro 57538
gen 57539
gen 57540
gen 57541
gen 57542
mp 145 57377 57543
intro 57544
= 52219 17
spec 56465 8 3885
+ 364 18
= 57548 1
= 57548 13
= 1 40821
subst 57551 49325 112 3885 49516
subst 10856 112 49325 57552 46698
+ 1 57044
+ 40821 5
= 1 57555
= 57555 1
+ 49693 5
= 57558 1
+ 5 50591
spec 32 127 52068
+ 17 475
= 57562 25
spec 51979 1 51980
refl 52220
law 57565
subst 57563 128 50591 57564 57566
+ 49693 1
+ 17 9058
= 57568 57569
spec 40722 127 40723
spec 57570 1 57571
subst 57559 52220 57560 57567 57572
subst 57559 57560 57554 57561 57573
= 57555 13
spec 51979 5 51980
refl 52527
law 57577
subst 57575 49325 57044 57576 57578
subst 57557 57053 57554 57574 57579
subst 57556 52527 57554 57580 57578
+ 127 13
+ 364 51756
= 57583 1
+ 5 40821
= 57585 8
refl 57449
law 57587
subst 57586 49325 57044 57576 57588
all 57424
spec 34 127 3885
spec 57590 1 57591
spec 52210 5 57592
subst 57584 57449 57554 57589 57593
= 57548 9058
refl 52219
law 57596
subst 57595 8 13 52014 57597
subst 57549 57582 57554 57594 57598
subst 57549 57554 52527 57581 57599
subst 57550 49325 112 57553 57600
subst 57549 113 17 57113 57601
mp 57546 57547 57602
intro 57603
mp 56467 3885 57604
intro 57605
gen 57606
mp 116 3885 57607
intro 57608
dne 57609
mp 51290 3885 57610
intro 57611
gen 57612
mp 116 3885 57613
intro 57614
dne 57615
intro 57616
intro 57617
gen 57618
gen 57619
gen 57620
mp 126 57545 57621
intro 57622
= 10527 1
spec 106 0 3885
= 54386 1
subst 57626 5 1 3885 54390
mp 57624 57625 57627
intro 57628
intro 57629
gen 57630
gen 57631
mp 111 57623 57632
intro 57633
= 10490 193
spec 100 51 3885
subst 734 193 216 10541 27452
subst 10524 216 193 57637 10496
mp 57635 57636 57638
intro 57639
gen 57640
mp 103 57634 57641
intro 57642
spec 95 1 3885
spec 3 1 3885
mp 3 57644 57645
intro 57646
gen 57647
mp 98 57643 57648
intro 57649
= 10525 1
spec 90 0 3885
mp 57651 57652 10531
intro 57653
gen 57654
mp 93 57650 57655
intro 57656
* 69 193
* 5 193
* 17 57659
= 57658 57660
imp 84 57661
all 57662
* 59 0
* 1 0
* 5 57665
= 57664 57666
ind 84
* 69 0
= 57669 1
* 5 0
* 17 0
= 57672 70
= 1 57671
mul0 1
law 57675
refl 57665
law 57677
subst 57674 57665 0 57676 57678
refl 57671
law 57680
subst 57673 0 57665 57679 57681
= 1 57672
mul0 5
law 57684
subst 57683 57671 0 57685 57681
subst 10287 57671 57666 57682 57686
mul0 59
law 57688
subst 57670 0 57666 57687 57689
mp 57667 57668 57690
* 348 6
= 57692 1
+ 82 69
* 348 5
+ 57695 348
= 57696 1
+ 83 69
+ 55084 348
= 57699 1
+ 59 5
* 17 57701
+ 69 17
* 112 57703
= 57704 238
* 17 6
= 1 57706
mulS 5 1
law 57708
refl 57659
law 57710
subst 57707 57659 57701 57709 57711
refl 57702
law 57713
subst 57705 57701 57659 57712 57714
= 1 57704
+ 69 1
* 112 57717
+ 55084 238
= 57718 57719
spec 52663 59 52664
spec 57720 5 57721
subst 57716 57702 57698 57722 57714
subst 57700 57702 57660 57715 57723
= 57696 54170
refl 57694
law 57726
subst 57725 82 83 3885 57727
subst 57697 57698 57660 57724 57728
mulS 69 1
law 57730
subst 57693 57694 57660 57729 57731
intro 57732
gen 57733
mp 57663 57691 57734
gen 57735
gen 57736
mp 87 57657 57737
intro 57738
* 48905 5
= 57740 1
* 1 18
* 5 48905
= 57743 1
+ 53777 64
+ 52435 52459
= 57746 1
+ 70 64
+ 148 52459
+ 148 1
= 57749 57750
spec 66 1 3885
spec 65 5 57752
refl 57748
law 57754
subst 57751 64 59 57753 57755
+ 1 52459
= 57746 57757
spec 65 17 57752
refl 57745
law 57760
subst 57758 53777 70 57759 57761
subst 57747 57748 77 57756 57762
* 5 113
+ 52435 59
= 57764 57765
spec 73 17 51852
spec 57766 5 57767
subst 57744 57745 77 57763 57768
* 48905 1
* 1 48905
= 57770 57771
spec 66 18 3885
spec 57772 1 57773
subst 57741 57742 77 57769 57774
gen 57775
gen 57776
gen 57777
mp 81 57739 57778
intro 57779
* 17 56871
* 17 193
+ 69 57782
= 57781 57783
imp 72 57784
all 57785
* 5 10525
+ 59 57671
= 57787 57788
ind 72
* 17 10527
= 57791 1
= 69 1
+ 59 0
+ 69 0
= 57795 57717
refl 57794
law 57797
subst 57796 0 57671 57686 57798
= 1 57795
add0 59
law 57801
subst 57800 57794 59 57802 57798
subst 57793 57794 57788 57799 57803
= 57791 70
refl 57787
law 57806
subst 57805 10525 1 10531 57807
subst 57792 59 57788 57804 57808
mp 57789 57790 57809
* 112 56885
= 57811 1
* 17 9
s 18
* 112 57814
= 57815 1
+ 68 17
* 112 18
+ 57818 112
= 57819 1
+ 71 17
+ 348 148
+ 57822 112
= 57823 1
+ 70 17
+ 69 57825
+ 148 112
+ 348 57827
+ 348 1
= 57828 57829
* 112 6
= 1 57831
mulS 17 1
law 57833
refl 57782
law 57835
subst 57832 57782 57825 57834 57836
refl 57826
law 57838
subst 57830 57825 57782 57837 57839
+ 57822 1
+ 348 57750
= 57841 57842
+ 52430 5
+ 57844 1
+ 52430 8
= 57845 57846
all 57847
spec 23 69 3885
spec 57848 70 57849
spec 57843 17 57850
subst 57824 57826 57783 57840 57851
= 57819 49696
refl 57817
law 57854
subst 57853 68 71 3885 57855
subst 57820 57821 57783 57852 57856
mulS 17 8
law 57858
subst 57816 57817 57783 57857 57859
= 57811 238
addS 5 1
law 57862
refl 57781
law 57864
subst 57861 56871 9 57863 57865
subst 57812 57813 57783 57860 57866
intro 57867
gen 57868
mp 57786 57810 57869
gen 57870
gen 57871
mp 75 57780 57872
intro 57873
= 57659 55906
imp 65 57875
all 57876
= 57665 48
ind 65
= 57671 1
* 0 5
= 1 57881
spec 49 1 3885
refl 48
law 57884
subst 57882 48 0 57883 57885
subst 57880 0 48 57886 57676
mp 57878 57879 57887
= 57706 1
= 57703 1
+ 64 5
= 1 21970
spec 62 1 3885
spec 61 5 57893
refl 55906
law 57895
subst 57892 55906 57891 57894 57896
= 57703 42
refl 57701
law 57899
subst 57898 59 64 3885 57900
subst 57890 57891 55906 57897 57901
subst 57889 57701 55906 57902 57709
intro 57903
gen 57904
mp 57877 57888 57905
gen 57906
mp 67 57874 57907
intro 57908
* 6 193
+ 57659 193
= 57910 57911
imp 61 57912
all 57913
+ 57665 0
= 56029 57915
ind 61
= 22917 1
+ 57671 0
= 1 57919
add0 57665
law 57921
refl 57915
law 57923
subst 57920 57915 57665 57922 57924
subst 10287 57665 57915 57925 57679
subst 57918 0 57915 57926 56036
mp 57916 57917 57927
* 168 6
= 57929 1
+ 54618 168
= 57931 1
+ 60 6
+ 69 5
+ 57934 168
= 57935 1
+ 60 5
s 57937
+ 57934 17
s 57939
= 57940 1
+ 57701 1
s 57942
+ 57703 5
s 57944
= 57945 1
+ 57701 193
+ 57703 6
= 57948 56873
refl 57947
law 57950
subst 57949 57701 57659 57712 57951
= 1 57948
addS 57701 1
law 57954
subst 57953 57947 57943 57955 57951
subst 57946 57947 57911 57952 57956
= 57940 193
+ 57934 1
+ 57717 5
= 57959 57960
+ 445 1
+ 57829 5
= 57962 57963
all 57964
spec 29 59 3885
spec 57965 1 57966
spec 57961 5 57967
refl 57938
law 57969
subst 57958 57937 57942 57968 57970
subst 57941 57943 57911 57957 57971
addS 60 5
law 57973
subst 57936 57938 57911 57972 57974
= 57931 56877
subst 57976 58 60 3885 56157
subst 57932 57933 57911 57975 57977
mulS 6 1
law 57979
subst 57930 56155 57911 57978 57980
intro 57981
gen 57982
mp 57914 57928 57983
gen 57984
mp 63 57909 57985
intro 57986
* 51 193
= 57988 193
imp 56 57989
all 57990
* 51 0
= 57992 0
ind 56
mul0 51
law 57995
mp 57993 57994 57996
* 51 6
= 57998 1
+ 55 51
+ 22826 51
= 58001 1
+ 55 0
s 58003
+ 22826 0
s 58005
= 58006 1
s 55
= 22827 193
refl 58008
law 58010
subst 58009 55 1 3885 58011
= 58006 193
add0 55
law 58014
refl 58004
law 58016
subst 58013 58003 55 58015 58017
subst 58007 58008 193 58012 58018
addS 55 0
law 58020
subst 58002 58004 193 58019 58021
mulS 51 1
law 58023
subst 57999 58000 193 58022 58024
intro 58025
gen 58026
mp 57991 57997 58027
mp 57 57987 58028
intro 58029
= 51798 1
+ 57665 1
+ 57671 5
= 58033 1
= 58033 13
refl 58032
law 58036
subst 58035 57665 0 57676 58037
subst 58034 2 1 57645 58038
mulS 1 0
law 58040
subst 58031 58032 1 58039 58041
gen 58042
mp 54 58030 58043
intro 58044
* 0 193
= 58046 0
imp 49 58047
all 58048
* 0 0
= 58050 0
ind 49
mul0 0
law 58053
mp 58051 58052 58054
* 0 6
= 58056 1
+ 48 0
+ 57881 0
= 58059 1
add0 48
law 58061
subst 58060 48 0 3885 58062
mulS 0 1
law 58064
subst 58057 58058 0 58063 58065
intro 58066
gen 58067
mp 58049 58055 58068
mp 50 58045 58069
intro 58070
= 113 25
imp 58072 5719
= 128 8
= 127 5
imp 58074 58075
all 58076
spec 40 17 3885
spec 58077 5 58078
spec 58073 1 58079
= 135 1
= 56926 1
spec 14 5 10495
subst 58082 13 8 58083 3885
subst 58081 42 8 58084 56962
mp 36 58080 58085
intro 58086
gen 58087
gen 58088
gen 58089
mp 47 58071 58090
intro 58091
+ 17 193
= 58093 56871
imp 58094 37
imp 38 58095
all 58096
= 10527 10525
imp 58098 104
ind 38
subst 57626 10525 1 10531 3885
subst 4685 10527 1 58101 56890
intro 58102
mp 58099 58100 58103
= 40078 9
inj 25 8
law 58106
+ 112 6
= 58108 1
subst 58109 56871 9 57863 3885
= 1 58108
addS 17 1
law 58112
refl 58093
law 58114
subst 58111 58093 40078 58113 58115
subst 56924 58093 9 58110 58116
mp 58105 58107 58117
mp 36 3885 58118
intro 58119
intro 58120
gen 58121
mp 58097 58104 58122
gen 58123
gen 58124
mp 41 58092 58125
intro 58126
+ 112 18
= 58128 1
+ 48905 5
= 58130 1
+ 51756 1
+ 17 112
+ 58133 1
= 58134 52505
spec 40722 17 40723
spec 58135 1 58136
= 58130 13
spec 49697 5 49698
refl 19
law 58140
subst 58138 18 51756 58139 58141
subst 58131 58132 31 58137 58142
= 1 58130
+ 48905 1
= 58145 52504
spec 52529 5 52530
spec 58146 1 58147
subst 58144 19 20 58148 58141
subst 58129 19 31 58143 58149
gen 58150
gen 58151
gen 58152
mp 35 58127 58153
intro 58154
+ 17 13
+ 135 17
= 1 58157
spec 52529 1 52530
spec 40721 5 58159
refl 26
law 58161
subst 58158 26 58156 58160 58162
= 58128 113
refl 20
law 58165
subst 58164 8 13 52014 58166
subst 58129 58156 26 58163 58167
subst 58131 20 26 58168 58148
gen 58169
gen 58170
gen 58171
mp 30 58155 58172
intro 58173
+ 18 193
+ 17 56871
= 58175 58176
imp 21 58177
all 58178
+ 8 0
+ 5 10525
= 58180 58181
ind 21
+ 18 0
= 58184 1
= 18 25
= 1 10527
refl 10525
law 58188
subst 58187 10525 1 10531 58189
refl 8
law 58191
subst 58186 1 10525 58190 58192
add0 8
law 58194
subst 58185 8 58181 58193 58195
mp 58182 58183 58196
+ 48905 6
= 58198 1
s 19
s 58130
= 58201 1
s 20
s 58128
= 58204 1
+ 17 9
+ 112 57814
= 58207 113
= 1 56885
subst 58209 56871 9 57863 56898
refl 58206
law 58211
subst 58208 9 56871 58210 58212
= 1 58207
addS 17 8
law 58215
subst 58214 58206 58203 58216 58212
subst 58205 58206 58176 58213 58217
= 58201 193
refl 58200
law 58220
subst 58219 19 20 3885 58221
subst 58202 58203 58176 58218 58222
addS 18 1
law 58224
subst 58199 58200 58176 58223 58225
intro 58226
gen 58227
mp 58179 58197 58228
gen 58229
gen 58230
mp 24 58174 58231
intro 58232
= 56871 54359
imp 14 58234
all 58235
= 10525 2
ind 14
= 1 39181
refl 2
law 58240
subst 58239 2 1 57645 58241
subst 57624 1 2 58242 10531
mp 58237 58238 58243
= 57814 1
s 13
= 1 54362
spec 11 1 3885
spec 10 5 58248
subst 58247 54359 58246 58249 54410
= 57814 193
refl 9
law 58252
subst 58251 8 13 3885 58253
subst 58245 58246 54359 58250 58254
subst 56886 9 54359 58255 57863
intro 58256
gen 58257
mp 58236 58244 58258
gen 58259
mp 16 58233 58260
intro 58261
+ 6 193
s 56871
= 58263 58264
imp 10 58265
all 58266
+ 193 0
= 58268 10526
ind 10
+ 6 0
= 58271 1
subst 56831 1 10525 58190 27452
add0 193
law 58274
subst 58272 193 10526 58273 58275
mp 58269 58270 58276
+ 168 6
= 58278 1
s 7
s 54365
= 58281 1
s 9
s 57814
= 58284 193
refl 58283
law 58286
subst 58285 9 56871 58210 58287
= 58281 193
refl 58280
law 58290
subst 58289 7 9 3885 58291
subst 58282 58283 58264 58288 58292
addS 6 1
law 58294
subst 58279 58280 58264 58293 58295
intro 58296
gen 58297
mp 58267 58277 58298
gen 58299
mp 12 58262 58300
intro 58301
+ 0 193
= 58303 193
imp 3 58304
all 58305
+ 0 0
= 58307 0
ind 3
add0 0
law 58310
mp 58308 58309 58311
+ 0 6
= 58313 1
s 2
s 39181
= 58316 193
refl 58315
law 58318
subst 58317 2 1 3885 58319
addS 0 1
law 58321
subst 58314 58315 193 58320 58322
intro 58323
gen 58324
mp 58306 58312 58325
mp 4 58302 58326"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
