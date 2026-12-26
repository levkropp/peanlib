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
= 85 33
imp 86 10
all 87
imp 88 10
* 6 2
= 90 40
imp 91 10
all 92
imp 93 10
= 2 83
imp 95 10
= 2 33
imp 96 97
imp 94 98
all 99
imp 100 10
imp 89 101
imp 102 10
v n5
* 83 104
s 105
= 85 106
imp 107 10
all 108
imp 109 10
* 2 106
+ 111 83
= 26 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 110 117
imp 118 10
* 5 104
s 120
= 3 121
imp 122 10
all 123
imp 124 10
* 2 121
+ 126 0
= 26 127
imp 128 10
all 129
imp 130 10
imp 131 10
imp 125 132
imp 133 10
= 3 33
imp 135 10
all 136
imp 137 10
* 1 40
s 139
= 25 140
imp 141 10
all 142
imp 143 10
v n9
* 2 140
+ 146 14
= 145 147
imp 148 10
all 149
imp 150 10
imp 151 10
imp 144 152
imp 153 10
s 1
* 155 40
s 156
= 32 157
imp 158 10
all 159
imp 160 10
* 2 157
+ 162 6
= 145 163
imp 164 10
all 165
imp 166 10
imp 167 10
imp 161 168
imp 169 10
* 1 2
= 171 6
imp 172 10
all 173
imp 174 10
* 14 2
= 176 6
imp 177 10
all 178
imp 179 10
* 5 2
= 181 6
imp 182 10
all 183
imp 184 10
* 0 2
= 186 6
imp 187 10
all 188
imp 189 10
imp 190 180
imp 185 191
all 192
imp 193 10
imp 180 194
imp 195 10
imp 196 10
imp 175 197
imp 198 10
imp 170 199
imp 154 200
imp 138 201
all 202
all 203
all 204
+ 33 2
= 206 83
imp 207 10
all 208
imp 209 10
= 6 82
imp 210 211
= 0 82
imp 213 211
+ 83 2
= 215 4
imp 216 10
all 217
imp 218 10
* 83 6
s 220
= 85 221
imp 222 10
all 223
imp 224 10
* 2 221
+ 226 83
= 14 227
imp 228 10
all 229
imp 230 10
imp 231 10
imp 225 232
imp 233 10
= 25 33
imp 235 10
all 236
imp 237 10
v n12
* 6 239
s 240
+ 241 2
s 24
* 243 0
s 244
= 242 245
imp 246 10
all 247
imp 248 10
* 2 245
+ 250 240
= 4 251
imp 252 10
all 253
imp 254 10
imp 255 10
imp 249 256
imp 257 10
imp 64 258
imp 238 259
all 260
all 261
s 104
* 263 6
s 264
= 3 265
imp 266 10
all 267
imp 268 10
* 2 265
+ 270 0
= 14 271
imp 272 10
all 273
imp 274 10
imp 275 10
imp 269 276
imp 277 10
imp 278 10
imp 262 279
imp 280 10
imp 281 10
imp 234 282
imp 283 10
imp 284 10
all 285
imp 286 10
imp 287 10
all 288
imp 289 10
+ 6 2
= 291 104
imp 292 10
all 293
imp 294 10
+ 263 2
* 6 40
= 296 297
imp 298 10
all 299
imp 300 10
imp 301 10
imp 295 302
imp 303 10
imp 304 10
imp 290 305
imp 306 10
imp 307 10
all 308
imp 309 10
imp 219 310
imp 89 311
imp 312 10
imp 214 313
imp 314 10
imp 315 10
imp 212 316
imp 317 10
+ 40 2
= 319 83
imp 320 10
all 321
imp 322 10
imp 323 211
v n13
* 6 325
s 326
+ 327 2
= 328 245
imp 329 10
all 330
imp 331 10
+ 250 326
= 4 333
imp 334 10
all 335
imp 336 10
imp 337 10
imp 332 338
imp 339 10
imp 64 340
imp 238 341
all 342
all 343
imp 344 279
imp 345 10
imp 346 10
imp 234 347
imp 348 10
imp 349 10
all 350
imp 351 10
imp 352 10
all 353
imp 354 10
* 2 6
= 356 4
imp 357 10
imp 355 358
imp 359 10
imp 360 10
all 361
imp 362 10
= 85 40
imp 364 10
all 365
imp 366 10
imp 213 10
* 40 2
= 369 6
imp 370 10
all 371
imp 372 10
imp 373 10
imp 368 374
imp 367 375
imp 376 10
imp 363 377
imp 378 10
imp 379 10
imp 214 380
imp 381 10
imp 382 10
imp 324 383
imp 384 10
imp 385 10
all 386
imp 387 10
= 2 6
imp 388 389
imp 318 390
imp 205 391
imp 134 392
imp 119 393
imp 103 394
all 395
all 396
all 397
all 398
all 399
all 400
all 401
* 83 26
s 403
= 85 404
imp 405 10
all 406
imp 407 10
* 2 404
+ 409 83
= 33 410
imp 411 10
all 412
imp 413 10
imp 414 10
imp 408 415
imp 416 10
* 1 26
s 418
= 32 419
imp 420 10
all 421
imp 422 10
* 2 419
+ 424 6
= 33 425
imp 426 10
all 427
imp 428 10
imp 429 10
imp 423 430
imp 431 10
= 3 26
imp 433 10
all 434
imp 435 10
* 1 145
s 437
= 25 438
imp 439 10
all 440
imp 441 10
v n10
* 2 438
+ 444 14
= 443 445
imp 446 10
all 447
imp 448 10
imp 449 10
imp 442 450
imp 451 10
* 155 145
s 453
= 32 454
imp 455 10
all 456
imp 457 10
* 2 454
+ 459 6
= 443 460
imp 461 10
all 462
imp 463 10
imp 464 10
imp 458 465
imp 466 10
= 85 1
imp 468 10
all 469
imp 470 10
= 90 5
imp 472 10
all 473
imp 474 10
= 2 1
imp 96 476
imp 475 477
all 478
imp 479 10
imp 471 480
imp 481 10
= 296 83
imp 483 10
all 484
imp 485 10
imp 486 211
= 33 82
imp 488 211
= 85 263
imp 490 10
all 491
imp 492 10
= 215 40
imp 494 10
all 495
imp 496 10
s 443
* 6 498
s 499
+ 500 2
= 501 245
imp 502 10
all 503
imp 504 10
+ 250 499
= 4 506
imp 507 10
all 508
imp 509 10
imp 510 10
imp 505 511
imp 512 10
imp 64 513
imp 238 514
all 515
all 516
imp 517 279
imp 518 10
imp 519 10
imp 234 520
imp 521 10
imp 522 10
all 523
imp 524 10
imp 525 10
all 526
imp 527 10
= 291 145
imp 529 10
all 530
imp 531 10
s 145
+ 533 2
s 26
* 6 535
= 534 536
imp 537 10
all 538
imp 539 10
imp 540 10
imp 532 541
imp 542 10
imp 543 10
imp 528 544
imp 545 10
imp 546 10
all 547
imp 548 10
imp 497 549
imp 493 550
imp 551 10
imp 489 552
imp 553 10
imp 554 10
imp 487 555
imp 556 10
* 6 533
s 558
+ 559 2
= 560 245
imp 561 10
all 562
imp 563 10
+ 250 558
= 4 565
imp 566 10
all 567
imp 568 10
imp 569 10
imp 564 570
imp 571 10
imp 64 572
imp 30 573
all 574
all 575
imp 23 10
imp 576 577
imp 578 10
imp 579 10
imp 234 580
imp 581 10
imp 582 10
all 583
imp 584 10
imp 585 10
all 586
imp 587 10
= 14 186
imp 589 10
imp 588 590
imp 591 10
imp 592 10
imp 557 593
imp 594 10
imp 595 10
all 596
imp 597 10
imp 598 10
all 599
imp 600 10
imp 482 601
imp 482 10
imp 603 389
imp 604 10
imp 602 605
imp 606 10
imp 467 607
imp 452 608
imp 436 609
all 610
all 611
all 612
* 83 4
s 614
= 85 615
imp 616 10
all 617
imp 618 10
* 2 615
+ 620 83
= 104 621
imp 622 10
all 623
imp 624 10
imp 625 10
imp 619 626
imp 627 10
* 1 4
s 629
= 25 630
imp 631 10
all 632
imp 633 10
* 2 630
+ 635 14
= 104 636
imp 637 10
all 638
imp 639 10
imp 640 10
imp 634 641
imp 642 10
* 1 33
s 644
= 25 645
imp 646 10
all 647
imp 648 10
* 2 645
+ 650 14
= 40 651
imp 652 10
all 653
imp 654 10
imp 655 10
imp 649 656
imp 657 10
* 155 33
s 659
= 32 660
imp 661 10
all 662
imp 663 10
* 2 660
+ 665 6
= 40 666
imp 667 10
all 668
imp 669 10
imp 670 10
imp 664 671
imp 672 10
imp 673 199
imp 658 674
imp 436 675
all 676
all 677
all 678
= 6 2
imp 679 680
imp 643 681
imp 628 682
imp 613 683
imp 432 684
imp 417 685
all 686
all 687
all 688
all 689
all 690
all 691
all 692
imp 693 10
imp 402 694
imp 695 10
imp 696 10
imp 81 697
imp 698 10"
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
= 7 17
imp 246 89
all 247
imp 248 89
imp 215 249
all 250
all 251
s 142
+ 253 1
v n5
s 255
= 254 256
imp 257 89
all 258
imp 259 89
* 253 5
+ 261 127
= 262 255
* 253 1
+ 264 17
= 265 255
imp 266 219
imp 263 267
imp 260 268
all 269
all 270
all 271
all 272
all 273
all 274
s 127
= 184 276
imp 277 89
all 278
imp 279 89
* 276 1
+ 281 17
= 282 142
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
= 7 276
imp 290 89
all 291
imp 292 89
+ 281 5
= 294 142
imp 295 89
all 296
imp 297 89
imp 298 89
imp 293 299
imp 300 89
imp 301 119
imp 289 302
all 303
all 304
all 305
all 306
* 183 127
s 308
= 7 309
imp 310 89
all 311
imp 312 89
* 1 309
+ 314 5
= 142 315
imp 316 89
all 317
imp 318 89
imp 319 89
imp 313 320
imp 321 89
* 309 1
+ 323 5
= 324 142
imp 325 89
all 326
imp 327 89
imp 328 89
imp 313 329
imp 330 89
imp 322 331
all 332
all 333
all 334
all 335
* 276 142
s 337
= 184 338
imp 339 89
all 340
imp 341 89
* 1 338
+ 343 17
= 255 344
imp 345 89
all 346
imp 347 89
imp 348 89
imp 342 349
imp 350 89
= 7 338
imp 352 89
all 353
imp 354 89
+ 343 5
= 255 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 355 361
imp 362 89
imp 363 119
imp 351 364
all 365
all 366
all 367
all 368
all 369
+ 51 1
= 371 6
imp 372 89
all 373
imp 374 89
all 375
s 51
+ 377 1
* 51 5
s 379
= 378 380
imp 381 89
all 382
imp 383 89
* 1 380
+ 385 51
= 17 386
imp 387 89
all 388
imp 389 89
imp 390 89
imp 384 391
imp 392 89
= 184 0
imp 394 89
all 395
imp 396 89
* 5 255
s 398
+ 399 1
s 183
* 401 127
s 402
= 400 403
imp 404 89
all 405
imp 406 89
* 1 403
+ 408 398
= 142 409
imp 410 89
all 411
imp 412 89
imp 413 89
imp 407 414
imp 415 89
imp 322 416
imp 397 417
all 418
all 419
imp 393 89
imp 420 421
imp 422 89
imp 423 89
imp 393 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 429 89
all 430
imp 431 89
all 432
= 371 17
imp 434 89
all 435
imp 436 89
= 371 5
imp 438 89
all 439
imp 440 89
= 371 69
imp 442 89
all 443
imp 444 89
imp 441 445
imp 437 446
all 447
all 448
* 127 1
= 450 17
imp 451 89
all 452
imp 453 89
= 450 69
imp 455 89
all 456
imp 457 89
imp 454 458
all 459
all 460
all 461
imp 188 123
all 463
all 464
= 25 69
imp 466 89
all 467
imp 468 89
imp 441 469
all 470
all 471
= 8 127
imp 473 89
all 474
imp 475 89
= 59 17
imp 477 89
all 478
imp 479 89
imp 476 480
imp 441 481
all 482
imp 136 89
imp 483 484
imp 485 89
imp 486 89
imp 441 487
imp 488 89
imp 489 89
all 490
imp 491 89
all 492
all 493
= 294 17
imp 495 89
all 496
imp 497 89
imp 498 89
imp 293 499
imp 500 89
imp 501 89
all 502
imp 503 89
all 504
all 505
imp 331 322
all 507
all 508
all 509
all 510
imp 322 89
all 512
imp 513 89
all 514
all 515
all 516
imp 441 212
all 518
* 5 5
* 5 520
s 521
= 58 522
imp 523 89
all 524
imp 525 89
imp 441 526
all 527
* 127 17
* 529 59
* 163 70
= 530 531
all 532
all 533
all 534
all 535
= 371 142
imp 537 89
all 538
imp 539 89
= 8 142
imp 541 89
all 542
imp 543 89
= 59 255
imp 545 89
all 546
imp 547 89
imp 544 548
imp 441 549
all 550
= 25 127
imp 552 89
all 553
imp 554 89
* 183 255
s 556
* 557 5
* 276 255
s 559
* 560 1
s 561
= 558 562
imp 563 89
all 564
imp 565 89
imp 566 89
all 567
imp 568 89
imp 249 569
imp 555 570
imp 551 571
imp 540 572
all 573
all 574
all 575
all 576
s 70
* 5 578
+ 579 1
* 17 580
s 581
s 69
* 583 578
= 582 584
all 585
all 586
all 587
= 59 127
imp 589 89
all 590
imp 591 89
imp 219 592
imp 441 593
all 594
= 7 127
imp 596 89
all 597
imp 598 89
* 6 142
s 600
* 601 1
* 338 17
s 603
= 602 604
imp 605 89
all 606
imp 607 89
imp 599 608
all 609
imp 610 89
all 611
imp 612 89
imp 595 613
imp 437 614
all 615
all 616
s 281
+ 529 5
* 618 619
+ 17 620
* 1 619
+ 622 17
* 623 276
+ 624 5
= 621 625
all 626
all 627
all 628
all 629
* 338 1
= 631 5
imp 632 89
all 633
imp 634 89
+ 255 5
= 636 344
imp 637 89
all 638
imp 639 89
imp 640 89
imp 342 641
imp 642 89
imp 635 643
imp 351 644
all 645
all 646
all 647
all 648
all 649
= 371 127
imp 651 89
all 652
imp 653 89
= 59 142
imp 655 89
all 656
imp 657 89
imp 476 658
imp 441 659
all 660
= 5 344
imp 662 89
all 663
imp 664 89
imp 665 89
imp 342 666
imp 667 89
= 184 255
imp 669 89
all 670
imp 671 89
v n6
* 183 673
s 674
= 7 675
imp 676 89
all 677
imp 678 89
v n7
* 1 675
+ 681 5
= 680 682
imp 683 89
all 684
imp 685 89
imp 686 89
imp 679 687
imp 688 89
= 127 682
imp 690 89
all 691
imp 692 89
imp 693 89
imp 679 694
imp 695 89
imp 689 696
imp 672 697
all 698
all 699
imp 700 89
imp 668 701
imp 702 89
imp 703 89
all 704
imp 705 89
imp 476 706
imp 661 707
imp 654 708
all 709
all 710
all 711
all 712
imp 322 544
all 714
all 715
all 716
all 717
= 143 5
imp 719 89
all 720
imp 721 89
* 183 142
s 723
= 7 724
imp 725 89
all 726
imp 727 89
* 1 724
+ 729 5
= 127 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
imp 689 737
imp 672 738
all 739
all 740
imp 741 89
all 742
imp 743 89
imp 722 744
imp 483 745
imp 441 746
all 747
all 748
all 749
all 750
+ 276 1
s 261
= 752 753
imp 754 89
all 755
imp 756 89
* 1 753
+ 758 127
= 17 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 757 764
imp 765 89
= 184 673
imp 767 89
all 768
imp 769 89
* 183 680
s 771
= 7 772
imp 773 89
all 774
imp 775 89
v n8
* 1 772
+ 778 5
= 777 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 776 784
imp 785 89
imp 786 322
imp 770 787
all 788
all 789
imp 790 89
imp 766 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
all 799
all 800
all 801
all 802
* 183 777
s 804
= 7 805
imp 806 89
all 807
imp 808 89
v n9
* 1 805
+ 811 5
= 810 812
imp 813 89
all 814
imp 815 89
imp 816 89
imp 809 817
imp 818 89
imp 819 689
imp 672 820
all 821
all 822
= 184 127
imp 824 89
all 825
imp 826 89
= 255 730
imp 828 89
all 829
imp 830 89
imp 831 89
imp 728 832
imp 833 89
imp 834 689
imp 827 835
imp 823 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
* 5 680
s 845
+ 846 1
= 847 403
imp 848 89
all 849
imp 850 89
+ 408 845
= 142 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 851 857
imp 858 89
imp 322 859
imp 770 860
all 861
all 862
imp 766 89
imp 863 864
imp 865 89
imp 866 89
imp 393 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
s 673
= 184 876
imp 877 89
all 878
imp 879 89
imp 880 860
all 881
all 882
* 127 255
s 884
+ 885 1
s 253
* 887 5
s 888
= 886 889
imp 890 89
all 891
imp 892 89
* 1 889
+ 894 884
= 17 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 893 900
imp 901 89
imp 902 89
imp 883 903
imp 904 89
imp 905 89
imp 393 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 875 914
all 915
all 916
all 917
imp 875 89
all 919
imp 920 89
all 921
all 922
= 70 5
imp 924 89
all 925
imp 926 89
= 450 5
imp 928 89
all 929
imp 930 89
imp 927 931
imp 454 932
all 933
all 934
all 935
* 5 673
s 937
+ 938 1
= 939 403
imp 940 89
all 941
imp 942 89
+ 408 937
= 142 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 943 949
imp 950 89
imp 322 951
imp 397 952
all 953
all 954
= 752 380
imp 956 89
all 957
imp 958 89
+ 385 127
= 17 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 959 965
imp 966 89
imp 967 89
imp 955 968
imp 969 89
imp 970 89
imp 393 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
= 1 51
imp 979 980
all 981
all 982
= 752 889
imp 984 89
all 985
imp 986 89
+ 894 127
= 17 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 987 993
imp 994 89
imp 995 89
imp 883 996
imp 997 89
imp 998 89
imp 393 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
= 184 680
imp 1008 89
all 1009
imp 1010 89
* 5 777
s 1012
+ 1013 1
= 1014 403
imp 1015 89
all 1016
imp 1017 89
+ 408 1012
= 142 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
imp 1018 1024
imp 1025 89
imp 322 1026
imp 1011 1027
all 1028
all 1029
* 256 5
s 1031
= 752 1032
imp 1033 89
all 1034
imp 1035 89
* 1 1032
+ 1037 127
= 17 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 1036 1043
imp 1044 89
imp 1045 89
imp 1030 1046
imp 1047 89
imp 1048 89
imp 393 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
* 1 127
= 5 1058
imp 1059 89
imp 1057 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 1007 1065
all 1066
all 1067
all 1068
= 254 1032
imp 1070 89
all 1071
imp 1072 89
+ 1037 142
= 17 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1073 1079
imp 1080 89
imp 1081 89
imp 1030 1082
imp 1083 89
imp 1084 89
imp 393 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1057 119
imp 1093 1094
all 1095
all 1096
all 1097
all 1098
* 5 810
s 1100
+ 1101 1
= 1102 403
imp 1103 89
all 1104
imp 1105 89
+ 408 1100
= 142 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1106 1112
imp 1113 89
imp 322 1114
imp 770 1115
all 1116
all 1117
imp 1118 864
imp 1119 89
imp 1120 89
imp 393 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
+ 777 673
= 184 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 1115
all 1135
all 1136
* 255 127
s 1138
+ 1139 1
+ 673 142
s 1141
* 1142 5
s 1143
= 1140 1144
imp 1145 89
all 1146
imp 1147 89
* 1 1144
+ 1149 1138
= 17 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1148 1155
imp 1156 89
imp 1157 89
imp 1137 1158
imp 1159 89
imp 1160 89
imp 393 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1129 1169
all 1170
all 1171
imp 875 1172
all 1173
all 1174
all 1175
= 184 777
imp 1177 89
all 1178
imp 1179 89
imp 1180 1115
all 1181
all 1182
* 876 5
s 1184
= 254 1185
imp 1186 89
all 1187
imp 1188 89
* 1 1185
+ 1190 142
= 17 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1189 1196
imp 1197 89
imp 1198 89
imp 1183 1199
imp 1200 89
imp 1201 89
imp 393 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1011 1115
all 1211
all 1212
imp 1213 1046
imp 1214 89
imp 1215 89
imp 393 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 927
imp 1210 1225
imp 147 1226
all 1227
all 1228
all 1229
all 1230
all 1231
= 17 0
imp 1233 89
* 529 1
= 1235 163
imp 1236 89
all 1237
imp 1238 89
imp 1239 927
imp 1234 1240
all 1241
all 1242
all 1243
= 378 255
imp 1245 89
all 1246
imp 1247 89
v n10
* 5 1249
s 1250
+ 1251 1
= 1252 403
imp 1253 89
all 1254
imp 1255 89
+ 408 1250
= 142 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1256 1262
imp 1263 89
imp 322 1264
imp 1011 1265
all 1266
all 1267
imp 1268 1046
imp 1269 89
imp 1270 89
imp 393 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
= 64 127
imp 1279 1280
all 1281
* 255 1
= 1283 5
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
= 184 810
imp 1289 89
all 1290
imp 1291 89
imp 1292 1265
all 1293
all 1294
s 680
* 1296 5
s 1297
= 752 1298
imp 1299 89
all 1300
imp 1301 89
* 1 1298
+ 1303 127
= 17 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1302 1309
imp 1310 89
imp 1311 89
imp 1295 1312
imp 1313 89
imp 1314 89
imp 393 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 658
all 1324
= 143 17
imp 1326 89
all 1327
imp 1328 89
imp 1325 1329
imp 1329 1325
imp 1331 89
imp 1330 1332
imp 1333 89
imp 1288 1334
imp 1282 1335
imp 1234 1336
imp 1248 1337
all 1338
all 1339
all 1340
all 1341
all 1342
+ 255 1
= 1344 51
imp 1345 89
all 1346
imp 1347 89
imp 1348 1233
= 127 0
imp 1350 1233
imp 1180 1265
all 1352
all 1353
= 752 1185
imp 1355 89
all 1356
imp 1357 89
+ 1190 127
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 1366 89
imp 1354 1367
imp 1368 89
imp 1369 89
imp 393 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
* 1 17
= 1379 142
imp 1380 89
imp 1378 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1350 89
= 1283 17
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1387 1392
imp 1248 1393
imp 1394 89
imp 1386 1395
imp 1396 89
imp 1397 89
imp 1351 1398
imp 1399 89
imp 1400 89
imp 1349 1401
imp 1402 89
imp 1224 1280
imp 1403 1404
all 1405
all 1406
all 1407
all 1408
all 1409
= 143 51
imp 1411 89
all 1412
imp 1413 89
= 5 0
imp 1414 1415
imp 1233 1415
imp 1280 89
imp 1224 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
= 378 142
imp 1424 89
all 1425
imp 1426 89
* 142 1
= 1428 5
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1234 1433
imp 1427 1434
imp 1435 89
imp 1423 1436
imp 1437 89
imp 1438 89
imp 1417 1439
imp 1440 89
imp 1441 89
imp 1416 1442
imp 1443 89
all 1404
imp 1444 1445
all 1446
all 1447
all 1448
all 1449
imp 1444 1435
all 1451
all 1452
all 1453
all 1454
imp 1224 658
all 1456
imp 1444 1457
all 1458
all 1459
all 1460
all 1461
= 128 51
imp 1463 89
all 1464
imp 1465 89
imp 1466 1415
= 0 0
imp 1468 1415
= 64 0
imp 1470 89
imp 1057 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
= 378 127
imp 1477 89
all 1478
imp 1479 89
imp 1468 89
imp 931 89
imp 1481 1482
imp 1480 1483
imp 1484 89
imp 1476 1485
imp 1486 89
imp 1487 89
imp 1469 1488
imp 1489 89
imp 1490 89
imp 1467 1491
imp 1492 89
imp 1493 1415
all 1494
all 1495
all 1496
imp 1444 1416
all 1498
all 1499
all 1500
all 1501
+ 673 1
= 1503 51
imp 1504 89
all 1505
imp 1506 89
imp 1507 1350
= 142 0
imp 1509 1350
v n11
* 5 1511
s 1512
+ 1513 1
= 1514 403
imp 1515 89
all 1516
imp 1517 89
+ 408 1512
= 142 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1518 1524
imp 1525 89
imp 322 1526
imp 1292 1527
all 1528
all 1529
imp 1530 1312
imp 1531 89
imp 1532 89
imp 393 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
= 1058 255
imp 1542 89
imp 1541 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
= 378 673
imp 1549 89
all 1550
imp 1551 89
imp 1509 89
* 673 1
= 1554 127
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 1553 1559
imp 1552 1560
imp 1561 89
imp 1548 1562
imp 1563 89
imp 1564 89
imp 1510 1565
imp 1566 89
imp 1567 89
imp 1508 1568
imp 1569 89
imp 1507 1415
imp 1509 1415
imp 1011 1527
all 1573
all 1574
imp 1575 1046
imp 1576 89
imp 1577 89
imp 393 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
= 64 255
imp 1587 89
imp 1586 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
= 1554 5
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1553 1598
imp 1552 1599
imp 1600 89
imp 1593 1601
imp 1602 89
imp 1603 89
imp 1572 1604
imp 1605 89
imp 1606 89
imp 1571 1607
imp 1608 89
= 127 5
imp 1609 1610
imp 1570 1611
all 1612
all 1613
all 1614
all 1615
all 1616
all 1617
imp 927 89
imp 1444 89
all 1620
imp 1621 89
imp 1622 206
all 1623
imp 1619 1624
all 1625
all 1626
imp 207 123
imp 927 1628
all 1629
all 1630
= 48 5
imp 1632 89
all 1633
imp 1634 89
imp 1635 206
all 1636
imp 480 119
imp 927 1638
all 1639
all 1640
= 59 51
imp 1642 89
all 1643
imp 1644 89
imp 1645 980
all 1646
= 25 51
imp 1648 89
all 1649
imp 1650 89
imp 1651 1624
all 1652
all 1653
= 51 0
imp 1655 1415
= 64 51
imp 1657 89
imp 1057 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1655 89
imp 1664 1482
imp 1480 1665
imp 1666 89
imp 1663 1667
imp 1668 89
imp 1669 89
imp 1656 1670
imp 1671 89
imp 1672 89
imp 1467 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 206
all 1679
all 1680
= 1428 17
imp 1682 89
all 1683
imp 1684 89
imp 1432 931
imp 1287 1686
all 1687
imp 1688 89
imp 454 1689
imp 1690 89
imp 1691 89
imp 1685 1692
imp 1693 89
imp 931 927
imp 1432 1695
imp 1694 1696
all 1697
all 1698
all 1699
all 1700
imp 1415 89
all 1696
imp 1703 89
imp 927 1704
imp 1705 89
imp 1706 89
imp 931 1707
imp 1708 89
imp 1709 207
imp 1702 1710
imp 1234 1711
all 1712
all 1713
all 1714
= 254 127
imp 1716 89
all 1717
imp 1718 89
s 161
+ 1720 1
= 1721 163
imp 1722 89
all 1723
imp 1724 89
imp 123 1725
imp 437 1726
imp 1719 1727
all 1728
all 1729
all 1730
all 1731
imp 1622 89
all 1733
imp 1734 89
all 1735
all 1736
imp 1651 1468
imp 206 1468
= 378 17
imp 1740 89
all 1741
imp 1742 89
imp 397 860
all 1744
all 1745
imp 1746 968
imp 1747 89
imp 1748 89
imp 393 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
* 5 127
= 184 1758
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 219 1763
imp 1764 89
imp 1765 89
imp 1757 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 441 1771
imp 1743 1772
imp 1773 89
imp 1739 1774
imp 1775 89
imp 1776 89
imp 1738 1777
imp 1778 89
imp 249 1779
all 1780
all 1781
imp 1466 206
imp 1415 206
imp 770 1027
all 1785
all 1786
imp 1787 864
imp 1788 89
imp 1789 89
imp 393 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
* 5 142
= 752 1799
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
imp 476 1804
imp 1805 89
imp 1806 89
imp 1798 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 437 1812
imp 1480 1813
imp 1814 89
imp 1784 1815
imp 1816 89
imp 1817 89
imp 1783 1818
imp 1819 89
imp 1820 1812
imp 437 1821
imp 1480 1822
all 1823
all 1824
all 1825
imp 201 89
imp 1827 219
all 1828
all 1829
= 254 398
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 544 1835
imp 1836 89
imp 1837 89
imp 1224 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 654 1843
imp 1427 1844
imp 1845 89
imp 1417 1846
imp 1847 89
imp 1848 89
imp 1416 1849
imp 1850 89
imp 1803 1851
imp 476 1852
imp 1798 1853
imp 654 1854
imp 1427 1855
all 1856
all 1857
all 1858
all 1859
imp 875 441
all 1861
all 1862
imp 441 1863
all 1864
imp 206 1415
= 184 1799
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 219 1871
imp 1872 89
imp 1873 89
imp 1057 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 441 1879
imp 1480 1880
imp 1881 89
imp 1866 1882
imp 1883 89
imp 1884 89
imp 1467 1885
imp 1886 89
imp 875 1887
imp 1480 1888
all 1889
all 1890
all 1891
= 378 5
imp 1893 89
all 1894
imp 1895 89
= 6 0
imp 1897 206
= 371 183
imp 1899 89
all 1900
imp 1901 89
= 8 276
imp 1903 89
all 1904
imp 1905 89
s 276
+ 1907 1
= 1908 1799
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
imp 1906 1913
imp 1914 89
imp 1915 89
imp 1798 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1902 1921
imp 1480 1922
imp 1923 89
imp 1898 1924
imp 1925 89
imp 1926 89
imp 1783 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
all 1932
imp 1896 1933
all 1934
= 8 51
imp 1936 89
all 1937
imp 1938 89
imp 1939 1468
imp 1468 1468
= 371 0
imp 1942 89
all 1943
imp 1944 89
imp 231 89
all 1946
imp 1947 89
* 5 17
= 371 1949
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
imp 1948 1954
imp 1955 89
imp 1956 89
imp 979 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1945 1962
imp 1896 1963
imp 1964 89
imp 1941 1965
imp 1966 89
imp 1967 89
imp 1940 1968
imp 1969 89
all 1970
imp 1651 1779
all 1972
all 1973
imp 1820 89
all 1975
imp 1976 89
all 1977
all 1978
imp 1948 206
all 1980
imp 480 480
imp 102 1982
all 1983
imp 1984 89
imp 92 1985
imp 1986 89
imp 1987 89
imp 102 1988
imp 1989 89
all 1990
+ 69 1
= 1992 127
imp 1993 89
imp 599 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 441 2002
all 2003
all 2004
= 1 127
imp 1233 2006
+ 450 5
= 2008 142
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 599 2013
imp 2014 89
imp 654 2015
imp 2016 89
imp 2007 2017
imp 2018 89
imp 1996 2019
all 2020
all 2021
all 2022
all 2023
= 1 17
imp 1415 2025
+ 70 5
= 2027 127
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
imp 249 2032
imp 2033 89
imp 437 2034
imp 2035 89
imp 2026 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
all 2041
all 2042
imp 592 480
imp 658 2044
all 2045
imp 2046 89
imp 480 2047
imp 2048 89
imp 2049 89
imp 592 2050
imp 2051 89
imp 658 480
imp 592 2053
all 2054
imp 2055 89
imp 592 2056
imp 2057 89
imp 2058 89
imp 480 2059
imp 2060 89
imp 2052 2061
all 2062
all 2063
all 2064
= 450 18
imp 2066 89
all 2067
imp 2068 89
imp 2069 931
imp 454 2070
all 2071
all 2072
all 2073
imp 2069 454
imp 931 2075
all 2076
all 2077
all 2078
+ 17 163
+ 0 450
= 2080 2081
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2088 927
all 2089
all 2090
* 255 5
+ 142 2092
+ 127 1283
= 2093 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
+ 127 2092
+ 17 1283
= 2102 2103
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
= 2093 2103
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2110 2117
imp 2101 2118
all 2119
all 2120
all 2121
all 2122
* 142 5
+ 127 2124
+ 17 1428
= 2125 2126
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
+ 17 2124
+ 127 1428
= 2134 2135
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2133 2142
all 2143
all 2144
all 2145
= 1428 127
imp 2147 89
all 2148
imp 2149 89
imp 2133 2110
imp 2150 2151
all 2152
all 2153
all 2154
all 2155
imp 927 2088
all 2157
all 2158
imp 548 480
imp 658 2160
all 2161
imp 2162 89
imp 658 2163
imp 2164 89
imp 2165 89
imp 592 2166
imp 2167 89
imp 592 2160
all 2169
imp 2170 89
imp 658 2171
imp 2172 89
imp 2173 89
imp 480 2174
imp 2175 89
imp 2168 2176
imp 2101 2177
all 2178
all 2179
all 2180
all 2181
= 7 142
imp 2183 89
all 2184
imp 2185 89
+ 529 1
= 2187 142
imp 2188 89
imp 2186 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 654 2194
imp 2195 89
imp 1417 2196
imp 2197 89
imp 1996 2198
all 2199
all 2200
all 2201
all 2202
imp 437 1999
imp 2204 89
imp 1784 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
all 2210
all 2211
= 752 255
imp 2213 89
all 2214
imp 2215 89
* 142 127
+ 2217 17
= 2218 255
imp 2219 89
imp 2216 2220
imp 2221 89
= 7 255
imp 2223 89
all 2224
imp 2225 89
+ 2124 1
= 2227 255
imp 2228 89
imp 2226 2229
imp 2230 89
= 17 1
imp 2232 89
imp 1610 2233
imp 2234 89
imp 2231 2235
imp 2222 2236
all 2237
all 2238
all 2239
all 2240
all 2241
all 2242
imp 2019 1996
imp 2198 2244
imp 654 2245
all 2246
all 2247
all 2248
all 2249
imp 2019 1993
imp 2198 2251
all 2252
all 2253
all 2254
all 2255
+ 142 450
= 2080 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2038 2264
all 2265
all 2266
all 2267
= 5 17
imp 1350 2269
= 184 142
imp 2271 89
all 2272
imp 2273 89
+ 1428 17
= 2275 127
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 2274 2280
imp 2281 89
imp 540 2282
imp 2283 89
imp 2270 2284
imp 2285 89
imp 548 2053
all 2287
imp 2288 89
imp 592 2289
imp 2290 89
imp 2291 89
imp 658 2292
imp 2293 89
imp 2176 2294
imp 2286 2295
all 2296
all 2297
all 2298
all 2299
imp 2052 89
all 2301
imp 2302 89
imp 555 2303
all 2304
all 2305
all 2306
all 2303
all 2308
imp 2052 592
all 2310
all 2311
all 2312
imp 1057 480
all 2314
imp 1348 1415
imp 1279 1418
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 1234 1288
imp 1248 2322
imp 2323 89
imp 2321 2324
imp 2325 89
imp 2326 89
imp 1417 2327
imp 2328 89
imp 2329 89
imp 2316 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 136
all 2336
imp 2315 2337
imp 2337 2315
imp 2339 89
imp 2338 2340
imp 2341 89
imp 207 2342
imp 1480 2343
all 2344
all 2345
all 2346
imp 980 89
imp 2348 2006
imp 658 2349
all 2350
imp 2351 89
imp 1480 2352
imp 2353 89
imp 1798 592
all 2355
imp 1350 1415
= 64 142
imp 2358 89
imp 1279 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 1387 1288
imp 1248 2365
imp 2366 89
imp 2364 2367
imp 2368 89
imp 2369 89
imp 2357 2370
imp 2371 89
imp 2372 89
imp 2316 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 123
all 2379
imp 2356 2380
imp 2380 2356
imp 2382 89
imp 2381 2383
imp 2384 89
imp 1702 2385
imp 2354 2386
all 2387
all 2388
all 2389
imp 1378 2359
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 2367
imp 2396 89
imp 2397 89
imp 1351 2398
imp 2399 89
imp 2400 89
imp 1349 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2378 119
imp 2406 2407
all 2408
all 2409
all 2410
all 2411
= 59 673
imp 2413 89
all 2414
imp 2415 89
= 1 255
imp 2348 2417
imp 2416 2418
all 2419
imp 2420 89
imp 1248 2421
imp 2422 89
imp 1507 1233
imp 1509 1233
imp 1180 1527
all 2426
all 2427
imp 2428 1367
imp 2429 89
imp 2430 89
imp 393 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 1588
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 1601
imp 2445 89
imp 2446 89
imp 2425 2447
imp 2448 89
imp 2449 89
imp 2424 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 1586 2359
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 1387 1598
imp 1552 2461
imp 2462 89
imp 2460 2463
imp 2464 89
imp 2465 89
imp 2357 2466
imp 2467 89
imp 2468 89
imp 1571 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2150 123
imp 2474 2475
imp 2455 2476
imp 1234 2477
imp 1387 2478
imp 2423 2479
all 2480
all 2481
all 2482
all 2483
all 2484
= 70 142
imp 2486 89
all 2487
imp 2488 89
= 70 127
imp 2490 89
all 2491
imp 2492 89
imp 658 592
imp 548 2494
all 2495
imp 2496 89
imp 2493 2497
imp 2498 89
imp 2499 89
imp 2489 2500
imp 2501 89
imp 2502 2045
all 2503
all 2504
all 2505
all 2506
= 378 680
imp 2508 89
all 2509
imp 2510 89
= 59 777
imp 2512 89
all 2513
imp 2514 89
= 1 680
imp 2348 2516
imp 2515 2517
all 2518
imp 2519 89
imp 2511 2520
imp 2521 89
= 255 0
imp 2523 89
= 1428 673
imp 2525 89
all 2526
imp 2527 89
= 1428 255
imp 2529 89
all 2530
imp 2531 89
= 59 680
imp 2533 89
all 2534
imp 2535 89
imp 2416 548
imp 2536 2537
all 2538
imp 2539 89
imp 2532 2540
imp 2541 89
imp 2542 89
imp 2528 2543
imp 2544 89
+ 777 1
= 2546 51
imp 2547 89
all 2548
imp 2549 89
imp 2550 1350
= 673 0
imp 2552 1350
v n13
* 5 2554
s 2555
+ 2556 1
= 2557 403
imp 2558 89
all 2559
imp 2560 89
+ 408 2555
= 142 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 2561 2567
imp 2568 89
imp 322 2569
imp 1292 2570
all 2571
all 2572
imp 2573 1312
imp 2574 89
imp 2575 89
imp 393 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
= 64 680
imp 2585 89
imp 2584 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
= 378 777
imp 2592 89
all 2593
imp 2594 89
imp 2552 89
* 777 1
= 2597 5
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2596 2602
imp 2595 2603
imp 2604 89
imp 2591 2605
imp 2606 89
imp 2607 89
imp 2553 2608
imp 2609 89
imp 2610 89
imp 2551 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2550 1233
imp 2523 1233
imp 1180 2570
all 2619
all 2620
imp 2621 1367
imp 2622 89
imp 2623 89
imp 393 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
= 64 673
imp 2633 89
imp 2632 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2524 2602
imp 2595 2640
imp 2641 89
imp 2639 2642
imp 2643 89
imp 2644 89
imp 2618 2645
imp 2646 89
imp 2647 89
imp 2617 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2550 1415
imp 1011 2570
all 2655
all 2656
imp 2657 1046
imp 2658 89
imp 2659 89
imp 393 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 1588
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 1553 2602
imp 2595 2674
imp 2675 89
imp 2673 2676
imp 2677 89
imp 2678 89
imp 1572 2679
imp 2680 89
imp 2681 89
imp 2654 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 132 2025
imp 2687 2688
imp 2653 2689
imp 2616 2690
imp 2545 2691
imp 1387 2692
imp 1553 2693
imp 2524 2694
imp 2522 2695
all 2696
all 2697
all 2698
all 2699
all 2700
all 2701
all 2702
imp 1609 89
all 2704
imp 2705 89
imp 2706 2025
all 2707
imp 1444 2708
all 2709
all 2710
all 2711
all 2712
imp 927 1239
all 2714
all 2715
all 2716
= 450 255
imp 2718 89
all 2719
imp 2720 89
= 450 142
imp 2722 89
all 2723
imp 2724 89
imp 548 658
imp 2416 2726
all 2727
imp 2728 89
imp 2725 2729
imp 2730 89
imp 2731 89
imp 2721 2732
imp 2733 89
* 17 255
= 59 2735
imp 2736 89
all 2737
imp 2738 89
* 17 142
= 59 2740
imp 2741 89
all 2742
imp 2743 89
* 17 127
= 59 2745
imp 2746 89
all 2747
imp 2748 89
imp 2744 2749
imp 2739 2750
imp 2734 2751
all 2752
all 2753
all 2754
all 2755
all 2756
imp 119 927
all 2758
all 2759
imp 480 980
imp 592 2761
all 2762
= 55 17
imp 2764 89
all 2765
imp 2766 89
imp 480 1645
imp 592 2768
all 2769
imp 2770 89
imp 97 2771
imp 2772 89
imp 2773 89
imp 2767 2774
imp 2775 89
imp 2763 2776
all 2777
all 2778
imp 592 980
imp 480 2780
all 2781
= 59 529
imp 2783 89
all 2784
imp 2785 89
imp 2786 592
imp 592 2786
imp 2788 89
imp 2787 2789
imp 2790 89
imp 2782 2791
all 2792
all 2793
all 2794
imp 658 980
imp 480 2796
all 2797
imp 2786 480
imp 480 2786
imp 2800 89
imp 2799 2801
imp 2802 89
imp 2798 2803
all 2804
all 2805
all 2806
imp 454 89
imp 458 89
imp 1482 2809
imp 2808 2810
imp 2354 2811
all 2812
all 2813
all 2814
+ 680 1
= 2816 51
imp 2817 89
all 2818
imp 2819 89
imp 2820 1350
imp 2523 1350
v n12
* 5 2823
s 2824
+ 2825 1
= 2826 403
imp 2827 89
all 2828
imp 2829 89
+ 408 2824
= 142 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
imp 2830 2836
imp 2837 89
imp 322 2838
imp 1292 2839
all 2840
all 2841
imp 2842 1312
imp 2843 89
imp 2844 89
imp 393 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
= 1379 673
imp 2854 89
imp 2853 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
* 680 1
= 2861 17
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
imp 2524 2866
imp 2511 2867
imp 2868 89
imp 2860 2869
imp 2870 89
imp 2871 89
imp 2822 2872
imp 2873 89
imp 2874 89
imp 2821 2875
imp 2876 89
imp 2820 1233
imp 1180 2839
all 2879
all 2880
imp 2881 1367
imp 2882 89
imp 2883 89
imp 393 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 1588
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
= 2861 5
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 1553 2902
imp 2511 2903
imp 2904 89
imp 2897 2905
imp 2906 89
imp 2907 89
imp 2425 2908
imp 2909 89
imp 2910 89
imp 2878 2911
imp 2912 89
+ 127 17
= 2914 0
imp 2820 2915
* 255 142
= 2917 0
imp 2918 2915
+ 810 777
= 184 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 2839
all 2925
all 2926
+ 680 673
s 2928
* 2929 5
s 2930
= 752 2931
imp 2932 89
all 2933
imp 2934 89
* 1 2931
+ 2936 127
= 17 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2935 2942
imp 2943 89
imp 2944 89
imp 2927 2945
imp 2946 89
imp 2947 89
imp 393 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
* 1 69
* 673 255
= 2957 2958
imp 2959 89
imp 2956 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2918 89
= 2861 69
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2966 2971
imp 2511 2972
imp 2973 89
imp 2965 2974
imp 2975 89
imp 2976 89
imp 2919 2977
imp 2978 89
imp 2979 89
imp 2916 2980
imp 2981 89
imp 2913 2982
imp 2877 2983
imp 1553 2984
imp 2524 2985
imp 2522 2986
all 2987
all 2988
all 2989
all 2990
all 2991
all 2992
all 2993
imp 2918 1350
= 64 2958
imp 2996 89
imp 2853 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 2966 2902
imp 2511 3003
imp 3004 89
imp 3002 3005
imp 3006 89
imp 3007 89
imp 2995 3008
imp 3009 89
imp 3010 89
imp 2821 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 2892 2634
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 2524 2902
imp 2511 3022
imp 3023 89
imp 3021 3024
imp 3025 89
imp 3026 89
imp 2618 3027
imp 3028 89
imp 3029 89
imp 2878 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 2820 1415
imp 1011 2839
all 3037
all 3038
imp 3039 1046
imp 3040 89
imp 3041 89
imp 393 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 1588
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 2905
imp 3056 89
imp 3057 89
imp 1572 3058
imp 3059 89
imp 3060 89
imp 3036 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
= 17 8
imp 3066 3067
imp 3035 3068
imp 3016 3069
all 3070
all 3071
all 3072
imp 207 3073
imp 1702 3074
imp 2354 3075
all 3076
all 3077
all 3078
imp 1432 927
imp 1287 3080
all 3081
imp 3082 89
imp 931 3083
imp 3084 89
imp 3085 89
imp 1432 3086
imp 3087 89
imp 3088 119
imp 1694 3089
all 3090
all 3091
all 3092
all 3093
imp 1233 206
+ 163 1
= 3096 142
imp 3097 89
imp 2186 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 654 3103
imp 3104 89
imp 3095 3105
imp 3106 89
imp 3107 119
imp 2198 3108
all 3109
all 3110
all 3111
all 3112
= 3096 17
imp 3114 89
imp 2186 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 654 3120
imp 3121 89
imp 3095 3122
imp 3123 89
imp 3124 924
imp 454 3125
all 3126
all 3127
all 3128
imp 1468 206
= 7 0
imp 3131 89
all 3132
imp 3133 89
* 0 5
+ 3135 1
= 3136 17
imp 3137 89
imp 3134 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 1945 3143
imp 3144 89
imp 3130 3145
imp 3146 89
imp 3147 206
all 3148
all 3149
= 1992 2217
imp 3151 89
imp 599 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 437 3157
imp 3158 89
imp 1784 3159
imp 3160 89
imp 3161 3088
imp 2502 3162
all 3163
all 3164
all 3165
all 3166
imp 3088 2783
imp 2502 3168
all 3169
all 3170
all 3171
all 3172
= 59 810
imp 3174 89
all 3175
imp 3176 89
= 1 777
imp 2348 3178
imp 3177 3179
all 3180
imp 3181 89
imp 2595 3182
imp 3183 89
= 2861 255
imp 3185 89
all 3186
imp 3187 89
= 1554 255
imp 3189 89
all 3190
imp 3191 89
imp 2901 1597
imp 2601 3193
all 3194
imp 3195 89
imp 3192 3196
imp 3197 89
imp 3198 89
imp 3188 3199
imp 3200 89
+ 810 1
= 3202 51
imp 3203 89
all 3204
imp 3205 89
imp 3206 1509
= 680 0
imp 3208 1509
= 184 1249
imp 3210 89
all 3211
imp 3212 89
v n14
* 5 3214
s 3215
+ 3216 1
= 3217 403
imp 3218 89
all 3219
imp 3220 89
+ 408 3215
= 142 3222
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
imp 3221 3227
imp 3228 89
imp 322 3229
imp 3213 3230
all 3231
all 3232
s 777
* 3234 5
s 3235
= 752 3236
imp 3237 89
all 3238
imp 3239 89
* 1 3236
+ 3241 127
= 17 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3240 3247
imp 3248 89
imp 3249 89
imp 3233 3250
imp 3251 89
imp 3252 89
imp 393 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
= 64 777
imp 3262 89
imp 3261 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
= 378 810
imp 3269 89
all 3270
imp 3271 89
imp 3208 89
* 810 1
= 3274 5
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
imp 3273 3279
imp 3272 3280
imp 3281 89
imp 3268 3282
imp 3283 89
imp 3284 89
imp 3209 3285
imp 3286 89
imp 3287 89
imp 3207 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3206 1350
imp 1292 3230
all 3295
all 3296
imp 3297 1312
imp 3298 89
imp 3299 89
imp 393 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 2586
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 2596 3279
imp 3272 3314
imp 3315 89
imp 3313 3316
imp 3317 89
imp 3318 89
imp 2553 3319
imp 3320 89
imp 3321 89
imp 3294 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3206 1233
imp 1180 3230
all 3329
all 3330
imp 3331 1367
imp 3332 89
imp 3333 89
imp 393 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 2634
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 2524 3279
imp 3272 3348
imp 3349 89
imp 3347 3350
imp 3351 89
imp 3352 89
imp 2618 3353
imp 3354 89
imp 3355 89
imp 3328 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 136 123
imp 722 3362
imp 3361 3363
imp 3327 3364
imp 3293 3365
imp 3201 3366
imp 2524 3367
imp 2596 3368
imp 3184 3369
all 3370
all 3371
all 3372
all 3373
all 3374
all 3375
all 3376
all 3377
= 371 255
imp 3379 89
all 3380
imp 3381 89
imp 1224 123
imp 1210 3383
imp 147 3384
imp 3382 3385
all 3386
all 3387
all 3388
all 3389
all 3390
= 8 255
imp 3392 89
all 3393
imp 3394 89
+ 256 1
= 3396 937
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
imp 3395 3401
imp 3402 89
imp 3403 89
imp 1378 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 540 3409
imp 1248 3410
imp 3411 89
imp 1351 3412
imp 3413 89
imp 3414 89
imp 1349 3415
imp 3416 89
= 752 17
imp 3418 89
all 3419
imp 3420 89
= 254 5
imp 3422 89
all 3423
imp 3424 89
imp 1129 3425
imp 3421 3426
imp 3417 3427
imp 540 3428
imp 1248 3429
all 3430
all 3431
all 3432
all 3433
all 3434
imp 544 555
imp 1129 3436
imp 3417 3437
imp 1248 3438
all 3439
all 3440
all 3441
all 3442
all 3443
imp 1414 206
imp 1129 1838
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 654 3450
imp 1427 3451
imp 3452 89
imp 3095 3453
imp 3454 89
imp 3455 89
imp 3445 3456
imp 3457 89
imp 3458 123
imp 2406 3459
all 3460
all 3461
all 3462
all 3463
imp 1129 544
imp 555 3465
imp 3417 3466
imp 540 3467
imp 1248 3468
all 3469
all 3470
all 3471
all 3472
all 3473
imp 1820 206
imp 1466 3475
all 3476
all 3477
all 3478
all 3468
all 3480
all 3481
all 3482
all 3483
imp 1651 206
= 371 1758
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
imp 1948 3490
imp 3491 89
imp 3492 89
imp 875 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 1945 3498
imp 1743 3499
imp 3500 89
imp 3130 3501
imp 3502 89
imp 3503 89
imp 3485 3504
imp 3505 89
imp 3506 206
all 3507
all 3508
imp 1279 3404
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 540 3514
imp 1248 3515
imp 3516 89
imp 2357 3517
imp 3518 89
imp 3519 89
imp 2316 3520
imp 3521 89
imp 1348 206
imp 770 1265
all 3524
all 3525
imp 3526 864
imp 3527 89
imp 3528 89
imp 393 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
= 254 937
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 544 3542
imp 3543 89
imp 3544 89
imp 3537 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 654 3550
imp 1248 3551
imp 3552 89
imp 3095 3553
imp 3554 89
imp 3555 89
imp 3523 3556
imp 3557 89
imp 3558 123
imp 3522 3559
imp 147 3560
all 3561
all 3562
all 3563
all 3564
all 3565
= 1 673
imp 2348 3567
imp 2536 3568
all 3569
imp 3570 89
imp 1552 3571
imp 3572 89
* 51 142
s 3574
= 378 3575
imp 3576 89
all 3577
imp 3578 89
* 1 3575
+ 3580 51
= 255 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 3579 3586
imp 3587 89
= 752 673
imp 3589 89
all 3590
imp 3591 89
* 276 680
s 3593
= 184 3594
imp 3595 89
all 3596
imp 3597 89
* 1 3594
+ 3599 17
= 777 3600
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 3598 3605
imp 3606 89
* 1907 680
s 3608
= 7 3609
imp 3610 89
all 3611
imp 3612 89
* 1 3609
+ 3614 5
= 777 3615
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
imp 3613 3620
imp 3621 89
= 281 5
imp 3623 89
all 3624
imp 3625 89
= 264 5
imp 3627 89
all 3628
imp 3629 89
imp 3630 1695
all 3631
imp 3632 89
imp 927 3633
imp 3634 89
imp 3635 89
imp 3626 3636
imp 3637 89
imp 3622 3638
imp 3607 3639
imp 3592 3640
all 3641
all 3642
all 3643
imp 1507 206
imp 770 1527
all 3646
all 3647
imp 3648 864
imp 3649 89
imp 3650 89
imp 393 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
= 254 845
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 544 3664
imp 3665 89
imp 3666 89
imp 3659 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 654 3672
imp 1552 3673
imp 3674 89
imp 3095 3675
imp 3676 89
imp 3677 89
imp 3645 3678
imp 3679 89
imp 2668 2359
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 1387 2602
imp 2595 3686
imp 3687 89
imp 3685 3688
imp 3689 89
imp 3690 89
imp 2357 3691
imp 3692 89
imp 3693 89
imp 2654 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 219
all 3700
imp 3701 89
imp 1702 3702
imp 3703 89
imp 3680 3704
imp 3644 3705
imp 351 3706
imp 3588 3707
imp 3573 3708
all 3709
all 3710
all 3711
all 3712
all 3713
all 3714
imp 1709 927
all 3716
all 3717
all 3718
imp 1709 931
all 3720
all 3721
all 3722
imp 3644 482
imp 351 3724
imp 3588 3725
all 3726
all 3727
all 3728
all 3729
all 3730
* 51 255
s 3732
= 378 3733
imp 3734 89
all 3735
imp 3736 89
* 1 3733
+ 3738 51
= 673 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 3737 3744
imp 3745 89
* 253 255
s 3747
= 752 3748
imp 3749 89
all 3750
imp 3751 89
* 1 3748
+ 3753 127
= 673 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3752 3759
imp 3760 89
= 752 680
imp 3762 89
all 3763
imp 3764 89
* 276 777
s 3766
= 184 3767
imp 3768 89
all 3769
imp 3770 89
* 1 3767
+ 3772 17
= 810 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 3771 3778
imp 3779 89
* 1907 777
s 3781
= 7 3782
imp 3783 89
all 3784
imp 3785 89
* 1 3782
+ 3787 5
= 810 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 3786 3793
imp 3794 89
imp 3795 3638
imp 3780 3796
imp 3765 3797
all 3798
all 3799
all 3800
= 3396 1012
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 3395 3806
imp 3807 89
imp 3808 89
imp 3050 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 540 3814
imp 2511 3815
imp 3816 89
imp 2357 3817
imp 3818 89
imp 3819 89
imp 3036 3820
imp 3821 89
= 1 5
imp 3699 3823
imp 3822 3824
imp 3801 3825
imp 3761 3826
imp 3746 3827
imp 2522 3828
all 3829
all 3830
all 3831
all 3832
all 3833
all 3834
all 3835
* 183 5
s 3837
+ 3838 1
= 3839 403
imp 3840 89
all 3841
imp 3842 89
+ 408 3837
= 142 3844
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
imp 3843 3849
imp 3850 89
imp 322 3851
imp 397 3852
all 3853
all 3854
imp 3855 421
imp 3856 89
imp 3857 89
imp 393 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 770 3852
all 3867
all 3868
imp 3869 864
imp 3870 89
imp 3871 89
imp 393 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 880 3852
all 3881
all 3882
* 253 127
s 3884
+ 3885 1
= 3886 889
imp 3887 89
all 3888
imp 3889 89
+ 894 3884
= 17 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 3890 3896
imp 3897 89
imp 3898 89
imp 3883 3899
imp 3900 89
imp 3901 89
imp 393 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3880 3910
all 3911
all 3912
imp 3880 89
all 3914
imp 3915 89
all 3916
imp 3855 968
imp 3918 89
imp 3919 89
imp 393 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3928 980
all 3929
imp 3883 996
imp 3931 89
imp 3932 89
imp 393 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 1011 3852
all 3942
all 3943
imp 3944 1046
imp 3945 89
imp 3946 89
imp 393 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
* 183 1
= 5 3956
imp 3957 89
imp 3955 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3941 3963
all 3964
all 3965
imp 3880 441
all 3967
all 3968
imp 544 480
imp 441 3970
all 3971
imp 3972 927
imp 3644 3973
imp 351 3974
imp 3588 3975
all 3976
all 3977
all 3978
all 3979
all 3980
imp 3880 927
imp 437 3982
all 3983
all 3984
imp 3944 1082
imp 3986 89
imp 3987 89
imp 393 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3955 119
imp 3996 3997
all 3998
all 3999
all 4000
imp 1134 3852
all 4002
all 4003
= 752 1144
imp 4005 89
all 4006
imp 4007 89
+ 1149 127
= 17 4009
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 4008 4014
imp 4015 89
imp 4016 89
imp 4004 4017
imp 4018 89
imp 4019 89
imp 393 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 931
all 4029
all 4030
imp 3880 4031
all 4032
all 4033
imp 1180 3852
all 4035
all 4036
imp 4037 1199
imp 4038 89
imp 4039 89
imp 393 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 3955 927
imp 4048 4049
all 4050
all 4051
imp 123 4052
all 4053
all 4054
imp 3880 931
all 4056
imp 123 4057
imp 437 4058
all 4059
all 4060
imp 3644 4049
imp 351 4062
imp 3588 4063
all 4064
all 4065
all 4066
all 4067
all 4068
imp 3955 437
imp 3644 4070
imp 351 4071
imp 3588 4072
all 4073
all 4074
all 4075
all 4076
all 4077
= 184 1296
imp 4079 89
all 4080
imp 4081 89
imp 4082 1027
all 4083
all 4084
s 256
* 4086 5
s 4087
= 752 4088
imp 4089 89
all 4090
imp 4091 89
* 1 4088
+ 4093 127
= 17 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 4092 4099
imp 4100 89
imp 4101 89
imp 4085 4102
imp 4103 89
imp 4104 89
imp 393 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
= 1 1758
imp 4113 4114
imp 1093 4115
all 4116
all 4117
all 4118
all 4119
imp 1493 89
all 4121
imp 4122 89
imp 4123 206
all 4124
all 4125
* 5 0
s 4127
+ 4128 1
= 4129 403
imp 4130 89
all 4131
imp 4132 89
+ 408 4127
= 142 4134
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
imp 4133 4139
imp 4140 89
imp 322 4141
imp 880 4142
all 4143
all 4144
imp 4145 996
imp 4146 89
imp 4147 89
imp 393 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 206
all 4157
all 4158
imp 1213 1082
imp 4160 89
imp 4161 89
imp 393 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 3050 1418
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 1234 2902
imp 2511 4176
imp 4177 89
imp 4175 4178
imp 4179 89
imp 4180 89
imp 1417 4181
imp 4182 89
imp 4183 89
imp 3036 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
= 1 2745
imp 4189 4190
imp 4170 4191
all 4192
all 4193
all 4194
imp 1622 4195
imp 2354 4196
all 4197
all 4198
all 4199
= 3396 1185
imp 4201 89
all 4202
imp 4203 89
+ 1190 255
= 17 4205
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
imp 4204 4210
imp 4211 89
imp 4212 89
imp 1183 4213
imp 4214 89
imp 4215 89
imp 393 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 2892 2359
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 1387 2902
imp 2511 4230
imp 4231 89
imp 4229 4232
imp 4233 89
imp 4234 89
imp 1351 4235
imp 4236 89
imp 4237 89
imp 2878 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 2523 1415
imp 3050 2634
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 3024
imp 4250 89
imp 4251 89
imp 4244 4252
imp 4253 89
imp 4254 89
imp 3036 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
= 5 450
imp 4260 4261
imp 4243 4262
imp 4224 4263
all 4264
all 4265
all 4266
imp 2354 4267
all 4268
all 4269
all 4270
imp 2348 2025
imp 592 4272
all 4273
imp 4274 89
imp 1743 4275
imp 4276 89
imp 2348 3823
imp 480 4278
all 4279
imp 4280 89
imp 1896 4281
imp 4282 89
imp 927 119
imp 2758 89
imp 4284 4285
imp 4286 89
imp 4283 4287
imp 4277 4288
all 4289
all 4290
imp 202 1624
imp 4283 4292
imp 4277 4293
all 4294
all 4295
imp 37 89
imp 1586 1418
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 1234 1598
imp 1552 4303
imp 4304 89
imp 4302 4305
imp 4306 89
imp 4307 89
imp 1417 4308
imp 4309 89
imp 4310 89
imp 1571 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 206
imp 1093 4317
all 4318
all 4319
imp 4297 4320
imp 4277 4321
imp 2354 4322
all 4323
all 4324
all 4325
= 52 5
imp 4327 89
imp 1057 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
= 450 51
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
imp 207 4338
imp 1480 4339
imp 4340 89
imp 4333 4341
imp 4342 89
imp 4343 89
imp 1866 4344
imp 4345 89
imp 4346 89
imp 1467 4347
imp 4348 89
imp 875 4349
imp 1480 4350
all 4351
all 4352
all 4353
imp 2335 2025
imp 1093 4355
all 4356
all 4357
imp 1743 4358
all 4359
all 4360
imp 3458 119
imp 1851 4362
all 4363
all 4364
all 4365
all 4366
= 378 276
imp 4368 89
all 4369
imp 4370 89
= 59 253
imp 4372 89
all 4373
imp 4374 89
= 1 276
imp 2348 4376
imp 4375 4377
all 4378
imp 4379 89
imp 4371 4380
imp 4381 89
= 3396 51
imp 4383 89
all 4384
imp 4385 89
imp 4386 1415
imp 3208 1415
= 378 256
imp 4389 89
all 4390
imp 4391 89
= 371 777
imp 4393 89
all 4394
imp 4395 89
s 1249
* 5 4397
s 4398
+ 4399 1
= 4400 403
imp 4401 89
all 4402
imp 4403 89
+ 408 4398
= 142 4405
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
imp 4404 4410
imp 4411 89
imp 322 4412
imp 1011 4413
all 4414
all 4415
imp 4416 1046
imp 4417 89
imp 4418 89
imp 393 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
= 8 810
imp 4428 89
all 4429
imp 4430 89
s 810
+ 4432 1
* 5 876
= 4433 4434
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
imp 4431 4439
imp 4440 89
imp 4441 89
imp 4427 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4396 4447
imp 4392 4448
imp 4449 89
imp 4388 4450
imp 4451 89
imp 4452 89
imp 4387 4453
imp 4454 89
* 5 4432
s 4456
+ 4457 1
= 4458 403
imp 4459 89
all 4460
imp 4461 89
+ 408 4456
= 142 4463
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
imp 4462 4468
imp 4469 89
imp 322 4470
imp 770 4471
all 4472
all 4473
imp 4474 864
imp 4475 89
imp 4476 89
imp 393 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
= 17 450
imp 4486 89
imp 4485 4487
imp 4488 89
imp 4489 89
imp 4455 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4382 4498
imp 4382 89
imp 4500 3823
imp 4501 89
imp 4499 4502
imp 4503 89
imp 3622 4504
imp 3607 4505
imp 3592 4506
all 4507
all 4508
all 4509
= 2816 142
imp 4511 89
all 4512
imp 4513 89
imp 4514 3823
= 254 680
imp 4516 89
all 4517
imp 4518 89
imp 4519 206
imp 4520 89
imp 4515 4521
imp 4522 89
imp 3699 4523
all 4524
imp 4525 89
imp 1702 4526
imp 4527 89
imp 4510 4528
imp 351 4529
imp 3588 4530
imp 3680 4531
imp 3573 4532
all 4533
all 4534
all 4535
all 4536
all 4537
all 4538
* 0 0
+ 4540 1
= 4541 0
imp 4542 89
all 4543
imp 4544 89
* 51 51
= 371 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4545 4551
imp 4552 89
s 520
+ 4554 1
* 6 6
= 4555 4556
imp 4557 89
all 4558
imp 4559 89
all 4560
+ 520 1
= 4562 520
imp 4563 89
all 4564
imp 4565 89
imp 4560 89
imp 4566 4567
imp 4568 89
all 4569
= 4562 17
imp 4571 89
all 4572
imp 4573 89
= 184 4556
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 4574 4579
imp 4580 89
= 4562 276
imp 4582 89
all 4583
imp 4584 89
= 1908 4556
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 4585 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4581 4595
all 4596
all 4597
imp 4581 89
all 4599
imp 4600 89
all 4601
= 5 51
imp 4603 89
imp 4283 89
imp 202 4605
imp 4604 4606
imp 927 4607
all 4608
all 4609
imp 201 4605
imp 1743 4611
imp 927 4612
all 4613
all 4614
= 7 520
imp 4616 89
all 4617
imp 4618 89
imp 1896 4619
all 4620
imp 4581 249
imp 1743 4622
all 4623
all 4624
all 4622
imp 1896 4626
all 4627
imp 3823 89
imp 4629 89
imp 2348 4630
imp 4631 89
imp 4632 89
imp 480 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 4605 4638
imp 1896 4639
all 4640
imp 207 1702
imp 927 4642
all 4643
all 4644
imp 249 89
imp 1896 4646
imp 4647 89
imp 4648 89
imp 480 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4605 4654
imp 1896 4655
all 4656
* 17 17
+ 4658 1
= 4659 127
imp 4660 89
all 4661
imp 4662 89
= 4562 127
imp 4664 89
all 4665
imp 4666 89
= 752 4556
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
imp 4667 4672
imp 4673 89
imp 4674 123
imp 4663 4675
all 4676
all 4677
all 4678
all 4675
imp 480 89
imp 4680 4681
imp 1896 4682
all 4683
imp 4684 89
imp 1896 4685
imp 4686 89
imp 4283 4687
imp 4687 4283
imp 4689 89
imp 4688 4690
imp 4691 89
all 4692
imp 592 89
imp 219 4694
imp 1896 4695
all 4696
imp 4697 4277
imp 4578 4698
imp 1743 4699
all 4700
all 4701
= 378 377
imp 4703 89
all 4704
imp 4705 89
= 59 377
imp 4707 89
all 4708
imp 4709 89
= 1 377
imp 2348 4711
imp 4710 4712
all 4713
imp 4714 89
imp 4706 4715
imp 4716 89
= 777 0
imp 4718 1415
= 371 810
imp 4720 89
all 4721
imp 4722 89
= 8 1249
imp 4724 89
all 4725
imp 4726 89
+ 4397 1
= 4728 4434
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 4727 4733
imp 4734 89
imp 4735 89
imp 4427 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4723 4741
imp 4392 4742
imp 4743 89
imp 4719 4744
imp 4745 89
imp 4746 89
imp 4387 4747
imp 4748 89
imp 4749 4490
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4382 4757
imp 4758 4502
imp 4759 89
imp 3795 4760
imp 3780 4761
imp 3765 4762
all 4763
all 4764
all 4765
imp 4766 3824
imp 3761 4767
imp 3746 4768
imp 3822 4769
imp 2522 4770
all 4771
all 4772
all 4773
all 4774
all 4775
all 4776
all 4777
imp 4283 4681
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 2348 4783
all 4784
imp 2052 480
all 4786
all 4787
all 4788
= 184 51
imp 4790 89
all 4791
imp 4792 89
imp 4793 417
all 4794
all 4795
* 377 5
s 4797
= 752 4798
imp 4799 89
all 4800
imp 4801 89
* 1 4798
+ 4803 127
= 17 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4802 4809
imp 4810 89
imp 4811 89
imp 4796 4812
imp 4813 89
imp 4814 89
imp 393 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
all 4823
imp 1414 1233
imp 1183 1367
imp 4826 89
imp 4827 89
imp 393 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 2634
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 2524 1433
imp 1427 4842
imp 4843 89
imp 4841 4844
imp 4845 89
imp 4846 89
imp 2618 4847
imp 4848 89
imp 4849 89
imp 4825 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 1224 1588
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 1553 1433
imp 1427 4861
imp 4862 89
imp 4860 4863
imp 4864 89
imp 4865 89
imp 1572 4866
imp 4867 89
imp 4868 89
imp 1416 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 123
imp 4855 4875
imp 2354 4876
all 4877
all 4878
all 4879
imp 4880 927
imp 207 4881
imp 1702 4882
all 4883
all 4884
* 51 673
s 4886
= 378 4887
imp 4888 89
all 4889
imp 4890 89
* 1 4887
+ 4892 51
= 680 4893
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
imp 4891 4898
imp 4899 89
* 276 673
s 4901
= 7 4902
imp 4903 89
all 4904
imp 4905 89
* 1 4902
+ 4907 5
= 680 4908
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
imp 4906 4913
imp 4914 89
* 276 810
s 4916
= 184 4917
imp 4918 89
all 4919
imp 4920 89
* 1 4917
+ 4922 17
= 1249 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 4921 4928
imp 4929 89
* 1907 810
s 4931
= 7 4932
imp 4933 89
all 4934
imp 4935 89
* 1 4932
+ 4937 5
= 1249 4938
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
imp 4936 4943
imp 4944 89
imp 4945 4504
imp 4930 4946
imp 3592 4947
all 4948
all 4949
all 4950
imp 3836 119
imp 3644 4952
imp 351 4953
imp 3588 4954
imp 4951 4955
imp 4915 4956
imp 4900 4957
all 4958
all 4959
all 4960
all 4961
all 4962
all 4963
all 4964
imp 3644 119
imp 351 4966
imp 3588 4967
imp 4951 4968
imp 4915 4969
imp 4900 4970
all 4971
all 4972
all 4973
all 4974
all 4975
all 4976
all 4977
imp 4978 89
imp 3836 4979
imp 4980 89
hyp
mp 803 4982 4982
mp 3836 4982 4982
* 51 680
s 4985
= 378 4986
imp 4987 89
all 4988
imp 4989 89
* 1 4986
+ 4991 51
= 777 4992
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
imp 4990 4997
imp 4998 89
* 253 680
s 5000
= 7 5001
imp 5002 89
all 5003
imp 5004 89
* 1 5001
+ 5006 5
= 777 5007
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
imp 5005 5012
imp 5013 89
* 276 1249
s 5015
= 184 5016
imp 5017 89
all 5018
imp 5019 89
* 1 5016
+ 5021 17
= 1511 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5020 5027
imp 5028 89
* 1907 1249
s 5030
= 7 5031
imp 5032 89
all 5033
imp 5034 89
* 1 5031
+ 5036 5
= 1511 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 5035 5042
imp 5043 89
imp 5044 4760
imp 5029 5045
imp 3765 5046
all 5047
all 5048
all 5049
imp 3836 2232
imp 3801 5051
imp 3761 5052
imp 3746 5053
imp 5050 5054
imp 5014 5055
imp 4999 5056
* 51 777
s 5058
= 378 5059
imp 5060 89
all 5061
imp 5062 89
* 1 5059
+ 5064 51
= 810 5065
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
imp 5063 5070
imp 5071 89
* 256 777
s 5073
= 7 5074
imp 5075 89
all 5076
imp 5077 89
* 1 5074
+ 5079 5
= 810 5080
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
imp 5078 5085
imp 5086 89
= 752 777
imp 5088 89
all 5089
imp 5090 89
* 276 1511
s 5092
= 184 5093
imp 5094 89
all 5095
imp 5096 89
* 1 5093
+ 5098 17
= 2823 5099
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5097 5104
imp 5105 89
* 1907 1511
s 5107
= 7 5108
imp 5109 89
all 5110
imp 5111 89
* 1 5108
+ 5113 5
= 2823 5114
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
imp 5112 5119
imp 5120 89
= 810 0
imp 5122 1415
= 371 1249
imp 5124 89
all 5125
imp 5126 89
= 8 1511
imp 5128 89
all 5129
imp 5130 89
s 1511
+ 5132 1
= 5133 4434
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 5131 5138
imp 5139 89
imp 5140 89
imp 4427 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5127 5146
imp 4392 5147
imp 5148 89
imp 5123 5149
imp 5150 89
imp 5151 89
imp 4387 5152
imp 5153 89
imp 5154 4490
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 4382 5162
imp 5163 4502
imp 5164 89
imp 5121 5165
imp 5106 5166
imp 5091 5167
all 5168
all 5169
all 5170
* 256 673
s 5172
= 184 5173
imp 5174 89
all 5175
imp 5176 89
* 1 5173
+ 5178 17
= 680 5179
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 5177 5184
imp 5185 89
imp 4945 3638
imp 4930 5187
imp 5091 5188
all 5189
all 5190
all 5191
imp 5192 4952
imp 5186 5193
imp 4900 5194
imp 5171 5195
imp 5087 5196
imp 5072 5197
all 5198
* 51 810
s 5200
= 378 5201
imp 5202 89
all 5203
imp 5204 89
* 1 5201
+ 5206 51
= 1249 5207
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
imp 5205 5212
imp 5213 89
= 7 4917
imp 5215 89
all 5216
imp 5217 89
+ 4922 5
= 1249 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 5218 5224
imp 5225 89
* 276 2823
s 5227
= 184 5228
imp 5229 89
all 5230
imp 5231 89
* 1 5228
+ 5233 17
= 2554 5234
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
imp 5232 5239
imp 5240 89
* 1907 2823
s 5242
= 7 5243
imp 5244 89
all 5245
imp 5246 89
* 1 5243
+ 5248 5
= 2554 5249
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
imp 5247 5254
imp 5255 89
imp 5256 4504
imp 5241 5257
imp 3592 5258
all 5259
all 5260
all 5261
imp 5044 3638
imp 5029 5263
imp 3592 5264
all 5265
all 5266
all 5267
imp 5268 4952
imp 3607 5269
imp 4999 5270
imp 5262 5271
imp 5226 5272
imp 5214 5273
all 5274
all 5275
* 51 1249
s 5277
= 378 5278
imp 5279 89
all 5280
imp 5281 89
* 1 5278
+ 5283 51
= 1511 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 5282 5289
imp 5290 89
= 7 5016
imp 5292 89
all 5293
imp 5294 89
+ 5021 5
= 1511 5296
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
imp 5295 5301
imp 5302 89
* 276 2554
s 5304
= 184 5305
imp 5306 89
all 5307
imp 5308 89
* 1 5305
+ 5310 17
= 3214 5311
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
imp 5309 5316
imp 5317 89
* 1907 2554
s 5319
= 7 5320
imp 5321 89
all 5322
imp 5323 89
* 1 5320
+ 5325 5
= 3214 5326
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 5324 5331
imp 5332 89
imp 5333 4504
imp 5318 5334
imp 3592 5335
all 5336
all 5337
all 5338
= 810 3581
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
imp 3579 5344
imp 5345 89
= 810 344
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
imp 342 5351
imp 5352 89
= 2823 3600
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 3598 5358
imp 5359 89
= 2823 3615
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 3613 5365
imp 5366 89
imp 5367 3638
imp 5360 5368
imp 3592 5369
all 5370
all 5371
all 5372
imp 5373 4952
imp 5353 5374
imp 5346 5375
imp 5339 5376
imp 5303 5377
imp 5291 5378
all 5379
all 5380
all 5381
* 51 1511
s 5383
= 378 5384
imp 5385 89
all 5386
imp 5387 89
* 1 5384
+ 5389 51
= 2823 5390
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
imp 5388 5395
imp 5396 89
= 7 5093
imp 5398 89
all 5399
imp 5400 89
+ 5098 5
= 2823 5402
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
imp 5401 5407
imp 5408 89
* 276 3214
s 5410
= 184 5411
imp 5412 89
all 5413
imp 5414 89
v n15
* 1 5411
+ 5417 17
= 5416 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5415 5423
imp 5424 89
* 1907 3214
s 5426
= 7 5427
imp 5428 89
all 5429
imp 5430 89
* 1 5427
+ 5432 5
= 5416 5433
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
imp 5431 5438
imp 5439 89
imp 5440 4504
imp 5425 5441
imp 3592 5442
all 5443
all 5444
all 5445
imp 5446 4955
imp 5409 5447
imp 5397 5448
all 5449
all 5450
all 5451
all 5452
= 2554 4893
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
imp 4891 5458
imp 5459 89
= 2554 4908
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 4906 5465
imp 5466 89
v n16
= 5468 4923
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
imp 4921 5473
imp 5474 89
= 5468 4938
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 4936 5480
imp 5481 89
imp 5482 4504
imp 5475 5483
imp 3592 5484
all 5485
all 5486
all 5487
imp 5488 4955
imp 5467 5489
imp 5460 5490
all 5491
all 5492
all 5493
all 5494
all 5495
spec 4964 673 4982
spec 5496 255 5497
spec 5453 142 5498
spec 5382 127 5499
spec 5276 17 5500
spec 5199 5 5501
spec 5057 1 5502
mp 4900 5503 4982
mp 4915 5504 4982
mp 4951 5505 4982
mp 3588 5506 4982
mp 351 5507 4982
mp 3644 5508 4982
mp 3836 5509 4982
intro 5510
intro 5511
intro 5512
intro 5513
intro 5514
intro 5515
gen 5516
gen 5517
gen 5518
gen 5519
gen 5520
gen 5521
gen 5522
mp 4978 4984 5523
intro 5524
mp 4981 4983 5525
intro 5526
intro 5527
mp 3836 5528 4982
intro 5529
imp 4874 119
imp 4855 5531
imp 2354 5532
all 5533
all 5534
all 5535
imp 592 2232
imp 931 5537
spec 1640 5 4982
spec 5538 1 5539
imp 2552 1233
imp 4836 2586
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 2596 1433
imp 1427 5547
imp 5548 89
imp 5546 5549
imp 5550 89
imp 5551 89
imp 5541 5552
imp 5553 89
imp 5554 89
imp 4825 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 4875
imp 2354 5561
all 5562
all 5563
all 5564
imp 5565 931
imp 207 5566
imp 1234 5567
spec 4884 5 4982
spec 5568 1 5569
mp 1702 5570 4982
mp 207 5571 4982
imp 2232 136
spec 125 5 4982
spec 5573 1 5574
= 1 142
imp 2348 5576
imp 548 5577
all 5578
imp 5579 89
imp 1427 5580
imp 5581 89
imp 1348 1350
imp 1323 2586
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 2596 1288
imp 1248 5589
imp 5590 89
imp 5588 5591
imp 5592 89
imp 5593 89
imp 2553 5594
imp 5595 89
imp 5596 89
imp 5583 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 1279 2634
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 2524 1288
imp 1248 5608
imp 5609 89
imp 5607 5610
imp 5611 89
imp 5612 89
imp 4244 5613
imp 5614 89
imp 5615 89
imp 2316 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5621 2232
imp 5602 5622
imp 5582 5623
imp 3208 1233
imp 2439 3263
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 3273 1598
imp 1552 5631
imp 5632 89
imp 5630 5633
imp 5634 89
imp 5635 89
imp 5625 5636
imp 5637 89
imp 5638 89
imp 2424 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 2552 1415
imp 1586 2586
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 2596 1598
imp 1552 5651
imp 5652 89
imp 5650 5653
imp 5654 89
imp 5655 89
imp 5645 5656
imp 5657 89
imp 5658 89
imp 1571 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5664 119
imp 5644 5665
imp 2423 5666
all 5667
imp 4718 1233
= 64 810
imp 5670 89
imp 4836 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 4718 89
imp 5677 1433
imp 1427 5678
imp 5679 89
imp 5676 5680
imp 5681 89
imp 5682 89
imp 5669 5683
imp 5684 89
imp 5685 89
imp 4825 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 1224 3263
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
imp 3273 1433
imp 1427 5697
imp 5698 89
imp 5696 5699
imp 5700 89
imp 5701 89
imp 4388 5702
imp 5703 89
imp 5704 89
imp 1416 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5710 119
imp 5691 5711
imp 2354 5712
all 5713
all 5714
spec 5715 17 4982
spec 5668 5 5716
spec 5624 1 5717
mp 2354 5718 4982
mp 4855 5719 4982
mp 4874 5720 4982
mp 119 5575 5721
intro 5722
intro 5723
intro 5724
gen 5725
gen 5726
gen 5727
mp 4880 5572 5728
mp 927 5540 5729
imp 4836 1588
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5735 4863
imp 5736 89
imp 5737 89
imp 2425 5738
imp 5739 89
imp 5740 89
imp 4825 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 1224 2634
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5751 4844
imp 5752 89
imp 5753 89
imp 4244 5754
imp 5755 89
imp 5756 89
imp 1416 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
imp 5762 123
imp 5746 5763
imp 2354 5764
all 5765
all 5766
all 5767
spec 4884 1 4982
spec 4883 5 5769
mp 207 5770 4982
mp 1702 5771 4982
imp 1378 2586
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5777 5591
imp 5778 89
imp 5779 89
imp 5541 5780
imp 5781 89
imp 5782 89
imp 1349 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 5621 119
imp 5788 5789
imp 5582 5790
spec 5668 1 5716
spec 5791 5 5792
mp 2354 5793 4982
mp 5762 5794 4982
mp 5746 5795 4982
refl 1
law 5797
subst 3823 1 5 5796 5798
mp 119 5575 5799
intro 5800
intro 5801
intro 5802
gen 5803
gen 5804
gen 5805
mp 5768 5772 5806
mp 480 5730 5807
intro 5808
imp 2552 206
= 371 680
imp 5811 89
all 5812
imp 5813 89
= 8 777
imp 5815 89
all 5816
imp 5817 89
+ 3234 1
= 5819 398
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
imp 5818 5824
imp 5825 89
imp 5826 89
imp 1129 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5814 5832
imp 1427 5833
imp 5834 89
imp 5810 5835
imp 5836 89
imp 5837 89
imp 3445 5838
imp 5839 89
imp 5840 89
all 5841
= 752 937
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
imp 476 5847
imp 5848 89
imp 5849 89
imp 3537 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 437 5855
imp 1248 5856
imp 5857 89
imp 1784 5858
imp 5859 89
imp 5860 89
imp 3523 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
spec 1978 17 4982
spec 5866 255 5867
= 127 1
imp 1378 2634
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 5610
imp 5875 89
imp 5876 89
imp 2618 5877
imp 5878 89
imp 5879 89
imp 1349 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
= 752 1249
imp 5886 89
all 5887
imp 5888 89
= 1511 0
imp 5890 1415
= 371 2823
imp 5892 89
all 5893
imp 5894 89
= 8 2554
imp 5896 89
all 5897
imp 5898 89
s 2554
+ 5900 1
= 5901 4434
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
imp 5899 5906
imp 5907 89
imp 5908 89
imp 4427 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5895 5914
imp 4392 5915
imp 5916 89
imp 5891 5917
imp 5918 89
imp 5919 89
imp 4387 5920
imp 5921 89
imp 5922 4490
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 4382 5930
imp 5931 4502
imp 5932 89
imp 5333 5933
imp 5318 5934
imp 5889 5935
all 5936
all 5937
all 5938
* 1296 1249
s 5940
= 3396 5941
imp 5942 89
all 5943
imp 5944 89
* 1 5941
+ 5946 255
= 1511 5947
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
imp 5945 5952
imp 5953 89
= 4433 937
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
imp 4431 5959
imp 5960 89
imp 5961 89
imp 1279 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 4396 5967
imp 1248 5968
imp 5969 89
imp 4388 5970
imp 5971 89
imp 5972 89
imp 2316 5973
imp 5974 89
+ 876 1
* 3234 1511
s 5977
= 5976 5978
imp 5979 89
all 5980
imp 5981 89
* 1 5978
+ 5983 673
= 2823 5984
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
imp 5982 5989
imp 5990 89
= 752 1511
imp 5992 89
all 5993
imp 5994 89
= 2823 0
imp 5996 1415
= 371 2554
imp 5998 89
all 5999
imp 6000 89
= 8 3214
imp 6002 89
all 6003
imp 6004 89
s 3214
+ 6006 1
= 6007 4434
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
imp 6005 6012
imp 6013 89
imp 6014 89
imp 4427 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6001 6020
imp 4392 6021
imp 6022 89
imp 5997 6023
imp 6024 89
imp 6025 89
imp 4387 6026
imp 6027 89
imp 6028 4490
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 4382 6036
imp 6037 4502
imp 6038 89
imp 5440 6039
imp 5425 6040
imp 5995 6041
all 6042
all 6043
all 6044
imp 5664 3823
imp 6045 6046
imp 5991 6047
imp 5397 6048
imp 5975 6049
imp 2423 6050
= 4728 845
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
imp 4727 6056
imp 6057 89
imp 6058 89
imp 1586 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 4723 6064
imp 1552 6065
imp 6066 89
imp 4719 6067
imp 6068 89
imp 6069 89
imp 1571 6070
imp 6071 89
* 51 2823
s 6073
= 378 6074
imp 6075 89
all 6076
imp 6077 89
* 1 6074
+ 6079 51
= 2554 6080
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 6078 6085
imp 6086 89
+ 1296 1
* 4432 2823
s 6089
= 6088 6090
imp 6091 89
all 6092
imp 6093 89
* 1 6090
+ 6095 680
= 2554 6096
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
imp 6094 6101
imp 6102 89
= 752 2823
imp 6104 89
all 6105
imp 6106 89
* 276 5416
s 6108
= 184 6109
imp 6110 89
all 6111
imp 6112 89
* 1 6109
+ 6114 17
= 5468 6115
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
imp 6113 6120
imp 6121 89
* 1907 5416
s 6123
= 7 6124
imp 6125 89
all 6126
imp 6127 89
* 1 6124
+ 6129 5
= 5468 6130
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
imp 6128 6135
imp 6136 89
= 2554 0
imp 6138 1415
= 371 3214
imp 6140 89
all 6141
imp 6142 89
= 8 5416
imp 6144 89
all 6145
imp 6146 89
s 5416
+ 6148 1
= 6149 4434
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
imp 6147 6154
imp 6155 89
imp 6156 89
imp 4427 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6143 6162
imp 4392 6163
imp 6164 89
imp 6139 6165
imp 6166 89
imp 6167 89
imp 4387 6168
imp 6169 89
imp 6170 4490
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 4382 6178
imp 6179 4502
imp 6180 89
imp 6137 6181
imp 6122 6182
imp 6107 6183
all 6184
all 6185
all 6186
imp 3050 3263
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 3273 2902
imp 2511 6193
imp 6194 89
imp 6192 6195
imp 6196 89
imp 6197 89
imp 4388 6198
imp 6199 89
imp 6200 89
imp 3036 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6206 3823
imp 6187 6207
imp 6103 6208
imp 6087 6209
imp 6072 6210
imp 3573 6211
all 6212
= 5133 1012
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
imp 5131 6218
imp 6219 89
imp 6220 89
imp 3050 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 5127 6226
imp 2511 6227
imp 6228 89
imp 5123 6229
imp 6230 89
imp 6231 89
imp 3036 6232
imp 6233 89
* 51 2554
s 6235
= 378 6236
imp 6237 89
all 6238
imp 6239 89
* 1 6236
+ 6241 51
= 3214 6242
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 6240 6247
imp 6248 89
* 4397 2554
s 6250
= 752 6251
imp 6252 89
all 6253
imp 6254 89
* 1 6251
+ 6256 127
= 3214 6257
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
imp 6255 6262
imp 6263 89
= 752 2554
imp 6265 89
all 6266
imp 6267 89
* 276 5468
s 6269
= 184 6270
imp 6271 89
all 6272
imp 6273 89
v n17
* 1 6270
+ 6276 17
= 6275 6277
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
imp 6274 6282
imp 6283 89
* 1907 5468
s 6285
= 7 6286
imp 6287 89
all 6288
imp 6289 89
* 1 6286
+ 6291 5
= 6275 6292
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
imp 6290 6297
imp 6298 89
= 3214 0
imp 6300 1415
= 371 5416
imp 6302 89
all 6303
imp 6304 89
= 8 5468
imp 6306 89
all 6307
imp 6308 89
s 5468
+ 6310 1
= 6311 4434
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
imp 6309 6316
imp 6317 89
imp 6318 89
imp 4427 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 6305 6324
imp 4392 6325
imp 6326 89
imp 6301 6327
imp 6328 89
imp 6329 89
imp 4387 6330
imp 6331 89
imp 6332 4490
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 4382 6340
imp 6341 4502
imp 6342 89
imp 6299 6343
imp 6284 6344
imp 6268 6345
all 6346
all 6347
all 6348
imp 6349 3824
imp 6264 6350
imp 6249 6351
imp 6234 6352
imp 2522 6353
all 6354
all 6355
= 3396 1100
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
imp 3395 6361
imp 6362 89
imp 6363 89
imp 2668 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 540 6369
imp 2595 6370
imp 6371 89
imp 2357 6372
imp 6373 89
imp 6374 89
imp 2654 6375
imp 6376 89
* 51 3214
s 6378
= 378 6379
imp 6380 89
all 6381
imp 6382 89
* 1 6379
+ 6384 51
= 5416 6385
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
imp 6383 6390
imp 6391 89
* 253 3214
s 6393
= 752 6394
imp 6395 89
all 6396
imp 6397 89
* 1 6394
+ 6399 127
= 5416 6400
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
imp 6398 6405
imp 6406 89
* 276 6275
s 6408
= 184 6409
imp 6410 89
all 6411
imp 6412 89
v n18
* 1 6409
+ 6415 17
= 6414 6416
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
imp 6413 6421
imp 6422 89
* 1907 6275
s 6424
= 7 6425
imp 6426 89
all 6427
imp 6428 89
* 1 6425
+ 6430 5
= 6414 6431
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
imp 6429 6436
imp 6437 89
imp 6438 4760
imp 6423 6439
imp 3765 6440
all 6441
all 6442
all 6443
imp 3206 1415
imp 1011 3230
all 6446
all 6447
imp 6448 1046
imp 6449 89
imp 6450 89
imp 393 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
imp 6459 2359
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 1387 3279
imp 3272 6465
imp 6466 89
imp 6464 6467
imp 6468 89
imp 6469 89
imp 2357 6470
imp 6471 89
imp 6472 89
imp 6445 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
imp 6478 3823
imp 6444 6479
imp 6407 6480
imp 6392 6481
imp 6377 6482
imp 3184 6483
all 6484
all 6485
all 6486
= 59 1249
imp 6488 89
all 6489
imp 6490 89
= 1 810
imp 2348 6492
imp 6491 6493
all 6494
imp 6495 89
imp 3272 6496
imp 6497 89
= 3396 1250
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
imp 3395 6503
imp 6504 89
imp 6505 89
imp 6459 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 540 6511
imp 3272 6512
imp 6513 89
imp 2357 6514
imp 6515 89
imp 6516 89
imp 6445 6517
imp 6518 89
= 5468 3739
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
imp 3737 6524
imp 6525 89
= 5468 3754
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
imp 3752 6531
imp 6532 89
v n19
= 6534 3773
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
imp 3771 6539
imp 6540 89
= 6534 3788
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 3786 6546
imp 6547 89
imp 6548 4760
imp 6541 6549
imp 3765 6550
all 6551
all 6552
all 6553
+ 1249 1
= 6555 51
imp 6556 89
all 6557
imp 6558 89
imp 6559 1415
* 5 5416
s 6561
+ 6562 1
= 6563 403
imp 6564 89
all 6565
imp 6566 89
+ 408 6561
= 142 6568
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
imp 6567 6573
imp 6574 89
imp 322 6575
imp 1011 6576
all 6577
all 6578
imp 6579 1046
imp 6580 89
imp 6581 89
imp 393 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 6590 2359
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
= 378 1249
imp 6596 89
all 6597
imp 6598 89
* 1249 1
= 6600 5
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
imp 1387 6605
imp 6599 6606
imp 6607 89
imp 6595 6608
imp 6609 89
imp 6610 89
imp 2357 6611
imp 6612 89
imp 6613 89
imp 6560 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6619 3823
imp 6554 6620
imp 6533 6621
imp 6526 6622
imp 6519 6623
imp 6498 6624
all 6625
all 6626
all 6627
all 6628
= 59 1511
imp 6630 89
all 6631
imp 6632 89
= 1 1249
imp 2348 6634
imp 6633 6635
all 6636
imp 6637 89
imp 6599 6638
imp 6639 89
= 3396 1512
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 3395 6645
imp 6646 89
imp 6647 89
imp 6590 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 540 6653
imp 6599 6654
imp 6655 89
imp 2357 6656
imp 6657 89
imp 6658 89
imp 6560 6659
imp 6660 89
+ 1511 1
= 6662 51
imp 6663 89
all 6664
imp 6665 89
imp 6666 1415
* 5 5468
s 6668
+ 6669 1
= 6670 403
imp 6671 89
all 6672
imp 6673 89
+ 408 6668
= 142 6675
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
imp 6674 6680
imp 6681 89
imp 322 6682
imp 1011 6683
all 6684
all 6685
imp 6686 1046
imp 6687 89
imp 6688 89
imp 393 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 6697 2359
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
= 378 1511
imp 6703 89
all 6704
imp 6705 89
* 1511 1
= 6707 5
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
imp 1387 6712
imp 6706 6713
imp 6714 89
imp 6702 6715
imp 6716 89
imp 6717 89
imp 2357 6718
imp 6719 89
imp 6720 89
imp 6667 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 6726 3823
imp 4766 6727
imp 3761 6728
imp 3746 6729
imp 6661 6730
imp 6640 6731
all 6732
all 6733
all 6734
all 6735
all 6736
spec 4777 127 4982
spec 6737 1249 6738
spec 6629 810 6739
spec 6487 673 6740
spec 6356 142 6741
spec 6213 1 6742
spec 6051 5 6743
mp 5582 6744 4982
mp 5840 6745 4982
mp 5291 6746 4982
mp 5954 6747 4982
mp 5939 6748 4982
mp 5885 6749 4982
refl 5
law 6751
subst 2025 5 1 6750 6752
imp 5121 3638
imp 5106 6754
imp 5889 6755
all 6756
all 6757
all 6758
* 1296 777
s 6760
= 5976 6761
imp 6762 89
all 6763
imp 6764 89
* 1 6761
+ 6766 673
= 810 6767
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
imp 6765 6772
imp 6773 89
* 3234 810
s 6775
= 6088 6776
imp 6777 89
all 6778
imp 6779 89
* 1 6776
+ 6781 680
= 1249 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6780 6787
imp 6788 89
imp 5256 3638
imp 5241 6790
imp 5995 6791
all 6792
all 6793
all 6794
imp 1586 3263
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 6800 5633
imp 6801 89
imp 6802 89
imp 4388 6803
imp 6804 89
imp 6805 89
imp 1571 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6811 3823
imp 5975 6812
imp 6795 6813
imp 6789 6814
imp 5214 6815
imp 2423 6816
* 4432 1249
s 6818
= 5819 6819
imp 6820 89
all 6821
imp 6822 89
* 1 6819
+ 6824 777
= 1511 6825
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
imp 6823 6830
imp 6831 89
imp 5333 3638
imp 5318 6833
imp 6107 6834
all 6835
all 6836
all 6837
imp 3050 5671
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 5677 2902
imp 2511 6844
imp 6845 89
imp 6843 6846
imp 6847 89
imp 6848 89
imp 4719 6849
imp 6850 89
imp 6851 89
imp 3036 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 6857 3823
imp 6072 6858
imp 6838 6859
imp 6832 6860
imp 5291 6861
imp 3573 6862
all 6863
* 4397 1511
s 6865
= 752 6866
imp 6867 89
all 6868
imp 6869 89
* 1 6866
+ 6871 127
= 2823 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
imp 6870 6877
imp 6878 89
imp 5440 3638
imp 5425 6880
imp 6268 6881
all 6882
all 6883
all 6884
imp 6234 3824
imp 6885 6886
imp 6879 6887
imp 5397 6888
imp 2522 6889
all 6890
all 6891
* 253 2823
s 6893
= 752 6894
imp 6895 89
all 6896
imp 6897 89
* 1 6894
+ 6899 127
= 2554 6900
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
imp 6898 6905
imp 6906 89
imp 6137 3638
imp 6122 6908
imp 3765 6909
all 6910
all 6911
all 6912
imp 6377 6479
imp 6913 6914
imp 6907 6915
imp 6087 6916
imp 3184 6917
all 6918
all 6919
all 6920
= 3214 3739
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
imp 3737 6926
imp 6927 89
= 3214 3754
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 3752 6933
imp 6934 89
= 6275 3773
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
imp 3771 6940
imp 6941 89
= 6275 3788
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
imp 3786 6947
imp 6948 89
imp 6949 3638
imp 6942 6950
imp 3765 6951
all 6952
all 6953
all 6954
imp 6519 6620
imp 6955 6956
imp 6935 6957
imp 6928 6958
imp 6498 6959
all 6960
all 6961
all 6962
all 6963
imp 6661 6727
imp 3801 6965
imp 3761 6966
imp 3746 6967
imp 6640 6968
all 6969
all 6970
all 6971
all 6972
all 6973
spec 3835 127 4982
spec 6974 777 6975
spec 6964 680 6976
spec 6921 673 6977
spec 6892 255 6978
spec 6864 1 6979
spec 6817 17 6980
mp 5582 6981 4982
mp 5072 6982 4982
mp 6774 6983 4982
mp 6759 6984 4982
mp 5840 6985 4982
mp 5602 6986 4982
subst 5869 1 5 6753 6987
mp 37 4982 6988
intro 6989
gen 6990
mp 5842 5868 6991
intro 6992
dne 6993
intro 6994
intro 6995
intro 6996
gen 6997
gen 6998
gen 6999
mp 5536 5809 7000
intro 7001
= 378 51
imp 7003 89
all 7004
imp 7005 89
imp 7006 206
imp 1350 206
* 5 377
s 7009
+ 7010 1
= 7011 403
imp 7012 89
all 7013
imp 7014 89
+ 408 7009
= 142 7016
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
imp 7015 7021
imp 7022 89
imp 322 7023
imp 770 7024
all 7025
all 7026
imp 7027 864
imp 7028 89
imp 7029 89
imp 393 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
= 3396 7009
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 3395 7043
imp 7044 89
imp 7045 89
imp 7038 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 540 7051
imp 4706 7052
imp 7053 89
imp 7008 7054
imp 7055 89
imp 7056 89
imp 7007 7057
imp 7058 89
imp 7059 89
all 7060
= 752 7009
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
imp 476 7066
imp 7067 89
imp 7068 89
imp 7038 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 437 7074
imp 4706 7075
imp 7076 89
imp 1784 7077
imp 7078 89
imp 7079 89
imp 7007 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
spec 1978 377 4982
spec 7085 17 7086
imp 7006 1415
imp 1011 7024
all 7089
all 7090
imp 7091 1046
imp 7092 89
imp 7093 89
imp 393 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 7102 2359
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
* 377 1
= 7108 5
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 1387 7113
imp 4706 7114
imp 7115 89
imp 7107 7116
imp 7117 89
imp 7118 89
imp 2357 7119
imp 7120 89
imp 7121 89
imp 7088 7122
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
imp 1248 3823
= 3396 377
imp 7129 89
all 7130
imp 7131 89
imp 7132 206
imp 7133 89
imp 7128 7134
imp 7135 89
imp 7127 7136
all 7137
imp 7138 89
imp 1702 7139
= 184 5001
imp 7141 89
all 7142
imp 7143 89
+ 5006 17
= 777 7145
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
imp 7144 7150
imp 7151 89
imp 1509 206
= 8 673
imp 7154 89
all 7155
imp 7156 89
= 5976 7009
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
imp 7157 7162
imp 7163 89
imp 7164 89
imp 7038 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 3382 7170
imp 4706 7171
imp 7172 89
imp 7153 7173
imp 7174 89
imp 7175 89
imp 7007 7176
imp 7177 89
= 752 5074
imp 7179 89
all 7180
imp 7181 89
+ 5079 127
= 810 7183
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
imp 7182 7188
imp 7189 89
imp 7102 1588
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 1553 7113
imp 4706 7196
imp 7197 89
imp 7195 7198
imp 7199 89
imp 7200 89
imp 1572 7201
imp 7202 89
imp 7203 89
imp 7088 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
imp 1552 3823
= 5976 377
imp 7211 89
all 7212
imp 7213 89
imp 7214 206
imp 7215 89
imp 7210 7216
imp 7217 89
imp 7209 7218
all 7219
imp 7220 89
imp 1234 7221
imp 7222 89
imp 5171 7223
imp 7190 7224
imp 5072 7225
imp 7178 7226
imp 4717 7227
imp 2523 206
= 371 673
imp 7230 89
all 7231
imp 7232 89
= 8 680
imp 7234 89
all 7235
imp 7236 89
= 6088 7009
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
imp 7237 7242
imp 7243 89
imp 7244 89
imp 7038 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
imp 7233 7250
imp 4706 7251
imp 7252 89
imp 7229 7253
imp 7254 89
imp 7255 89
imp 7007 7256
imp 7257 89
* 876 810
s 7259
= 184 7260
imp 7261 89
all 7262
imp 7263 89
* 1 7260
+ 7265 17
= 1249 7266
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
imp 7264 7271
imp 7272 89
= 752 810
imp 7274 89
all 7275
imp 7276 89
= 1249 0
imp 7278 1415
= 371 1511
imp 7280 89
all 7281
imp 7282 89
= 8 2823
imp 7284 89
all 7285
imp 7286 89
s 2823
+ 7288 1
= 7289 4434
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
imp 7287 7294
imp 7295 89
imp 7296 89
imp 4427 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 7283 7302
imp 4392 7303
imp 7304 89
imp 7279 7305
imp 7306 89
imp 7307 89
imp 4387 7308
imp 7309 89
imp 7310 4490
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 4382 7318
imp 7319 4502
imp 7320 89
imp 5256 7321
imp 5241 7322
imp 7277 7323
all 7324
all 7325
all 7326
imp 2511 3823
= 6088 377
imp 7329 89
all 7330
imp 7331 89
imp 7332 206
imp 7333 89
imp 7328 7334
imp 7335 89
imp 7127 7336
all 7337
imp 7338 89
imp 1702 7339
imp 7340 89
imp 7327 7341
imp 7273 7342
imp 5214 7343
imp 7258 7344
imp 4717 7345
all 7346
= 254 7009
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
imp 544 7352
imp 7353 89
imp 7354 89
imp 7038 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
imp 654 7360
imp 4706 7361
imp 7362 89
imp 3095 7363
imp 7364 89
imp 7365 89
imp 7007 7366
imp 7367 89
imp 1427 3823
= 254 377
imp 7370 89
all 7371
imp 7372 89
imp 7373 206
imp 7374 89
imp 7369 7375
imp 7376 89
imp 7127 7377
all 7378
imp 7379 89
imp 1702 7380
imp 7381 89
imp 5339 7382
imp 5029 7383
imp 5291 7384
imp 7368 7385
imp 4717 7386
all 7387
all 7388
= 2823 3581
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
imp 3579 7394
imp 7395 89
= 2823 344
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
imp 342 7401
imp 7402 89
= 5416 3600
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
imp 3598 7408
imp 7409 89
= 5416 3615
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
imp 3613 7415
imp 7416 89
imp 7417 4504
imp 7410 7418
imp 3592 7419
all 7420
all 7421
all 7422
imp 7423 7382
imp 7403 7424
imp 7396 7425
imp 7368 7426
imp 4717 7427
all 7428
all 7429
all 7430
imp 4510 7382
imp 351 7432
imp 3588 7433
imp 7368 7434
imp 4717 7435
all 7436
all 7437
all 7438
all 7439
spec 4538 377 4982
spec 7440 680 7441
spec 7431 673 7442
spec 7389 127 7443
spec 7347 5 7444
spec 7228 1 7445
mp 4717 7446 4982
mp 7059 7447 4982
mp 4999 7448 4982
mp 7152 7449 4982
mp 5050 7450 4982
mp 1702 4982 4982
intro 7452
intro 7453
mp 7140 7451 7454
intro 7455
dne 7456
mp 1702 4982 7457
intro 7458
gen 7459
mp 7061 7087 7460
intro 7461
dne 7462
mp 207 7002 7463
intro 7464
imp 4037 1367
imp 7466 89
imp 7467 89
imp 393 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
all 7477
spec 3916 17 4982
= 0 17
= 0 1
imp 7481 89
imp 441 7482
spec 204 0 4982
spec 7483 17 7484
= 254 5173
imp 7486 89
all 7487
imp 7488 89
+ 5178 142
= 680 7490
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 7489 7495
imp 7496 89
imp 1292 3852
all 7498
all 7499
imp 7500 1312
imp 7501 89
imp 7502 89
imp 393 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7511 540
imp 5192 7512
imp 7497 7513
imp 4900 7514
* 876 680
s 7516
= 184 7517
imp 7518 89
all 7519
imp 7520 89
* 1 7517
+ 7522 17
= 777 7523
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
imp 7521 7528
imp 7529 89
imp 7277 5264
all 7531
all 7532
all 7533
imp 3213 3852
all 7535
all 7536
imp 7537 3250
imp 7538 89
imp 7539 89
imp 393 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
imp 7548 437
imp 7534 7549
imp 7530 7550
imp 4999 7551
all 7552
imp 3592 6755
all 7554
all 7555
all 7556
imp 7557 4070
imp 3780 7558
imp 5072 7559
all 7560
all 7561
= 1249 3581
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
imp 3579 7567
imp 7568 89
= 1249 344
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
imp 342 7574
imp 7575 89
= 2554 3600
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
imp 3598 7581
imp 7582 89
= 2554 3615
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
imp 3613 7588
imp 7589 89
imp 7590 3638
imp 7583 7591
imp 3592 7592
all 7593
all 7594
all 7595
imp 7596 4070
imp 7576 7597
imp 7569 7598
all 7599
all 7600
all 7601
spec 4077 255 4982
spec 7602 142 7603
spec 7562 127 7604
spec 7553 17 7605
spec 7515 1 7606
mp 3746 7607 4982
mp 3761 7608 4982
mp 3801 7609 4982
mp 7476 7610 4982
mp 654 7485 7611
refl 17
law 7613
subst 2006 17 0 4982 7614
mp 7480 7612 7615
intro 7616
mp 1234 4982 7617
intro 7618
gen 7619
mp 7478 7479 7620
intro 7621
dne 7622
mp 1702 7465 7623
intro 7624
intro 7625
intro 7626
intro 7627
intro 7628
intro 7629
intro 7630
gen 7631
gen 7632
gen 7633
gen 7634
gen 7635
gen 7636
gen 7637
mp 4965 5530 7638
intro 7639
imp 548 2044
all 7641
imp 7642 89
imp 480 7643
imp 7644 89
imp 7645 89
imp 658 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
spec 2308 5 4982
spec 7651 1 7652
imp 2294 658
imp 2416 2044
all 7655
imp 7656 89
imp 480 7657
imp 7658 89
imp 7659 89
imp 548 7660
imp 7661 89
imp 7662 548
all 7663
spec 2312 17 4982
spec 7664 5 7665
spec 7654 1 7666
mp 2052 7667 4982
spec 4784 1 4982
= 5 127
imp 2416 2160
all 7671
imp 7672 89
imp 658 7673
imp 7674 89
imp 7675 89
imp 548 7676
imp 7677 89
imp 7678 658
imp 2536 2044
all 7680
imp 7681 89
imp 480 7682
imp 7683 89
imp 7684 89
imp 2416 7685
imp 7686 89
imp 7687 480
all 7688
spec 4788 127 4982
spec 7689 17 7690
spec 7679 5 7691
mp 2502 7692 4982
subst 658 5 127 4982 7693
mp 2150 4982 7694
intro 7695
* 5 51
* 17 51
= 7698 1
= 7698 70
subst 3823 1 51 4982 5798
refl 7697
law 7702
subst 7700 51 1 7701 7703
subst 7699 59 127 4982 7704
= 1 7698
spec 53 5 4982
subst 7706 7697 5 7707 7703
subst 2232 7697 127 7705 7708
mp 7670 7696 7709
intro 7710
mp 2348 7669 7711
= 1283 142
imp 7713 89
all 7714
imp 7715 89
imp 1057 2586
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
imp 2596 1482
imp 1480 7722
imp 7723 89
imp 7721 7724
imp 7725 89
imp 7726 89
imp 5645 7727
imp 7728 89
imp 7729 89
imp 1467 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
all 7736
spec 1736 1 4982
spec 1735 142 7738
imp 1224 2586
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
imp 7744 5549
imp 7745 89
imp 7746 89
imp 5645 7747
imp 7748 89
imp 7749 89
imp 1416 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
all 7756
imp 2335 89
all 7758
imp 7759 89
spec 1736 5 4982
spec 7760 142 7761
= 2861 673
imp 7763 89
all 7764
imp 7765 89
imp 1279 2586
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
imp 7771 5591
imp 7772 89
imp 7773 89
imp 5645 7774
imp 7775 89
imp 7776 89
imp 2316 7777
imp 7778 89
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
all 7783
imp 4316 89
all 7785
imp 7786 89
spec 1736 17 4982
spec 7787 142 7788
= 2597 680
imp 7790 89
all 7791
imp 7792 89
imp 5664 89
all 7794
imp 4189 89
all 7796
imp 7797 89
spec 1736 127 4982
spec 7798 142 7799
= 3274 777
imp 7801 89
all 7802
imp 7803 89
spec 196 0 4982
imp 123 441
imp 437 7806
all 7807
spec 140 51 4982
spec 7808 1 7809
spec 7807 0 7810
imp 6206 441
imp 4793 1265
all 7813
all 7814
imp 7815 4812
imp 7816 89
imp 7817 89
imp 393 7818
imp 7819 89
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
imp 7826 2536
all 7827
all 7812
imp 7828 7829
imp 7829 7828
imp 7831 89
imp 7830 7832
imp 3659 2515
all 7834
imp 2668 5671
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 5677 2602
imp 2595 7841
imp 7842 89
imp 7840 7843
imp 7844 89
imp 7845 89
imp 4719 7846
imp 7847 89
imp 7848 89
imp 2654 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 7854 123
all 7855
imp 7835 7856
imp 7856 7835
imp 7858 89
imp 7857 7859
imp 7860 89
imp 2596 7861
imp 3573 7862
imp 770 2839
all 7864
all 7865
imp 7866 864
imp 7867 89
imp 7868 89
imp 393 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 7877 592
all 7878
imp 6478 123
all 7880
imp 7879 7881
imp 7881 7879
imp 7883 89
imp 7882 7884
imp 7885 89
imp 1702 7886
imp 2522 7887
all 7888
spec 2389 142 4982
spec 7889 255 7890
spec 7863 51 7891
mp 2423 7892 4982
mp 2524 7893 4982
mp 7830 4982 4982
intro 7895
intro 7896
mp 7833 7894 7897
intro 7898
dne 7899
= 5819 4798
imp 7901 89
all 7902
imp 7903 89
+ 4803 777
= 17 7905
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
imp 7904 7910
imp 7911 89
imp 7912 89
imp 7815 7913
imp 7914 89
imp 7915 89
imp 393 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 4793 1527
all 7925
all 7926
= 254 4798
imp 7928 89
all 7929
imp 7930 89
+ 4803 142
= 17 7932
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
imp 7931 7937
imp 7938 89
imp 7939 89
imp 7927 7940
imp 7941 89
imp 7942 89
imp 393 7943
imp 7944 89
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 7927 4812
imp 7952 89
imp 7953 89
imp 393 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
imp 7962 119
imp 7951 7963
imp 4793 2839
all 7965
all 7966
imp 7967 7940
imp 7968 89
imp 7969 89
imp 393 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 7967 4812
imp 7979 89
imp 7980 89
imp 393 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7989 119
imp 7978 7990
all 7991
imp 2657 1082
imp 7993 89
imp 7994 89
imp 393 7995
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 2668 119
imp 8003 8004
all 8005
all 8006
spec 1098 255 4982
spec 8007 51 8008
spec 7992 1 8009
spec 7964 255 8010
mp 7826 8011 4982
spec 4823 255 4982
mp 7924 8012 8013
subst 3823 1 255 8014 5798
subst 2515 255 1 8015 4982
intro 8016
gen 8017
mp 7828 7900 8018
spec 7812 1 8019
mp 5664 8020 4982
mp 441 7811 8021
spec 125 1 4982
spec 124 0 8023
+ 5 0
= 8 8025
+ 1 0
= 13 8027
imp 8028 1415
spec 46 1 4982
spec 45 0 8030
spec 8029 5 8031
= 18 1
= 142 1
+ 17 0
= 1 8035
add0 5
law 8037
refl 8025
law 8039
subst 8036 8025 5 8038 8040
imp 4718 1350
imp 1541 5671
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 5677 1598
imp 1552 8048
imp 8049 89
imp 8047 8050
imp 8051 89
imp 8052 89
imp 8042 8053
imp 8054 89
imp 8055 89
imp 1508 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 1507 1509
imp 5122 1509
imp 3213 1527
all 8064
all 8065
imp 8066 3250
imp 8067 89
imp 8068 89
imp 393 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
= 64 1249
imp 8078 89
imp 8077 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 5122 89
imp 8085 1598
imp 1552 8086
imp 8087 89
imp 8084 8088
imp 8089 89
imp 8090 89
imp 8063 8091
imp 8092 89
imp 8093 89
imp 8062 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
= 2861 810
imp 8100 89
all 8101
imp 8102 89
= 2861 777
imp 8104 89
all 8105
imp 8106 89
imp 3177 2515
imp 6491 8108
all 8109
imp 8110 89
imp 8107 8111
imp 8112 89
imp 8113 89
imp 8103 8114
imp 8115 89
= 2597 1249
imp 8117 89
all 8118
imp 8119 89
= 2597 810
imp 8121 89
all 8122
imp 8123 89
imp 6491 3177
imp 6633 8125
all 8126
imp 8127 89
imp 8124 8128
imp 8129 89
imp 8130 89
imp 8120 8131
imp 8132 89
imp 2820 2523
imp 7278 2523
= 184 1511
imp 8136 89
all 8137
imp 8138 89
imp 8139 2839
all 8140
all 8141
* 4432 5
s 8143
= 752 8144
imp 8145 89
all 8146
imp 8147 89
* 1 8144
+ 8149 127
= 17 8150
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
imp 8148 8155
imp 8156 89
imp 8157 89
imp 8142 8158
imp 8159 89
imp 8160 89
imp 393 8161
imp 8162 89
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
all 8167
imp 8168 89
= 64 1511
imp 8170 89
imp 8169 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
imp 7278 89
imp 8177 2902
imp 2511 8178
imp 8179 89
imp 8176 8180
imp 8181 89
imp 8182 89
imp 8135 8183
imp 8184 89
imp 8185 89
imp 8134 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 2820 1509
imp 3213 2839
all 8193
all 8194
imp 8195 3250
imp 8196 89
imp 8197 89
imp 393 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
imp 8206 8079
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
imp 8085 2902
imp 2511 8212
imp 8213 89
imp 8211 8214
imp 8215 89
imp 8216 89
imp 8063 8217
imp 8218 89
imp 8219 89
imp 8192 8220
imp 8221 89
imp 8222 89
all 8223
imp 8224 89
= 1344 142
imp 8226 89
all 8227
imp 8228 89
imp 8229 5576
imp 6857 8230
imp 8225 8231
imp 8191 8232
imp 8133 8233
imp 3273 8234
imp 5677 8235
imp 8085 8236
imp 3573 8237
= 3274 1511
imp 8239 89
all 8240
imp 8241 89
= 3274 1249
imp 8243 89
all 8244
imp 8245 89
= 59 2823
imp 8247 89
all 8248
imp 8249 89
imp 6633 6491
imp 8250 8251
all 8252
imp 8253 89
imp 8246 8254
imp 8255 89
imp 8256 89
imp 8242 8257
imp 8258 89
imp 2550 2552
imp 5890 2552
= 184 2823
imp 8262 89
all 8263
imp 8264 89
imp 8265 2570
all 8266
all 8267
* 4397 5
s 8269
= 752 8270
imp 8271 89
all 8272
imp 8273 89
* 1 8270
+ 8275 127
= 17 8276
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
imp 8274 8281
imp 8282 89
imp 8283 89
imp 8268 8284
imp 8285 89
imp 8286 89
imp 393 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
= 64 2823
imp 8296 89
imp 8295 8297
imp 8298 89
imp 8299 89
all 8300
imp 8301 89
imp 5890 89
imp 8303 2602
imp 2595 8304
imp 8305 89
imp 8302 8306
imp 8307 89
imp 8308 89
imp 8261 8309
imp 8310 89
imp 8311 89
imp 8260 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
imp 7278 1233
imp 2632 8171
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
imp 8177 2602
imp 2595 8324
imp 8325 89
imp 8323 8326
imp 8327 89
imp 8328 89
imp 8318 8329
imp 8330 89
imp 8331 89
imp 2617 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
imp 2668 8079
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8085 2602
imp 2595 8343
imp 8344 89
imp 8342 8345
imp 8346 89
imp 8347 89
imp 5123 8348
imp 8349 89
imp 8350 89
imp 2654 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
= 1503 17
imp 8357 89
all 8358
imp 8359 89
imp 8360 2417
imp 8356 8361
imp 8337 8362
imp 8317 8363
imp 8259 8364
imp 5677 8365
imp 8085 8366
imp 8177 8367
imp 2522 8368
all 8369
= 6600 2823
imp 8371 89
all 8372
imp 8373 89
= 6600 1511
imp 8375 89
all 8376
imp 8377 89
= 59 2554
imp 8379 89
all 8380
imp 8381 89
imp 8250 6633
imp 8382 8383
all 8384
imp 8385 89
imp 8378 8386
imp 8387 89
imp 8388 89
imp 8374 8389
imp 8390 89
imp 5996 1350
= 64 2554
imp 8393 89
imp 3308 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
imp 5996 89
imp 8400 3279
imp 3272 8401
imp 8402 89
imp 8399 8403
imp 8404 89
imp 8405 89
imp 8392 8406
imp 8407 89
imp 8408 89
imp 3294 8409
imp 8410 89
imp 8411 89
all 8412
imp 8413 89
imp 5890 1233
imp 3342 8297
imp 8416 89
imp 8417 89
all 8418
imp 8419 89
imp 8303 3279
imp 3272 8421
imp 8422 89
imp 8420 8423
imp 8424 89
imp 8425 89
imp 8415 8426
imp 8427 89
imp 8428 89
imp 3328 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
imp 6459 8171
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
imp 8177 3279
imp 3272 8440
imp 8441 89
imp 8439 8442
imp 8443 89
imp 8444 89
imp 7279 8445
imp 8446 89
imp 8447 89
imp 6445 8448
imp 8449 89
imp 8450 89
all 8451
imp 8452 89
imp 8453 2688
imp 8434 8454
imp 8414 8455
imp 8391 8456
imp 8085 8457
imp 8177 8458
imp 8303 8459
imp 3184 8460
all 8461
all 8462
= 1428 2554
imp 8464 89
all 8465
imp 8466 89
= 1428 2823
imp 8468 89
all 8469
imp 8470 89
= 59 3214
imp 8472 89
all 8473
imp 8474 89
imp 8382 548
imp 8475 8476
all 8477
imp 8478 89
imp 8471 8479
imp 8480 89
imp 8481 89
imp 8467 8482
imp 8483 89
imp 6559 1350
imp 6138 1350
imp 1292 6576
all 8487
all 8488
imp 8489 1312
imp 8490 89
imp 8491 89
imp 393 8492
imp 8493 89
imp 8494 89
all 8495
imp 8496 89
imp 8497 89
all 8498
imp 8499 89
= 64 3214
imp 8501 89
imp 8500 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
imp 6138 89
imp 8508 6605
imp 6599 8509
imp 8510 89
imp 8507 8511
imp 8512 89
imp 8513 89
imp 8486 8514
imp 8515 89
imp 8516 89
imp 8485 8517
imp 8518 89
imp 8519 89
all 8520
imp 8521 89
imp 6559 1233
imp 5996 1233
imp 1180 6576
all 8525
all 8526
imp 8527 1367
imp 8528 89
imp 8529 89
imp 393 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 8538 8394
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 8400 6605
imp 6599 8544
imp 8545 89
imp 8543 8546
imp 8547 89
imp 8548 89
imp 8524 8549
imp 8550 89
imp 8551 89
imp 8523 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
imp 6590 1588
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
imp 1553 6605
imp 6599 8563
imp 8564 89
imp 8562 8565
imp 8566 89
imp 8567 89
imp 1572 8568
imp 8569 89
imp 8570 89
imp 6560 8571
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
imp 8576 2688
imp 8557 8577
imp 8522 8578
imp 8484 8579
imp 1387 8580
imp 8303 8581
imp 8400 8582
imp 6498 8583
all 8584
all 8585
all 8586
= 1428 3214
imp 8588 89
all 8589
imp 8590 89
= 59 5416
imp 8592 89
all 8593
imp 8594 89
imp 8595 2537
all 8596
imp 8597 89
imp 2532 8598
imp 8599 89
imp 8600 89
imp 8591 8601
imp 8602 89
imp 6666 1350
imp 6300 1350
imp 1292 6683
all 8606
all 8607
imp 8608 1312
imp 8609 89
imp 8610 89
imp 393 8611
imp 8612 89
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
= 64 5416
imp 8620 89
imp 8619 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
imp 6300 89
imp 8627 6712
imp 6706 8628
imp 8629 89
imp 8626 8630
imp 8631 89
imp 8632 89
imp 8605 8633
imp 8634 89
imp 8635 89
imp 8604 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 6666 1233
imp 1180 6683
all 8643
all 8644
imp 8645 1367
imp 8646 89
imp 8647 89
imp 393 8648
imp 8649 89
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
imp 8656 2634
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
imp 2524 6712
imp 6706 8662
imp 8663 89
imp 8661 8664
imp 8665 89
imp 8666 89
imp 2618 8667
imp 8668 89
imp 8669 89
imp 8642 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
imp 6697 1588
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
imp 1553 6712
imp 6706 8681
imp 8682 89
imp 8680 8683
imp 8684 89
imp 8685 89
imp 1572 8686
imp 8687 89
imp 8688 89
imp 6667 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
imp 8694 2688
imp 8675 8695
imp 8641 8696
imp 8603 8697
imp 1387 8698
imp 1553 8699
imp 8508 8700
imp 6640 8701
all 8702
all 8703
all 8704
all 8705
= 1 1511
imp 2348 8707
imp 8250 8708
all 8709
imp 8710 89
imp 6706 8711
imp 8712 89
+ 2823 1
= 8714 51
imp 8715 89
all 8716
imp 8717 89
imp 8718 1350
* 5 6275
s 8720
+ 8721 1
= 8722 403
imp 8723 89
all 8724
imp 8725 89
+ 408 8720
= 142 8727
imp 8728 89
all 8729
imp 8730 89
imp 8731 89
imp 8726 8732
imp 8733 89
imp 322 8734
imp 1292 8735
all 8736
all 8737
imp 8738 1312
imp 8739 89
imp 8740 89
imp 393 8741
imp 8742 89
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
imp 8749 2586
imp 8750 89
imp 8751 89
all 8752
imp 8753 89
= 378 2823
imp 8755 89
all 8756
imp 8757 89
* 2823 1
= 8759 5
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
imp 2596 8764
imp 8758 8765
imp 8766 89
imp 8754 8767
imp 8768 89
imp 8769 89
imp 2553 8770
imp 8771 89
imp 8772 89
imp 8719 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 8718 1233
imp 1180 8735
all 8780
all 8781
imp 8782 1367
imp 8783 89
imp 8784 89
imp 393 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
all 8791
imp 8792 89
imp 8793 2634
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 2524 8764
imp 8758 8799
imp 8800 89
imp 8798 8801
imp 8802 89
imp 8803 89
imp 2618 8804
imp 8805 89
imp 8806 89
imp 8779 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
imp 8718 1415
imp 1011 8735
all 8814
all 8815
imp 8816 1046
imp 8817 89
imp 8818 89
imp 393 8819
imp 8820 89
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 8827 1588
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
imp 1553 8764
imp 8758 8833
imp 8834 89
imp 8832 8835
imp 8836 89
imp 8837 89
imp 1572 8838
imp 8839 89
imp 8840 89
imp 8813 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 8846 2688
imp 8812 8847
imp 8778 8848
imp 2545 8849
imp 1387 8850
imp 1553 8851
imp 2524 8852
imp 8713 8853
all 8854
all 8855
all 8856
all 8857
all 8858
spec 2702 142 4982
spec 8859 777 8860
spec 8706 680 8861
spec 8587 673 8862
spec 8463 127 8863
spec 8370 17 8864
spec 8238 5 8865
mp 2423 8866 4982
mp 5677 8867 4982
mp 3273 8868 4982
mp 2596 8869 4982
mp 8116 8870 4982
mp 8099 8871 4982
mp 8061 8872 4982
mp 5644 8873 4982
imp 3050 8079
imp 8875 89
imp 8876 89
all 8877
imp 8878 89
imp 8879 8214
imp 8880 89
imp 8881 89
imp 5123 8882
imp 8883 89
imp 8884 89
imp 3036 8885
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
= 1344 5
imp 8891 89
all 8892
imp 8893 89
imp 8890 8894
imp 8191 8895
imp 3573 8896
imp 2632 8297
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
imp 8902 8306
imp 8903 89
imp 8904 89
imp 8415 8905
imp 8906 89
imp 8907 89
imp 2617 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
imp 2668 8171
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
imp 8918 8326
imp 8919 89
imp 8920 89
imp 7279 8921
imp 8922 89
imp 8923 89
imp 2654 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
imp 8929 123
imp 8913 8930
imp 2522 8931
all 8932
imp 4836 8394
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 8400 1433
imp 1427 8939
imp 8940 89
imp 8938 8941
imp 8942 89
imp 8943 89
imp 8524 8944
imp 8945 89
imp 8946 89
imp 4825 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 1224 8297
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
imp 8303 1433
imp 1427 8958
imp 8959 89
imp 8957 8960
imp 8961 89
imp 8962 89
imp 5891 8963
imp 8964 89
imp 8965 89
imp 1416 8966
imp 8967 89
imp 8968 89
all 8969
imp 8970 89
imp 8971 123
imp 8952 8972
imp 2354 8973
all 8974
all 8975
spec 8976 142 4982
spec 8933 127 8977
spec 8897 17 8978
mp 2423 8979 4982
mp 8099 8980 4982
mp 8061 8981 4982
mp 147 8874 8982
subst 2025 5 127 8983 6752
subst 8034 5 8025 8041 8984
* 680 673
= 8986 0
imp 8987 1509
* 777 680
= 64 8989
imp 8990 89
imp 8077 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
imp 8987 89
imp 8997 1598
imp 1552 8998
imp 8999 89
imp 8996 9000
imp 9001 89
imp 9002 89
imp 8988 9003
imp 9004 89
imp 9005 89
imp 8062 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
= 8989 0
imp 9012 2523
* 810 777
= 64 9014
imp 9015 89
imp 8169 9016
imp 9017 89
imp 9018 89
all 9019
imp 9020 89
imp 9012 89
imp 9022 2902
imp 2511 9023
imp 9024 89
imp 9021 9025
imp 9026 89
imp 9027 89
imp 9013 9028
imp 9029 89
imp 9030 89
imp 8134 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
imp 2853 5671
imp 9037 89
imp 9038 89
all 9039
imp 9040 89
imp 9041 6846
imp 9042 89
imp 9043 89
imp 8042 9044
imp 9045 89
imp 9046 89
imp 2821 9047
imp 9048 89
imp 9049 89
all 9050
imp 9051 89
= 142 25
imp 6206 9053
imp 9052 9054
imp 9036 9055
= 9014 0
imp 9057 2552
* 1249 810
= 64 9059
imp 9060 89
imp 8295 9061
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
imp 9057 89
imp 9067 2602
imp 2595 9068
imp 9069 89
imp 9066 9070
imp 9071 89
imp 9072 89
imp 9058 9073
imp 9074 89
imp 9075 89
imp 8260 9076
imp 9077 89
imp 9078 89
all 9079
imp 9080 89
imp 5122 1233
imp 2632 8079
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 9087 8345
imp 9088 89
imp 9089 89
imp 9082 9090
imp 9091 89
imp 9092 89
imp 2617 9093
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
= 255 8
imp 7854 9099
imp 9098 9100
imp 9081 9101
all 9102
= 9059 0
imp 9104 1350
* 1511 1249
= 64 9106
imp 9107 89
imp 3308 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
imp 9104 89
imp 9114 3279
imp 3272 9115
imp 9116 89
imp 9113 9117
imp 9118 89
imp 9119 89
imp 9105 9120
imp 9121 89
imp 9122 89
imp 3294 9123
imp 9124 89
imp 9125 89
all 9126
imp 9127 89
imp 3342 8171
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
imp 9133 8442
imp 9134 89
imp 9135 89
imp 8318 9136
imp 9137 89
imp 9138 89
imp 3328 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
imp 6459 8079
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
imp 8085 3279
imp 3272 9150
imp 9151 89
imp 9149 9152
imp 9153 89
imp 9154 89
imp 5123 9155
imp 9156 89
imp 9157 89
imp 6445 9158
imp 9159 89
imp 9160 89
all 9161
imp 9162 89
imp 9163 3067
imp 9144 9164
imp 9128 9165
all 9166
all 9167
* 1511 142
= 9169 0
imp 9170 1350
* 2823 255
= 64 9172
imp 9173 89
imp 8500 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 9170 89
imp 9180 6605
imp 6599 9181
imp 9182 89
imp 9179 9183
imp 9184 89
imp 9185 89
imp 9171 9186
imp 9187 89
imp 9188 89
imp 8485 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 8538 8297
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
imp 8303 6605
imp 6599 9200
imp 9201 89
imp 9199 9202
imp 9203 89
imp 9204 89
imp 8415 9205
imp 9206 89
imp 9207 89
imp 8523 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
imp 8576 3067
imp 9213 9214
imp 9194 9215
all 9216
all 9217
all 9218
imp 207 9219
imp 3273 9220
imp 3573 9221
imp 8619 2997
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
imp 2966 6712
imp 6706 9228
imp 9229 89
imp 9227 9230
imp 9231 89
imp 9232 89
imp 2995 9233
imp 9234 89
imp 9235 89
imp 8604 9236
imp 9237 89
imp 9238 89
all 9239
imp 9240 89
imp 8694 3067
imp 8675 9242
imp 9241 9243
all 9244
all 9245
all 9246
imp 207 9247
imp 1702 9248
imp 2522 9249
all 9250
spec 3078 142 4982
spec 9251 673 9252
spec 9222 255 9253
mp 2423 9254 4982
mp 2596 9255 4982
mp 2524 9256 4982
spec 9168 127 9257
spec 9103 5 9258
spec 9056 1 9259
imp 1415 2523
= 64 17
imp 9262 89
imp 8169 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
imp 1702 2902
imp 2511 9269
imp 9270 89
imp 9268 9271
imp 9272 89
imp 9273 89
imp 9261 9274
imp 9275 89
imp 9276 89
imp 8134 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
= 1 8986
refl 2958
law 9284
subst 9283 2958 777 4982 9285
subst 9282 777 2958 9286 4982
mp 9011 9260 9287
mp 5644 9288 4982
mp 5664 9289 4982
refl 127
law 9291
subst 5576 127 8 9290 9292
subst 8033 127 8025 8985 9293
mp 8026 8032 9294
mp 206 8024 9295
mp 1948 8022 9296
mp 1945 7805 9297
intro 9298
dne 9299
mp 7804 4982 9300
intro 9301
gen 9302
mp 7795 7800 9303
intro 9304
dne 9305
mp 7793 4982 9306
intro 9307
gen 9308
mp 7784 7789 9309
intro 9310
dne 9311
mp 7766 4982 9312
intro 9313
gen 9314
mp 7757 7762 9315
intro 9316
dne 9317
mp 3192 4982 9318
intro 9319
gen 9320
mp 7737 7739 9321
intro 9322
dne 9323
intro 9324
mp 480 4982 4982
intro 9326
intro 9327
mp 4779 4982 9328
intro 9329
dne 9330
mp 480 9325 9331
intro 9332
mp 4283 4982 4982
intro 9334
intro 9335
mp 4779 4982 9336
intro 9337
dne 9338
mp 4283 9333 9339
intro 9340
mp 4780 9341 4982
mp 7716 4982 9342
intro 9343
gen 9344
mp 4782 7712 9345
intro 9346
dne 9347
intro 9348
= 69 1
mul0 5
law 9351
= 69 70
refl 59
law 9354
subst 9353 1 0 4982 9355
subst 9350 4127 0 9352 9356
= 1 69
subst 9358 59 127 4982 9355
subst 8034 59 0 9357 9359
mp 1350 4982 9360
intro 9361
mp 207 9349 9362
mp 2150 4982 9363
intro 9364
gen 9365
mp 591 7668 9366
intro 9367
dne 9368
intro 9369
= 48 127
imp 9371 89
all 9372
imp 9373 89
spec 1636 17 4982
subst 658 1 0 4982 7668
mp 9374 9375 9376
mp 1233 4982 9377
intro 9378
mp 207 9370 9379
mp 454 4982 9380
intro 9381
gen 9382
mp 2302 7653 9383
intro 9384
dne 9385
mp 927 4982 9386
intro 9387
mp 927 4982 4982
intro 9389
mp 1619 9388 9390
intro 9391
dne 9392
intro 9393
intro 9394
intro 9395
gen 9396
gen 9397
mp 4885 7640 9398
intro 9399
imp 4793 952
all 9401
all 9402
imp 9403 4812
imp 9404 89
imp 9405 89
imp 393 9406
imp 9407 89
imp 9408 89
all 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
spec 56 1 4982
* 127 142
s 9416
+ 9417 1
= 9418 4798
imp 9419 89
all 9420
imp 9421 89
+ 4803 9416
= 17 9423
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
imp 9422 9428
imp 9429 89
imp 9430 89
imp 9403 9431
imp 9432 89
imp 9433 89
imp 393 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
all 9440
imp 9441 89
imp 979 9442
spec 917 1 4982
spec 916 0 9444
spec 9443 51 9445
spec 432 1 4982
mp 432 9446 9447
subst 9414 55 1 9415 9448
gen 9449
mp 4824 9400 9450
intro 9451
mp 2049 4982 4982
intro 9453
intro 9454
mp 2051 4982 9455
intro 9456
dne 9457
mp 2048 9458 9328
intro 9459
dne 9460
intro 9461
gen 9462
gen 9463
gen 9464
mp 4789 9452 9465
intro 9466
imp 249 4784
all 9468
all 9469
= 7 6
imp 9471 89
all 9472
imp 9473 89
= 7 183
imp 9475 89
all 9476
imp 9477 89
imp 9478 4784
spec 9469 208 4982
spec 9479 1 9480
spec 107 208 4982
mp 9474 9481 9482
gen 9483
intro 9484
all 9479
imp 9469 9486
all 9487
imp 3134 4784
all 9489
ind 9469
spec 196 1 4982
imp 112 201
imp 397 9493
= 752 5
imp 9495 89
all 9496
imp 9497 89
imp 123 9498
imp 3421 9499
all 9500
spec 140 208 4982
spec 9501 0 9502
spec 9494 1 9503
mp 3134 9504 4982
spec 112 1 4982
mp 112 9505 9506
mp 195 9492 9507
intro 9508
dne 9509
intro 9510
gen 9511
mp 9490 9491 9512
spec 4656 1 4982
= 51 1
imp 9515 89
imp 9516 1896
imp 441 9517
spec 225 51 4982
spec 9518 1 9519
imp 7482 441
imp 112 9521
spec 225 0 4982
spec 9522 1 9523
mp 112 9524 9506
refl 0
law 9526
subst 206 0 1 4982 9527
mp 206 4982 9528
intro 9529
mp 7482 9525 9530
mp 441 9520 9531
refl 51
law 9533
subst 980 51 1 4982 9534
mp 980 4982 9535
intro 9536
mp 9516 9532 9537
mp 1896 9514 9538
mp 4605 9539 4982
imp 4283 4694
imp 9541 89
imp 9542 89
all 9543
imp 9544 89
imp 599 4784
spec 9546 1 4982
mp 249 9547 4982
imp 1896 9516
spec 204 51 4982
spec 9549 1 9550
mp 1896 9551 4982
mp 9515 9552 7701
intro 9553
mp 2348 9548 9554
imp 658 89
imp 4283 9556
imp 9557 89
imp 9558 89
all 9559
imp 9560 89
spec 9559 1 4982
imp 2493 1695
spec 935 1 4982
spec 934 5 9564
spec 9563 17 9565
mp 480 9566 4982
mp 2493 9567 4982
mp 592 9334 9568
intro 9569
mp 9542 9562 9570
intro 9571
intro 9572
mp 480 9573 9331
intro 9574
mp 4283 9575 9339
intro 9576
mp 4780 9577 4982
mp 9561 4982 9578
intro 9579
gen 9580
mp 4782 9555 9581
intro 9582
dne 9583
intro 9584
mp 249 4982 4982
intro 9586
intro 9587
mp 4647 4982 9588
intro 9589
dne 9590
mp 249 9585 9591
intro 9592
mp 1896 4982 4982
intro 9594
intro 9595
mp 4647 4982 9596
intro 9597
dne 9598
mp 1896 9593 9599
intro 9600
mp 4648 4982 4982
intro 9602
intro 9603
mp 4650 4982 9604
intro 9605
dne 9606
mp 4648 9601 9607
intro 9608
mp 4650 4982 9328
intro 9610
dne 9611
mp 480 9609 9612
intro 9613
mp 4651 9614 4982
mp 9545 4982 9615
intro 9616
gen 9617
mp 4653 9540 9618
intro 9619
dne 9620
mp 4783 4982 9621
intro 9622
imp 92 89
imp 4283 9624
imp 9625 89
spec 4781 1 4982
spec 92 1 4982
mp 92 9334 9628
intro 9629
mp 9626 9627 9630
intro 9631
mp 4783 4982 9632
intro 9633
mp 4605 9623 9634
intro 9635
dne 9636
mp 4783 4982 9637
intro 9638
imp 4717 7113
imp 9640 89
spec 4781 377 4982
mp 4717 4982 4982
subst 3823 1 0 4982 5798
spec 102 377 4982
subst 7112 0 1 9644 9645
mp 7112 9643 9646
intro 9647
mp 9641 9642 9648
intro 9649
mp 4783 4982 9650
intro 9651
mp 207 9639 9652
intro 9653
dne 9654
intro 9655
intro 9656
imp 2186 4784
spec 9658 1 4982
imp 136 201
imp 827 9660
spec 9501 5 9502
spec 9661 17 9662
mp 249 9663 4982
= 752 6
imp 9665 89
all 9666
imp 9667 89
imp 9668 136
spec 464 5 4982
spec 9669 17 9670
mp 280 9671 4982
mp 555 9664 9672
mp 599 9659 9673
intro 9674
gen 9675
mp 9469 9657 9676
intro 9677
gen 9678
intro 9679
gen 9680
mp 9488 9513 9681
mp 9470 9485 9682
mp 4785 9467 9683
intro 9684
imp 4514 89
imp 2820 1468
imp 1350 1468
imp 397 2839
all 9689
all 9690
imp 9691 968
imp 9692 89
imp 9693 89
imp 393 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
imp 9702 3809
imp 9703 89
imp 9704 89
all 9705
imp 9706 89
imp 540 9707
imp 2511 9708
imp 9709 89
imp 9688 9710
imp 9711 89
imp 9712 89
imp 9687 9713
imp 9714 89
imp 2550 1468
imp 1509 1468
imp 397 2570
all 9718
all 9719
imp 9720 968
imp 9721 89
imp 9722 89
imp 393 9723
imp 9724 89
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
all 9729
imp 9730 89
= 5976 1100
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
imp 7157 9736
imp 9737 89
imp 9738 89
imp 9731 9739
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
imp 3382 9744
imp 2595 9745
imp 9746 89
imp 9717 9747
imp 9748 89
imp 9749 89
imp 9716 9750
imp 9751 89
imp 2550 206
imp 770 2570
all 9754
all 9755
imp 9756 864
imp 9757 89
imp 9758 89
imp 393 9759
imp 9760 89
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 9767 9739
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
imp 3382 9772
imp 2595 9773
imp 9774 89
imp 7153 9775
imp 9776 89
imp 9777 89
imp 9753 9778
imp 9779 89
imp 9780 7481
imp 9752 9781
= 6088 1250
imp 9783 89
all 9784
imp 9785 89
imp 9786 89
imp 7237 9787
imp 9788 89
imp 9789 89
imp 6459 9790
imp 9791 89
imp 9792 89
all 9793
imp 9794 89
imp 7233 9795
imp 3272 9796
imp 9797 89
imp 4244 9798
imp 9799 89
imp 9800 89
imp 6445 9801
imp 9802 89
imp 3206 206
imp 770 3230
all 9805
all 9806
imp 9807 864
imp 9808 89
imp 9809 89
imp 393 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
imp 9818 9790
imp 9819 89
imp 9820 89
all 9821
imp 9822 89
imp 7233 9823
imp 3272 9824
imp 9825 89
imp 7229 9826
imp 9827 89
imp 9828 89
imp 9804 9829
imp 9830 89
imp 9831 119
imp 9803 9832
all 9833
= 254 1512
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
imp 544 9839
imp 9840 89
imp 9841 89
imp 6590 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 654 9847
imp 6599 9848
imp 9849 89
imp 1417 9850
imp 9851 89
imp 9852 89
imp 6560 9853
imp 9854 89
imp 6559 206
imp 770 6576
all 9857
all 9858
imp 9859 864
imp 9860 89
imp 9861 89
imp 393 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
all 9868
imp 9869 89
imp 9870 9842
imp 9871 89
imp 9872 89
all 9873
imp 9874 89
imp 654 9875
imp 6599 9876
imp 9877 89
imp 3095 9878
imp 9879 89
imp 9880 89
imp 9856 9881
imp 9882 89
imp 9883 119
imp 9855 9884
all 9885
all 9886
spec 4366 673 4982
spec 9887 127 9888
spec 9834 0 9889
spec 9782 5 9890
= 7 777
imp 9892 89
all 9893
imp 9894 89
= 184 1100
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
imp 219 9900
imp 9901 89
imp 9902 89
imp 9731 9903
imp 9904 89
imp 9905 89
all 9906
imp 9907 89
imp 441 9908
imp 2595 9909
imp 9910 89
imp 1739 9911
imp 9912 89
imp 9913 89
imp 9716 9914
imp 9915 89
imp 9895 9916
spec 1781 673 4982
spec 9917 127 9918
= 2546 5
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
imp 9924 9895
spec 251 673 4982
spec 9925 127 9926
mp 9686 9927 4982
mp 4519 9919 9928
mp 9715 9891 9929
mp 3822 9930 4982
imp 6459 1588
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
imp 1553 3279
imp 3272 9937
imp 9938 89
imp 9936 9939
imp 9940 89
imp 9941 89
imp 1572 9942
imp 9943 89
imp 9944 89
imp 6445 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
= 2546 255
imp 9951 89
all 9952
imp 9953 89
imp 9954 2025
= 3396 777
imp 9956 89
all 9957
imp 9958 89
imp 9959 206
imp 9960 89
imp 9955 9961
imp 9962 89
imp 9950 9963
all 9964
imp 9965 89
imp 1234 9966
imp 4945 5165
imp 4930 9968
imp 5091 9969
all 9970
all 9971
all 9972
imp 6590 2634
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
imp 2524 6605
imp 6599 9979
imp 9980 89
imp 9978 9981
imp 9982 89
imp 9983 89
imp 4244 9984
imp 9985 89
imp 9986 89
imp 6560 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
= 3202 673
imp 9993 89
all 9994
imp 9995 89
imp 9996 3823
= 5976 810
imp 9998 89
all 9999
imp 10000 89
imp 10001 206
imp 10002 89
imp 9997 10003
imp 10004 89
imp 9992 10005
all 10006
imp 10007 89
imp 1387 10008
imp 10009 89
imp 9973 10010
imp 7497 10011
imp 4900 10012
imp 9780 10013
imp 3184 10014
imp 5044 7321
imp 5029 10016
imp 7277 10017
all 10018
all 10019
all 10020
= 6555 680
imp 10022 89
all 10023
imp 10024 89
imp 10025 3823
= 6088 1249
imp 10027 89
all 10028
imp 10029 89
imp 10030 206
imp 10031 89
imp 10026 10032
imp 10033 89
imp 6726 10034
all 10035
imp 10036 89
imp 1702 10037
imp 10038 89
imp 10021 10039
imp 7530 10040
imp 4999 10041
imp 9831 10042
imp 6498 10043
all 10044
imp 5121 4504
imp 5106 10046
imp 3592 10047
all 10048
all 10049
all 10050
imp 8827 2359
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 1387 8764
imp 8758 10057
imp 10058 89
imp 10056 10059
imp 10060 89
imp 10061 89
imp 2357 10062
imp 10063 89
imp 10064 89
imp 8813 10065
imp 10066 89
imp 10067 89
all 10068
imp 10069 89
= 6662 142
imp 10071 89
all 10072
imp 10073 89
imp 10074 3823
= 254 1511
imp 10076 89
all 10077
imp 10078 89
imp 10079 206
imp 10080 89
imp 10075 10081
imp 10082 89
imp 10070 10083
all 10084
imp 10085 89
imp 1702 10086
imp 10087 89
imp 10051 10088
imp 3780 10089
imp 5072 10090
imp 9883 10091
imp 6640 10092
all 10093
all 10094
imp 6666 206
imp 770 6683
all 10097
all 10098
imp 10099 864
imp 10100 89
imp 10101 89
imp 393 10102
imp 10103 89
imp 10104 89
all 10105
imp 10106 89
imp 10107 89
all 10108
imp 10109 89
= 254 2824
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
imp 544 10115
imp 10116 89
imp 10117 89
imp 10110 10118
imp 10119 89
imp 10120 89
all 10121
imp 10122 89
imp 654 10123
imp 6706 10124
imp 10125 89
imp 3095 10126
imp 10127 89
imp 10128 89
imp 10096 10129
imp 10130 89
imp 7590 4504
imp 7583 10132
imp 3592 10133
all 10134
all 10135
all 10136
+ 2554 1
= 10138 51
imp 10139 89
all 10140
imp 10141 89
imp 10142 1415
* 5 6414
s 10144
+ 10145 1
= 10146 403
imp 10147 89
all 10148
imp 10149 89
+ 408 10144
= 142 10151
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
imp 10150 10156
imp 10157 89
imp 322 10158
imp 1011 10159
all 10160
all 10161
imp 10162 1046
imp 10163 89
imp 10164 89
imp 393 10165
imp 10166 89
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
all 10171
imp 10172 89
imp 10173 2359
imp 10174 89
imp 10175 89
all 10176
imp 10177 89
= 378 2554
imp 10179 89
all 10180
imp 10181 89
* 2554 1
= 10183 5
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
imp 1387 10188
imp 10182 10189
imp 10190 89
imp 10178 10191
imp 10192 89
imp 10193 89
imp 2357 10194
imp 10195 89
imp 10196 89
imp 10143 10197
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
= 8714 142
imp 10203 89
all 10204
imp 10205 89
imp 10206 3823
= 254 2823
imp 10208 89
all 10209
imp 10210 89
imp 10211 206
imp 10212 89
imp 10207 10213
imp 10214 89
imp 10202 10215
all 10216
imp 10217 89
imp 1702 10218
imp 10219 89
imp 10137 10220
imp 7576 10221
imp 7569 10222
imp 10131 10223
imp 8713 10224
all 10225
all 10226
all 10227
= 1 2823
imp 2348 10229
imp 8382 10230
all 10231
imp 10232 89
imp 8758 10233
imp 10234 89
imp 8718 206
imp 770 8735
all 10237
all 10238
imp 10239 864
imp 10240 89
imp 10241 89
imp 393 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
all 10248
imp 10249 89
= 254 2555
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
imp 544 10255
imp 10256 89
imp 10257 89
imp 10250 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
imp 654 10263
imp 8758 10264
imp 10265 89
imp 3095 10266
imp 10267 89
imp 10268 89
imp 10236 10269
imp 10270 89
+ 3214 1
= 10272 51
imp 10273 89
all 10274
imp 10275 89
imp 10276 1415
* 5 6534
s 10278
+ 10279 1
= 10280 403
imp 10281 89
all 10282
imp 10283 89
+ 408 10278
= 142 10285
imp 10286 89
all 10287
imp 10288 89
imp 10289 89
imp 10284 10290
imp 10291 89
imp 322 10292
imp 1011 10293
all 10294
all 10295
imp 10296 1046
imp 10297 89
imp 10298 89
imp 393 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
imp 10307 2359
imp 10308 89
imp 10309 89
all 10310
imp 10311 89
= 378 3214
imp 10313 89
all 10314
imp 10315 89
* 3214 1
= 10317 5
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
imp 1387 10322
imp 10316 10323
imp 10324 89
imp 10312 10325
imp 10326 89
imp 10327 89
imp 2357 10328
imp 10329 89
imp 10330 89
imp 10277 10331
imp 10332 89
imp 10333 89
all 10334
imp 10335 89
= 10138 142
imp 10337 89
all 10338
imp 10339 89
imp 10340 3823
= 254 2554
imp 10342 89
all 10343
imp 10344 89
imp 10345 206
imp 10346 89
imp 10341 10347
imp 10348 89
imp 10336 10349
all 10350
imp 10351 89
imp 1702 10352
imp 10353 89
imp 4510 10354
imp 351 10355
imp 3588 10356
imp 10271 10357
imp 10235 10358
all 10359
all 10360
all 10361
all 10362
spec 4538 673 4982
spec 10363 255 10364
spec 10228 142 10365
spec 10095 127 10366
spec 10045 17 10367
spec 10015 5 10368
mp 2522 10369 4982
mp 3822 10370 4982
mp 3746 10371 4982
mp 3761 10372 4982
mp 4766 10373 4982
mp 9965 4982 4982
intro 10375
intro 10376
mp 9967 10374 10377
intro 10378
dne 10379
spec 9964 1 10380
mp 3699 10381 4982
mp 4520 4982 4982
intro 10383
intro 10384
mp 4522 10382 10385
intro 10386
dne 10387
mp 4519 10388 9928
subst 119 0 5 9931 10389
mp 3823 4982 10390
intro 10391
mp 4515 4982 4982
intro 10393
intro 10394
mp 4522 10382 10395
intro 10396
dne 10397
mp 4514 10398 4982
mp 3823 4982 10399
intro 10400
mp 9686 10392 10401
intro 10402
dne 10403
intro 10404
intro 10405
intro 10406
intro 10407
intro 10408
intro 10409
gen 10410
gen 10411
gen 10412
gen 10413
gen 10414
gen 10415
gen 10416
mp 4778 9685 10417
intro 10418
imp 4710 89
imp 1939 10420
imp 1896 10421
all 10422
s 377
+ 10424 1
* 377 377
= 10425 10426
imp 10427 89
all 10428
imp 10429 89
= 10425 4556
imp 10431 89
all 10432
imp 10433 89
imp 219 10420
imp 1896 10435
all 10436
imp 10437 4717
imp 10434 10438
imp 4706 10439
spec 4701 377 4982
spec 10440 51 10441
+ 377 0
= 10443 377
spec 4704 0 4982
= 10443 1
+ 51 51
= 1 10447
= 10447 1
+ 51 0
s 10450
= 10451 208
add0 51
law 10453
refl 10451
law 10455
subst 10452 10450 51 10454 10456
addS 51 0
law 10458
subst 10449 10451 377 10457 10459
refl 10447
law 10461
subst 10448 10447 377 10460 10462
refl 377
law 10464
subst 4711 377 10447 10463 10465
+ 10447 0
add0 10447
law 10468
= 10443 8027
refl 10443
law 10471
subst 10470 377 10447 10463 10472
subst 10446 10467 10447 10469 10473
subst 10446 10447 377 10466 10474
mp 10444 10445 10475
intro 10476
mp 4706 10442 10477
+ 10424 51
= 10479 10426
spec 10428 51 4982
= 10479 1
+ 51 10447
+ 51 10483
= 1 10426
= 10426 1
* 10447 10447
= 10487 1
+ 10447 10447
+ 10447 1
+ 51 371
= 10490 10491
+ 51 5
+ 10493 1
+ 51 8
= 10494 10495
all 10496
spec 23 51 4982
spec 10497 51 10498
spec 10492 10447 10499
* 51 10447
+ 10501 10501
= 10502 1
+ 10447 10501
= 10504 10490
= 10501 1
+ 4546 4546
= 10507 1
+ 51 4546
= 10509 371
spec 56 51 4982
refl 10509
law 10512
subst 10510 4546 51 10511 10513
+ 1 4546
= 10507 10515
refl 10507
law 10517
subst 10516 4546 51 10511 10518
subst 10508 10509 10447 10514 10519
* 51 371
+ 4546 55
= 10521 10522
* 51 8
+ 379 55
= 10524 10525
all 10526
spec 74 51 4982
spec 10527 51 10528
spec 10523 51 10529
subst 10506 10507 10447 10520 10530
refl 10504
law 10532
subst 10505 10501 10447 10531 10533
+ 1 10501
= 10502 10535
refl 10502
law 10537
subst 10536 10501 10447 10531 10538
subst 10503 10504 10489 10534 10539
* 10447 1
+ 55 55
= 10541 10542
* 10493 1
+ 55 59
= 10544 10545
all 10546
spec 80 51 4982
spec 10547 51 10548
spec 10543 10447 10549
subst 10488 10502 10489 10540 10550
subst 10488 10489 10484 10500 10551
* 10447 377
= 10553 10541
refl 10553
law 10555
subst 10554 377 10447 10463 10556
* 1 377
= 10426 10558
refl 10426
law 10560
subst 10559 377 10447 10463 10561
subst 10486 10553 10487 10557 10562
subst 10486 10487 10484 10552 10563
subst 10485 10426 10484 10564 10561
+ 10483 51
= 10566 1
+ 10447 51
+ 51 10568
= 10569 371
spec 10492 51 10499
refl 10569
law 10572
subst 10570 10568 10483 10571 10573
+ 10483 1
+ 51 10490
= 10575 10576
spec 10497 10447 10498
spec 10577 51 10578
subst 10567 10569 10484 10574 10579
+ 1 51
= 10479 10581
= 10424 1
s 10447
= 1 10568
= 10568 1
s 10467
= 10587 208
refl 10587
law 10589
subst 10588 10467 10447 10469 10590
addS 10447 0
law 10592
subst 10586 10587 10584 10591 10593
refl 10568
law 10595
subst 10585 10568 10584 10594 10596
= 10424 208
refl 10424
law 10599
subst 10598 377 10447 10463 10600
subst 10583 10584 10568 10597 10601
subst 10583 10568 10483 10571 10602
refl 10479
law 10604
subst 10582 10424 10483 10603 10605
subst 10482 10566 10484 10580 10606
subst 10482 10484 10426 10565 10607
mp 10480 10481 10608
intro 10609
mp 10430 10478 10610
spec 196 51 4982
imp 123 1896
imp 1743 10613
all 10614
spec 140 377 4982
spec 10615 1 10616
spec 10614 51 10617
mp 1896 10618 4982
mp 1939 10619 4982
mp 7006 10612 10620
intro 10621
intro 10622
intro 10623
gen 10624
mp 10423 10611 10625
mp 4717 10419 10626
intro 10627
= 4562 142
imp 10629 89
all 10630
imp 10631 89
= 254 4556
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
imp 10632 10637
imp 10638 89
imp 10639 123
all 10640
imp 10641 4694
imp 1896 10642
all 10643
imp 10644 89
imp 1743 10645
imp 10646 89
imp 4277 10647
imp 10647 4277
imp 10649 89
imp 10648 10650
spec 4692 5 4982
mp 10649 4982 4982
intro 10653
intro 10654
mp 10651 10652 10655
intro 10656
dne 10657
mp 1743 4982 4982
imp 476 9556
imp 1896 10660
spec 10661 1 4982
mp 1896 10662 4982
imp 9498 89
imp 10664 476
spec 1829 5 4982
spec 10665 1 10666
imp 10639 89
all 10668
spec 4601 17 4982
= 254 142
imp 10671 89
all 10672
imp 10673 89
spec 196 127 4982
* 276 276
+ 10676 1
= 10677 142
imp 10678 89
all 10679
imp 10680 89
= 254 10676
imp 10682 89
all 10683
imp 10684 89
* 253 253
= 3396 10686
imp 10687 89
all 10688
imp 10689 89
+ 10686 1
= 10691 5
imp 10692 89
all 10693
imp 10694 89
= 3396 5
imp 10696 89
all 10697
imp 10698 89
imp 10695 10699
imp 10690 10700
= 5976 17
imp 10702 89
all 10703
imp 10704 89
= 5976 5
imp 10706 89
all 10707
imp 10708 89
imp 123 10709
imp 10705 10710
all 10711
* 183 183
spec 140 276 4982
spec 10712 10713 10714
spec 10701 127 10715
mp 10685 10716 4982
= 10677 520
imp 10718 89
all 10719
imp 10720 89
= 10691 4658
imp 10722 89
all 10723
imp 10724 89
= 4659 5
imp 10726 89
all 10727
imp 10728 89
imp 10729 10695
imp 10725 10730
* 256 256
+ 10732 1
= 10733 17
imp 10734 89
all 10735
imp 10736 89
= 10733 5
imp 10738 89
all 10739
imp 10740 89
imp 123 10741
imp 10737 10742
all 10743
* 1 1
spec 140 10713 4982
spec 10744 10745 10746
spec 10731 127 10747
= 254 17
imp 10749 89
all 10750
imp 10751 89
= 10691 69
imp 10753 89
all 10754
imp 10755 89
imp 3425 10756
imp 10752 10757
= 3396 127
imp 10759 89
all 10760
imp 10761 89
* 256 17
+ 10763 1
= 10764 163
imp 10765 89
all 10766
imp 10767 89
imp 123 10768
imp 10762 10769
all 10770
= 5976 127
imp 10772 89
all 10773
imp 10774 89
* 876 17
+ 10776 1
= 10777 163
imp 10778 89
all 10779
imp 10780 89
imp 123 10781
imp 10775 10782
all 10783
all 10784
spec 172 183 4982
spec 10785 1 10786
spec 10771 183 10787
spec 10758 1 10788
imp 136 3425
imp 1719 10790
= 3396 17
imp 10792 89
all 10793
imp 10794 89
imp 123 10699
imp 10795 10796
all 10797
spec 140 183 4982
spec 10798 5 10799
spec 10791 1 10800
mp 3421 10801 4982
= 4562 255
imp 10803 89
all 10804
imp 10805 89
= 3396 4556
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 10806 10811
imp 10812 89
imp 10813 136
spec 10814 1 4982
mp 10639 10815 4982
mp 123 10802 10816
mp 9498 10789 10817
mp 9498 10818 10817
mp 10721 10748 10819
mp 10632 4982 4982
intro 10821
intro 10822
mp 10638 4982 10823
intro 10824
dne 10825
mp 10632 10820 10826
mp 10681 10717 10827
mp 10674 10675 10828
mp 89 4982 10829
intro 10830
gen 10831
mp 10669 10670 10832
intro 10833
dne 10834
intro 10835
mp 1827 10667 10836
mp 219 10663 10837
mp 592 10838 4982
intro 10839
intro 10840
intro 10841
gen 10842
mp 10644 10659 10843
intro 10844
mp 10647 10658 10845
intro 10846
intro 10847
intro 10848
gen 10849
gen 10850
mp 4702 10628 10851
intro 10852
mp 4282 4982 9596
intro 10854
dne 10855
mp 1896 4982 10856
imp 4674 89
all 10858
spec 4601 5 4982
imp 9498 4605
imp 1480 10861
imp 931 10862
spec 4614 5 4982
spec 10863 17 10864
mp 2493 10865 4982
mp 1743 10866 4982
= 752 183
imp 10868 89
all 10869
imp 10870 89
imp 201 9498
imp 10871 10872
imp 123 3425
imp 10752 10874
all 10875
spec 140 6 4982
spec 10876 208 10877
spec 10873 17 10878
imp 136 9668
spec 190 5 4982
spec 10880 1 10881
imp 10639 136
spec 10883 1 4982
mp 4674 10884 4982
mp 123 10882 10885
mp 188 10879 10886
imp 10639 2186
spec 4627 17 4982
mp 1480 4982 4982
intro 10890
intro 10891
mp 2353 4982 10892
intro 10893
dne 10894
mp 1480 10889 10895
spec 10888 1 10896
mp 4674 10897 4982
mp 599 10887 10898
mp 827 10867 10899
mp 2354 10900 4982
mp 89 4982 10901
intro 10902
gen 10903
mp 10859 10860 10904
intro 10905
dne 10906
intro 10907
intro 10908
intro 10909
gen 10910
mp 4684 10857 10911
intro 10912
intro 10913
mp 4688 4982 10914
mp 1896 9514 4982
mp 4605 10916 4982
imp 10813 123
all 10918
imp 10919 9556
imp 1896 10920
spec 10921 1 4982
spec 4644 1 4982
spec 4643 17 10923
spec 590 5 4982
= 1949 1
= 70 1379
spec 66 5 4982
spec 10927 1 10928
subst 9358 59 64 10929 9355
subst 10926 59 17 4982 10930
mp 9262 10925 10931
intro 10932
mp 592 10924 10933
= 371 377
imp 10935 89
all 10936
imp 10937 89
imp 1896 441
imp 10938 10939
spec 7808 377 7809
spec 10940 17 10941
spec 117 51 4982
mp 10938 10942 10943
mp 1480 10944 4982
mp 654 7485 10945
mp 7480 10946 7615
intro 10947
mp 1234 10934 10948
mp 206 10949 9528
intro 10950
mp 7482 9525 10951
mp 441 9520 10952
imp 9498 2233
spec 204 5 4982
spec 10954 17 10955
mp 827 10956 4982
= 70 17
subst 10958 51 1 7701 7707
subst 9358 59 5 10959 9355
subst 2232 59 17 4982 10960
mp 2269 10957 10961
intro 10962
mp 980 10963 9535
intro 10964
mp 9516 10953 10965
mp 1896 10922 10966
= 4659 142
imp 10968 89
all 10969
imp 10970 89
* 127 127
+ 10972 1
= 10973 255
imp 10974 89
all 10975
imp 10976 89
imp 10977 10814
= 4659 673
imp 10979 89
all 10980
imp 10981 89
= 4562 673
imp 10983 89
all 10984
imp 10985 89
= 5976 4556
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
imp 10986 10991
imp 10992 89
imp 10993 123
imp 10982 10994
all 10995
spec 4678 127 4982
spec 10996 5 10997
spec 10978 1 10998
all 2189
imp 11000 89
= 4659 529
imp 11002 89
all 11003
imp 11004 89
= 10973 2217
imp 11006 89
all 11007
imp 11008 89
+ 2217 1
= 11010 5
imp 11011 89
all 11012
imp 11013 89
= 10973 5
imp 11015 89
all 11016
imp 11017 89
imp 11014 11018
imp 11009 11019
* 142 142
+ 11021 1
= 11022 17
imp 11023 89
all 11024
imp 11025 89
= 11022 5
imp 11027 89
all 11028
imp 11029 89
imp 123 11030
imp 11026 11031
all 11032
spec 140 520 4982
spec 11033 69 11034
spec 11020 127 11035
= 25 17
imp 11037 89
all 11038
imp 11039 89
= 128 142
imp 11041 89
all 11042
imp 11043 89
= 10973 2124
imp 11045 89
all 11046
imp 11047 89
imp 136 11048
imp 11044 11049
= 143 255
imp 11051 89
all 11052
imp 11053 89
= 162 2092
imp 11055 89
all 11056
imp 11057 89
imp 123 11058
imp 11054 11059
all 11060
= 1344 127
imp 11062 89
all 11063
imp 11064 89
* 255 17
+ 11066 1
= 11067 163
imp 11068 89
all 11069
imp 11070 89
imp 123 11071
imp 11065 11072
all 11073
all 11074
spec 172 5 4982
spec 11075 17 11076
spec 11061 5 11077
spec 11050 5 11078
imp 132 89
imp 722 89
imp 11081 544
spec 221 17 4982
spec 11082 5 11083
mp 11080 11084 4982
mp 555 11079 11085
spec 107 5 4982
mp 11040 11086 11087
mp 11005 11036 11088
= 69 127
= 529 1
imp 11091 11014
spec 125 69 4982
spec 11092 127 11093
mp 11090 11094 4982
mp 11001 11089 11095
mp 10971 10999 11096
mp 10639 11097 4982
intro 11098
gen 11099
mp 10641 10967 11100
mp 592 11101 10933
mp 89 4982 11102
intro 11103
all 10883
spec 10921 5 4982
mp 1743 11106 4982
= 10973 142
imp 11108 89
all 11109
imp 11110 89
= 11022 255
imp 11112 89
all 11113
imp 11114 89
imp 10813 722
imp 11115 11116
spec 10996 17 10997
spec 11117 1 11118
= 10973 529
imp 11120 89
all 11121
imp 11122 89
= 11022 2217
imp 11124 89
all 11125
imp 11126 89
imp 11014 11030
imp 11127 11128
* 255 255
+ 11130 1
= 11131 17
imp 11132 89
all 11133
imp 11134 89
= 11131 5
imp 11136 89
all 11137
imp 11138 89
imp 123 11139
imp 11135 11140
all 11141
spec 140 4658 4982
spec 11142 69 11143
spec 11129 127 11144
= 128 127
imp 11146 89
all 11147
imp 11148 89
= 143 142
imp 11150 89
all 11151
imp 11152 89
= 11022 2124
imp 11154 89
all 11155
imp 11156 89
imp 722 11157
imp 11153 11158
= 1344 255
imp 11160 89
all 11161
imp 11162 89
= 11067 2092
imp 11164 89
all 11165
imp 11166 89
imp 123 11167
imp 11163 11168
all 11169
= 1503 127
imp 11171 89
all 11172
imp 11173 89
* 673 17
+ 11175 1
= 11176 163
imp 11177 89
all 11178
imp 11179 89
imp 123 11180
imp 11174 11181
all 11182
all 11183
spec 172 17 4982
spec 11184 17 11185
spec 11170 17 11186
spec 11159 5 11187
spec 107 17 4982
mp 11149 11188 11189
mp 132 11190 4982
mp 11123 11145 11191
mp 11001 11192 11095
mp 11111 11119 11193
mp 10639 11194 4982
intro 11195
gen 11196
mp 11105 11107 11197
mp 2493 11198 4982
mp 89 4982 11199
intro 11200
mp 215 11104 11201
intro 11202
dne 11203
mp 89 4982 11204
intro 11205
gen 11206
mp 479 4982 11207
intro 11208
dne 11209
intro 11210
mp 249 11211 9591
intro 11212
mp 1896 11213 9599
intro 11214
mp 4648 11215 9607
intro 11216
mp 480 11217 9612
intro 11218
mp 4651 11219 4982
mp 89 4982 11220
intro 11221
gen 11222
mp 4653 10917 11223
intro 11224
dne 11225
intro 11226
dne 11227
intro 11228
mp 4684 4982 4982
intro 11230
intro 11231
mp 4686 4982 11232
intro 11233
dne 11234
mp 4684 11229 11235
intro 11236
mp 4686 4982 9596
intro 11238
dne 11239
mp 1896 11237 11240
intro 11241
mp 4687 11242 4982
intro 11243
mp 4689 10915 11244
intro 11245
gen 11246
mp 4693 10853 11247
intro 11248
spec 1829 1 4982
spec 1828 5 11250
= 752 127
imp 11252 89
all 11253
imp 11254 89
spec 196 17 4982
+ 4556 1
= 11257 127
imp 11258 89
all 11259
imp 11260 89
= 254 10713
imp 11262 89
all 11263
imp 11264 89
+ 10713 1
= 11266 5
imp 11267 89
all 11268
imp 11269 89
imp 11270 3425
imp 11265 11271
* 208 208
spec 10798 11273 10799
spec 11272 17 11274
mp 4671 4982 4982
intro 11276
intro 11277
mp 4673 4982 11278
intro 11279
dne 11280
mp 4671 11275 11281
= 11257 4658
imp 11283 89
all 11284
imp 11285 89
= 11266 10972
imp 11287 89
all 11288
imp 11289 89
imp 11018 11270
imp 11290 11291
= 10677 17
imp 11293 89
all 11294
imp 11295 89
= 10677 5
imp 11297 89
all 11298
imp 11299 89
imp 123 11300
imp 11296 11301
all 11302
spec 140 11273 4982
spec 11303 520 11304
spec 11292 17 11305
= 11266 163
imp 11307 89
all 11308
imp 11309 89
imp 201 11310
imp 827 11311
= 752 142
imp 11313 89
all 11314
imp 11315 89
* 276 17
+ 11317 1
= 11318 2124
imp 11319 89
all 11320
imp 11321 89
imp 123 11322
imp 11316 11323
all 11324
* 253 17
+ 11326 1
= 11327 163
imp 11328 89
all 11329
imp 11330 89
imp 123 11331
imp 1719 11332
all 11333
all 11334
spec 172 208 4982
spec 11335 5 11336
spec 11325 208 11337
spec 11312 5 11338
mp 249 11339 4982
mp 249 11340 4982
mp 11286 11306 11341
mp 4663 11342 4982
mp 11261 11282 11343
mp 11255 11256 11344
intro 11345
mp 4646 11251 11346
intro 11347
intro 11348
gen 11349
gen 11350
gen 11351
mp 4679 11249 11352
intro 11353
spec 4640 1 4982
mp 1896 11355 4982
mp 4605 11356 4982
imp 599 89
imp 1896 11358
imp 11359 89
imp 11360 89
imp 592 11361
imp 11362 89
imp 11363 89
all 11364
imp 11365 89
spec 11364 1 4982
spec 4643 5 10923
mp 480 11368 4982
= 0 5
spec 7483 5 7484
spec 10940 5 10941
mp 10938 11372 10943
mp 1743 11373 4982
mp 437 11371 11374
subst 2025 5 0 4982 6752
mp 11370 11375 11376
intro 11377
mp 1702 11369 11378
mp 206 11379 9528
intro 11380
mp 7482 9525 11381
mp 441 9520 11382
mp 9516 11383 9537
mp 1896 4982 11384
spec 225 1 4982
spec 224 5 11386
spec 1630 1 4982
spec 1629 5 11388
mp 480 11389 4982
mp 1702 11390 11378
mp 219 11387 11391
mp 4629 11392 4982
mp 249 11385 11393
intro 11394
mp 4648 9326 11395
intro 11396
mp 4651 11367 11397
intro 11398
intro 11399
mp 4629 4982 4982
intro 11401
intro 11402
mp 4631 4982 11403
intro 11404
dne 11405
mp 4629 11400 11406
intro 11407
mp 2348 4982 4982
intro 11409
intro 11410
mp 4631 4982 11411
intro 11412
dne 11413
mp 2348 11408 11414
intro 11415
mp 4632 4982 4982
intro 11417
intro 11418
mp 4634 4982 11419
intro 11420
dne 11421
mp 4632 11416 11422
intro 11423
mp 4634 4982 9328
intro 11425
dne 11426
mp 480 11424 11427
intro 11428
mp 4635 11429 4982
mp 11366 4982 11430
intro 11431
gen 11432
mp 4637 11357 11433
intro 11434
dne 11435
intro 11436
intro 11437
gen 11438
mp 4657 11354 11439
intro 11440
spec 1636 1 4982
subst 480 5 0 4982 4982
mp 1635 11442 11443
mp 206 4982 11444
intro 11445
intro 11446
intro 11447
gen 11448
gen 11449
mp 4645 11441 11450
intro 11451
imp 2025 89
imp 11453 89
imp 2348 11454
imp 11455 89
imp 11456 89
imp 592 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
spec 11460 1 4982
mp 4629 11409 4982
intro 11464
mp 4632 9326 11465
intro 11466
mp 4635 11463 11467
intro 11468
mp 11462 4982 11469
intro 11470
dne 11471
intro 11472
intro 11473
gen 11474
mp 4280 9594 11475
intro 11476
mp 4283 4982 11477
intro 11478
dne 11479
intro 11480
intro 11481
gen 11482
mp 4641 11452 11483
intro 11484
imp 4674 599
imp 1480 11486
spec 4624 5 4982
spec 11487 1 11488
mp 1743 11489 4982
mp 4581 11490 4982
intro 11491
gen 11492
intro 11493
gen 11494
mp 4628 11485 11495
intro 11496
imp 484 599
spec 251 5 4982
spec 11498 1 11499
= 184 17
imp 11501 89
all 11502
imp 11503 89
spec 196 5 4982
= 4659 17
imp 11506 89
all 11507
imp 11508 89
= 184 4658
imp 11510 89
all 11511
imp 11512 89
= 752 10972
imp 11514 89
all 11515
imp 11516 89
imp 11018 9498
imp 11517 11518
spec 10876 520 10877
spec 11519 5 11520
spec 4620 5 4982
mp 1743 11522 4982
mp 11513 11521 11523
= 4659 520
imp 11525 89
all 11526
imp 11527 89
= 10973 4658
imp 11529 89
all 11530
imp 11531 89
imp 10729 11018
imp 11532 11533
spec 11033 10745 11034
spec 11534 5 11535
= 10973 69
imp 11537 89
all 11538
imp 11539 89
imp 136 11540
imp 132 11541
spec 11075 1 11076
spec 170 5 11543
spec 11542 1 11544
mp 123 11545 4982
mp 123 11546 4982
mp 11528 11536 11547
mp 4574 4982 4982
intro 11549
intro 11550
mp 4580 4982 11551
intro 11552
dne 11553
mp 4574 11548 11554
mp 11509 11524 11555
mp 11504 11505 11556
intro 11557
mp 215 11500 11558
intro 11559
intro 11560
gen 11561
gen 11562
mp 4625 11497 11563
intro 11564
+ 380 1
= 11566 520
imp 11567 89
all 11568
imp 11569 89
= 7 380
imp 11571 89
all 11572
imp 11573 89
* 51 17
s 11575
= 184 11576
imp 11577 89
all 11578
imp 11579 89
+ 11576 1
= 11581 5
imp 11582 89
all 11583
imp 11584 89
imp 11585 201
imp 11580 11586
s 55
spec 9501 11588 9502
spec 11587 10745 11589
= 208 11588
= 6 1
imp 11592 201
spec 125 208 4982
spec 11593 11588 11594
= 1 380
= 380 1
spec 15 1 4982
spec 14 51 11598
+ 5 51
= 1 11600
= 11600 1
s 8027
s 8025
= 11604 208
add0 1
law 11606
refl 11603
law 11608
subst 11605 8027 1 11607 11609
addS 1 0
law 11611
subst 11602 11603 208 11610 11612
refl 10581
law 11614
subst 11601 10581 208 11613 11615
= 380 208
refl 11588
law 11618
subst 11617 55 1 9415 11619
subst 11597 208 10581 11616 11620
subst 11597 10581 371 11599 11621
subst 11596 11588 371 11622 11619
subst 11592 10581 371 11599 11616
subst 11592 371 11588 11623 11624
mp 11591 11595 11625
mp 11574 11590 11626
= 11581 4658
imp 11628 89
all 11629
imp 11630 89
imp 10729 11585
imp 11631 11632
* 51 127
s 11634
+ 11635 1
= 11636 17
imp 11637 89
all 11638
imp 11639 89
= 11636 5
imp 11641 89
all 11642
imp 11643 89
imp 123 11644
imp 11640 11645
all 11646
spec 140 11588 4982
spec 11647 10745 11648
spec 11633 10745 11649
= 11581 69
imp 11651 89
all 11652
imp 11653 89
imp 123 11654
imp 437 11655
imp 1743 11656
= 11581 163
imp 11658 89
all 11659
imp 11660 89
imp 123 11661
imp 437 11662
imp 1480 11663
all 11664
all 11665
spec 1731 51 4982
spec 11666 1 11667
spec 11665 1 11668
spec 11657 1 11669
mp 1896 11670 4982
spec 10940 1 10941
mp 10938 11672 10943
mp 1896 11673 4982
mp 441 11671 11674
spec 107 1 4982
mp 107 11675 11676
mp 11570 11650 11677
= 10745 10745
= 520 1
imp 11680 10729
spec 125 10745 4982
spec 11681 10745 11682
refl 10745
law 11684
mp 11679 11683 11685
mp 4566 11678 11686
mp 11570 11627 11687
intro 11688
gen 11689
mp 4621 11565 11690
intro 11691
= 17 51
imp 11693 89
imp 2233 4605
imp 11694 11695
imp 931 11696
spec 4609 5 4982
spec 11697 1 11698
mp 927 11699 4982
= 51 5
spec 9549 5 9550
mp 1743 11702 4982
subst 2025 5 51 4982 6752
mp 11701 11703 11704
intro 11705
mp 4604 11700 11706
spec 10954 1 10955
mp 201 11708 4982
mp 202 11707 11709
intro 11710
intro 11711
intro 11712
gen 11713
gen 11714
mp 4615 11692 11715
intro 11716
mp 4280 4982 4982
intro 11718
intro 11719
mp 4282 4982 11720
intro 11721
dne 11722
spec 4279 5 11723
mp 927 11724 4982
mp 4604 11725 4982
mp 119 4982 11726
intro 11727
intro 11728
intro 11729
intro 11730
gen 11731
gen 11732
mp 4610 11717 11733
intro 11734
= 4562 183
imp 11736 89
all 11737
imp 11738 89
+ 401 1
= 11740 4556
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
imp 11739 11745
imp 11746 89
imp 11747 89
all 11748
imp 11749 89
imp 4601 11750
all 11751
= 4562 0
imp 11753 89
all 11754
imp 11755 89
= 371 4556
imp 11757 89
all 11758
imp 11759 89
imp 11760 89
imp 11756 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
ind 4601
spec 11764 0 4982
mp 4553 11768 4982
intro 11769
mp 11766 11767 11770
= 4562 253
imp 11772 89
all 11773
imp 11774 89
+ 887 1
= 11776 4556
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
imp 11775 11781
imp 11782 89
imp 11783 89
all 11784
imp 11785 89
imp 4674 11786
spec 4597 5 4982
spec 11787 1 11788
mp 4581 11789 4982
mp 4595 4982 11790
intro 11791
gen 11792
mp 4600 4982 11793
intro 11794
dne 11795
intro 11796
gen 11797
mp 11752 11771 11798
mp 4602 11735 11799
intro 11800
= 11257 183
imp 11802 89
all 11803
imp 11804 89
s 6
* 11806 11806
= 11740 11807
imp 11808 89
all 11809
imp 11810 89
imp 11811 89
imp 11805 11812
imp 11813 89
spec 4593 208 4982
* 401 401
= 7 11816
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
imp 11270 11821
imp 11822 89
= 8 10713
imp 11824 89
all 11825
imp 11826 89
= 4556 1
imp 11827 11828
imp 11270 11829
spec 229 11273 4982
spec 11830 6 11831
= 1908 5
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
imp 11837 1906
spec 1829 6 4982
spec 11838 11273 11839
mp 11745 11840 4982
mp 11805 11832 11841
mp 4578 4982 4982
intro 11843
intro 11844
mp 4580 4982 11845
intro 11846
dne 11847
mp 4578 11842 11848
spec 4569 208 4982
subst 11823 11273 6 11849 11850
mp 11814 11815 11851
intro 11852
mp 4595 4982 11853
intro 11854
spec 4593 1 4982
= 25 183
imp 11857 89
all 11858
imp 11859 89
imp 136 10729
imp 4663 11861
= 10973 17
imp 11863 89
all 11864
imp 11865 89
imp 123 11018
imp 11866 11867
all 11868
spec 140 10745 4982
spec 11869 5 11870
spec 11862 6 11871
mp 4574 11872 11554
spec 117 5 4982
mp 11860 11873 11874
mp 11739 4982 11875
mp 11744 11876 4982
intro 11877
mp 11747 11856 11878
intro 11879
mp 4595 4982 11880
intro 11881
mp 11745 11855 11882
intro 11883
dne 11884
intro 11885
gen 11886
gen 11887
mp 4598 11801 11888
intro 11889
spec 107 10745 4982
mp 4566 4982 11891
spec 4560 1 4982
mp 4560 11892 11893
intro 11894
gen 11895
mp 4570 11890 11896
intro 11897
s 10745
+ 1 1
+ 11899 11900
= 11901 11273
spec 4558 11900 4982
+ 5 5
+ 4554 11904
= 11905 1
+ 1 10745
+ 1 11907
+ 51 11908
= 1 4556
* 371 371
* 10493 10493
= 11912 1
+ 371 11907
spec 10497 1 10498
spec 10496 11907 11915
* 1 371
+ 10521 11917
* 51 10493
* 5 10493
+ 11919 11920
= 11921 1
+ 371 11917
+ 10493 11920
= 11924 10494
= 11920 1
+ 52 10745
+ 7697 520
+ 1 520
= 11928 11929
spec 53 1 4982
refl 11927
law 11932
subst 11930 52 1 11931 11933
* 5 371
+ 7697 59
= 11935 11936
spec 74 1 4982
spec 73 51 11938
spec 11937 1 11939
subst 11926 11927 11907 11934 11940
refl 11923
law 11942
subst 11925 11917 11907 11941 11943
+ 1 11920
= 11921 11945
= 11919 1
+ 4546 379
= 11948 1
+ 51 55
+ 51 379
= 11951 371
refl 11950
law 11953
subst 11952 55 1 9415 11954
+ 1 379
= 11948 11956
refl 10522
law 11958
subst 11957 4546 51 10511 11959
subst 11949 11950 371 11955 11960
spec 10523 1 10529
subst 11947 10522 371 11961 11962
refl 11918
law 11964
subst 11946 10521 371 11963 11965
subst 11922 11923 11914 11944 11966
spec 10547 1 10548
spec 10546 371 11968
subst 11913 11918 11914 11967 11969
subst 11913 11914 11909 11916 11970
* 371 208
* 10493 6
= 11973 10544
refl 11972
law 11975
subst 11974 208 371 11624 11976
* 1 6
= 4556 11978
refl 11273
law 11980
subst 11979 208 371 11624 11981
subst 11828 11972 11911 11977 11982
subst 11828 11911 11909 11971 11983
subst 11910 11273 11909 11984 11981
+ 51 10745
+ 11986 11900
+ 51 520
+ 11988 11904
= 11989 1
+ 10745 11900
+ 51 11991
+ 520 11904
+ 51 11993
= 11994 371
= 11993 1
+ 10745 1
+ 1 11997
+ 520 5
+ 5 11999
= 12000 8
= 4562 11929
spec 15 10745 4982
spec 12002 1 12003
refl 11998
law 12005
subst 12001 11997 11907 12004 12006
+ 520 8
+ 5 4562
= 12008 12009
+ 4658 8
+ 5 4659
= 12011 12012
all 12013
spec 34 10745 4982
spec 12014 1 12015
spec 12010 1 12016
subst 11996 11998 11908 12007 12017
refl 11992
law 12019
subst 11995 11991 11908 12018 12020
+ 11988 1
+ 51 4562
= 12022 12023
spec 10497 10745 10498
spec 12024 11900 12025
subst 11990 11992 11909 12021 12026
+ 1 11904
= 11905 12028
= 4554 1
+ 10745 51
spec 12002 51 12003
+ 520 51
= 1 12033
= 12033 1
+ 10745 0
s 12036
+ 520 0
s 12038
= 12039 208
add0 10745
law 12041
refl 12037
law 12043
subst 12040 12036 10745 12042 12044
addS 10745 0
law 12046
subst 12035 12037 11899 12045 12047
refl 12031
law 12049
subst 12034 12031 11899 12048 12050
subst 12030 12031 11986 12032 12051
refl 11901
law 12053
subst 12029 11899 11986 12052 12054
subst 11906 11987 11909 12027 12055
subst 11906 11909 11273 11985 12056
mp 11902 11903 12057
intro 12058
gen 12059
mp 4561 11898 12060
intro 12061
+ 4540 0
= 12063 0
spec 4543 0 4982
= 12063 1
+ 0 0
add0 0
law 12068
= 12063 8027
mul0 0
law 12071
refl 12063
law 12073
subst 12070 4540 0 12072 12074
subst 12066 12067 0 12069 12075
mp 12064 12065 12076
intro 12077
mp 4545 4982 12078
= 10450 4546
spec 4548 0 4982
= 10450 1
= 1 4546
refl 4546
law 12084
subst 12083 4546 51 10511 12085
subst 12082 51 4546 12086 10454
mp 12080 12081 12087
intro 12088
mp 4550 12079 12089
intro 12090
mp 4553 12062 12091
intro 12092
= 7 3748
imp 12094 89
all 12095
imp 12096 89
+ 3753 5
= 673 12098
imp 12099 89
all 12100
imp 12101 89
imp 12102 89
imp 12097 12103
imp 12104 89
imp 6459 1418
imp 12106 89
imp 12107 89
all 12108
imp 12109 89
imp 1234 3279
imp 3272 12111
imp 12112 89
imp 12110 12113
imp 12114 89
imp 12115 89
imp 1417 12116
imp 12117 89
imp 12118 89
imp 6445 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
imp 12124 9963
all 12125
imp 12126 89
imp 207 12127
imp 12128 89
imp 12105 12129
imp 11153 12130
= 25 255
imp 12132 89
all 12133
imp 12134 89
imp 6590 1418
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 1234 6605
imp 6599 12141
imp 12142 89
imp 12140 12143
imp 12144 89
imp 12145 89
imp 1417 12146
imp 12147 89
imp 12148 89
imp 6560 12149
imp 12150 89
imp 12151 89
all 12152
imp 12153 89
= 3202 127
imp 12155 89
all 12156
imp 12157 89
imp 12158 2006
imp 7277 206
imp 12160 89
imp 12159 12161
imp 12162 89
imp 12154 12163
all 12164
imp 12165 89
imp 207 12166
imp 12167 89
imp 689 12168
imp 12135 12169
all 12170
* 401 673
s 12172
= 7 12173
imp 12174 89
all 12175
imp 12176 89
* 1 12173
+ 12178 5
= 680 12179
imp 12180 89
all 12181
imp 12182 89
imp 12183 89
imp 12177 12184
imp 12185 89
= 3202 276
imp 12187 89
all 12188
imp 12189 89
imp 12190 2006
= 1908 810
imp 12192 89
all 12193
imp 12194 89
imp 12195 206
imp 12196 89
imp 12191 12197
imp 12198 89
imp 12154 12199
all 12200
imp 12201 89
imp 207 12202
imp 12203 89
imp 12186 12204
imp 672 12205
all 12206
imp 12171 12207
all 12208
= 2 142
imp 12210 89
all 12211
imp 12212 89
= 7 3733
imp 12214 89
all 12215
imp 12216 89
+ 3738 5
= 673 12218
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
imp 12217 12223
imp 12224 89
= 2546 0
imp 12226 89
all 12227
imp 12228 89
imp 12229 2025
imp 4396 206
imp 12231 89
imp 12230 12232
imp 12233 89
imp 12124 12234
all 12235
imp 12236 89
imp 207 12237
imp 12238 89
imp 12225 12239
imp 12213 12240
all 12241
ind 12171
= 184 4887
imp 12244 89
all 12245
imp 12246 89
+ 4892 17
= 680 12248
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
imp 12247 12253
imp 12254 89
= 7 4887
imp 12256 89
all 12257
imp 12258 89
+ 4892 5
= 680 12260
imp 12261 89
all 12262
imp 12263 89
imp 12264 89
imp 12259 12265
imp 12266 89
imp 12267 119
imp 12255 12268
= 184 4986
imp 12270 89
all 12271
imp 12272 89
+ 4991 17
= 777 12274
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
imp 12273 12279
imp 12280 89
= 7 4986
imp 12282 89
all 12283
imp 12284 89
+ 4991 5
= 777 12286
imp 12287 89
all 12288
imp 12289 89
imp 12290 89
imp 12285 12291
imp 12292 89
imp 12293 119
imp 12281 12294
all 12295
= 7 3767
imp 12297 89
all 12298
imp 12299 89
+ 3772 5
= 810 12301
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
imp 12300 12306
imp 12307 89
imp 12308 119
imp 3780 12309
all 12310
all 12311
= 1249 356
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
imp 355 12317
imp 12318 89
imp 12319 119
imp 7576 12320
all 12321
all 12322
all 12323
spec 369 255 4982
spec 12324 142 12325
spec 12312 0 12326
spec 12296 1 12327
spec 12269 51 12328
mp 12225 12329 4982
mp 3746 12330 4982
subst 3823 1 51 12331 5798
= 0 51
= 371 51
imp 12334 89
all 12335
imp 12336 89
spec 7483 51 7484
spec 375 0 4982
mp 12337 12338 12339
subst 980 51 0 4982 9534
mp 12333 12340 12341
intro 12342
dne 12343
intro 12344
subst 207 51 1 12332 12345
mp 207 4982 12346
= 3202 5
imp 12348 89
all 12349
imp 12350 89
imp 12351 441
imp 4723 12352
spec 7808 680 7809
spec 12353 0 12354
spec 10940 680 10941
mp 10938 12356 10943
mp 2595 4982 4982
intro 12358
intro 12359
mp 3183 4982 12360
intro 12361
dne 12362
mp 2595 12357 12363
mp 4396 12355 12364
mp 12229 12365 4982
mp 1945 7805 12366
intro 12367
dne 12368
intro 12369
mp 12230 4982 12370
imp 6459 1658
imp 12372 89
imp 12373 89
all 12374
imp 12375 89
imp 1664 3279
imp 3272 12377
imp 12378 89
imp 12376 12379
imp 12380 89
imp 12381 89
imp 1656 12382
imp 12383 89
imp 12384 89
imp 6445 12385
imp 12386 89
imp 12387 89
all 12388
imp 12389 89
imp 6590 1658
imp 12391 89
imp 12392 89
all 12393
imp 12394 89
imp 1664 6605
imp 6599 12396
imp 12397 89
imp 12395 12398
imp 12399 89
imp 12400 89
imp 1656 12401
imp 12402 89
imp 12403 89
imp 6560 12404
imp 12405 89
imp 12406 89
all 12407
imp 12408 89
imp 12409 206
spec 1680 680 4982
spec 12410 1 12411
imp 1415 1233
imp 8538 9263
imp 12414 89
imp 12415 89
all 12416
imp 12417 89
imp 1702 6605
imp 6599 12419
imp 12420 89
imp 12418 12421
imp 12422 89
imp 12423 89
imp 12413 12424
imp 12425 89
imp 12426 89
imp 8523 12427
imp 12428 89
imp 12429 89
all 12430
imp 12431 89
= 752 4986
imp 12433 89
all 12434
imp 12435 89
+ 4991 127
= 777 12437
imp 12438 89
all 12439
imp 12440 89
imp 12441 89
imp 12436 12442
imp 12443 89
imp 12293 2232
imp 12444 12445
= 184 5059
imp 12447 89
all 12448
imp 12449 89
+ 5064 17
= 810 12451
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
imp 12450 12456
imp 12457 89
= 7 5059
imp 12459 89
all 12460
imp 12461 89
+ 5064 5
= 810 12463
imp 12464 89
all 12465
imp 12466 89
imp 12467 89
imp 12462 12468
imp 12469 89
imp 12470 119
imp 12458 12471
all 12472
imp 5226 119
imp 4930 12474
all 12475
all 12476
= 1511 344
imp 12478 89
all 12479
imp 12480 89
imp 12481 89
imp 342 12482
imp 12483 89
= 1511 356
imp 12485 89
all 12486
imp 12487 89
imp 12488 89
imp 355 12489
imp 12490 89
imp 12491 119
imp 12484 12492
all 12493
all 12494
all 12495
spec 369 673 4982
spec 12496 255 12497
spec 12477 0 12498
spec 12473 5 12499
spec 12446 51 12500
mp 12255 12501 4982
mp 4900 12502 4982
subst 12432 5 51 12503 4982
mp 12390 12412 12504
intro 12505
mp 12231 12371 12506
intro 12507
intro 12508
gen 12509
mp 12236 12347 12510
intro 12511
intro 12512
intro 12513
gen 12514
mp 12242 12243 12515
= 7 3594
imp 12517 89
all 12518
imp 12519 89
+ 3599 5
= 777 12521
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
imp 12520 12526
imp 12527 89
imp 12528 89
all 12529
imp 819 89
all 12531
imp 12532 89
= 1249 315
imp 12534 89
all 12535
imp 12536 89
imp 12537 89
imp 313 12538
imp 12539 89
imp 12540 89
all 12541
imp 12542 89
all 12543
spec 516 673 4982
spec 12544 255 12545
spec 12533 5 12546
= 6555 253
imp 12548 89
all 12549
imp 12550 89
imp 12551 5576
= 11776 1249
imp 12553 89
all 12554
imp 12555 89
imp 12556 206
imp 12557 89
imp 12552 12558
imp 12559 89
imp 6726 12560
all 12561
imp 12562 89
imp 1702 12563
imp 12564 89
= 127 70
imp 12566 89
imp 4485 12567
imp 12568 89
imp 12569 89
imp 4455 12570
imp 12571 89
imp 12572 89
all 12573
imp 12574 89
imp 12575 89
all 12576
imp 12577 89
imp 4382 12578
imp 4500 119
imp 12580 89
imp 12579 12581
= 184 3609
imp 12583 89
all 12584
imp 12585 89
+ 3614 17
= 777 12587
imp 12588 89
all 12589
imp 12590 89
imp 12591 89
imp 12586 12592
imp 12593 89
* 253 777
s 12595
= 184 12596
imp 12597 89
all 12598
imp 12599 89
* 1 12596
+ 12601 17
= 810 12602
imp 12603 89
all 12604
imp 12605 89
imp 12606 89
imp 12600 12607
imp 12608 89
* 887 777
s 12610
= 7 12611
imp 12612 89
all 12613
imp 12614 89
* 1 12611
+ 12616 5
= 810 12617
imp 12618 89
all 12619
imp 12620 89
imp 12621 89
imp 12615 12622
imp 12623 89
= 378 253
imp 12625 89
all 12626
imp 12627 89
= 59 256
imp 12629 89
all 12630
imp 12631 89
= 1 253
imp 2348 12633
imp 12632 12634
all 12635
imp 12636 89
imp 12628 12637
imp 12638 89
= 5976 51
imp 12640 89
all 12641
imp 12642 89
imp 12643 1415
= 378 876
imp 12645 89
all 12646
imp 12647 89
* 5 5132
s 12649
+ 12650 1
= 12651 403
imp 12652 89
all 12653
imp 12654 89
+ 408 12649
= 142 12656
imp 12657 89
all 12658
imp 12659 89
imp 12660 89
imp 12655 12661
imp 12662 89
imp 322 12663
imp 1011 12664
all 12665
all 12666
imp 12667 1046
imp 12668 89
imp 12669 89
imp 393 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
all 12676
imp 12677 89
* 5 1296
= 4728 12679
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
imp 4727 12684
imp 12685 89
imp 12686 89
imp 12678 12687
imp 12688 89
imp 12689 89
all 12690
imp 12691 89
imp 4723 12692
imp 12648 12693
imp 12694 89
imp 4719 12695
imp 12696 89
imp 12697 89
imp 12644 12698
imp 12699 89
imp 770 4413
all 12701
all 12702
imp 12703 864
imp 12704 89
imp 12705 89
imp 393 12706
imp 12707 89
imp 12708 89
all 12709
imp 12710 89
imp 12711 89
all 12712
imp 12713 89
imp 12714 4487
imp 12715 89
imp 12716 89
imp 12700 12717
imp 12718 89
imp 12719 89
all 12720
imp 12721 89
imp 12722 89
all 12723
imp 12724 89
imp 12639 12725
imp 12639 89
imp 12727 3823
imp 12728 89
imp 12726 12729
imp 12730 89
imp 12624 12731
imp 12609 12732
imp 4519 12733
* 256 810
s 12735
= 184 12736
imp 12737 89
all 12738
imp 12739 89
* 1 12736
+ 12741 17
= 1249 12742
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
imp 12740 12747
imp 12748 89
* 4086 810
s 12750
= 7 12751
imp 12752 89
all 12753
imp 12754 89
* 1 12751
+ 12756 5
= 1249 12757
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
imp 12755 12762
imp 12763 89
= 59 876
imp 12765 89
all 12766
imp 12767 89
= 1 256
imp 2348 12769
imp 12768 12770
all 12771
imp 12772 89
imp 4392 12773
imp 12774 89
= 6088 51
imp 12776 89
all 12777
imp 12778 89
imp 12779 1415
= 378 1296
imp 12781 89
all 12782
imp 12783 89
* 5 7288
s 12785
+ 12786 1
= 12787 403
imp 12788 89
all 12789
imp 12790 89
+ 408 12785
= 142 12792
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
imp 12791 12797
imp 12798 89
imp 322 12799
imp 1011 12800
all 12801
all 12802
imp 12803 1046
imp 12804 89
imp 12805 89
imp 393 12806
imp 12807 89
imp 12808 89
all 12809
imp 12810 89
imp 12811 89
all 12812
imp 12813 89
* 5 3234
= 5133 12815
imp 12816 89
all 12817
imp 12818 89
imp 12819 89
imp 5131 12820
imp 12821 89
imp 12822 89
imp 12814 12823
imp 12824 89
imp 12825 89
all 12826
imp 12827 89
imp 5127 12828
imp 12784 12829
imp 12830 89
imp 5123 12831
imp 12832 89
imp 12833 89
imp 12780 12834
imp 12835 89
imp 770 12664
all 12837
all 12838
imp 12839 864
imp 12840 89
imp 12841 89
imp 393 12842
imp 12843 89
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
all 12848
imp 12849 89
imp 12850 4487
imp 12851 89
imp 12852 89
imp 12836 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
imp 12858 89
all 12859
imp 12860 89
imp 12775 12861
imp 12775 89
imp 12863 3823
imp 12864 89
imp 12862 12865
imp 12866 89
imp 12764 12867
imp 12749 12868
imp 9959 12869
all 12870
spec 10020 17 4982
spec 12871 1 12872
spec 12734 5 12873
mp 3592 12874 4982
mp 12528 12875 4982
mp 12594 12876 4982
mp 12580 4982 4982
intro 12878
intro 12879
mp 12582 12877 12880
intro 12881
dne 12882
mp 4500 12883 4982
subst 2025 5 1 12884 6752
imp 6697 1418
imp 12886 89
imp 12887 89
all 12888
imp 12889 89
imp 1234 6712
imp 6706 12891
imp 12892 89
imp 12890 12893
imp 12894 89
imp 12895 89
imp 1417 12896
imp 12897 89
imp 12898 89
imp 6667 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
= 6555 142
imp 12905 89
all 12906
imp 12907 89
imp 12908 5576
= 254 1249
imp 12910 89
all 12911
imp 12912 89
imp 12913 206
imp 12914 89
imp 12909 12915
imp 12916 89
imp 12904 12917
all 12918
imp 12919 89
imp 207 12920
= 128 673
imp 12922 89
all 12923
imp 12924 89
= 143 680
imp 12926 89
all 12927
imp 12928 89
= 7 12596
imp 12930 89
all 12931
imp 12932 89
+ 12601 5
= 810 12934
imp 12935 89
all 12936
imp 12937 89
imp 12938 89
imp 12933 12939
imp 12940 89
imp 8827 1418
imp 12942 89
imp 12943 89
all 12944
imp 12945 89
imp 1234 8764
imp 8758 12947
imp 12948 89
imp 12946 12949
imp 12950 89
imp 12951 89
imp 1417 12952
imp 12953 89
imp 12954 89
imp 8813 12955
imp 12956 89
imp 12957 89
all 12958
imp 12959 89
= 6662 255
imp 12961 89
all 12962
imp 12963 89
imp 12964 2417
= 3396 1511
imp 12966 89
all 12967
imp 12968 89
imp 12969 206
imp 12970 89
imp 12965 12971
imp 12972 89
imp 12960 12973
all 12974
imp 12975 89
imp 207 12976
imp 12977 89
imp 12941 12978
imp 12929 12979
spec 12980 1 4982
= 128 276
imp 12982 89
all 12983
imp 12984 89
= 143 253
imp 12986 89
all 12987
imp 12988 89
imp 3425 722
imp 12989 12990
= 1344 17
imp 12992 89
all 12993
imp 12994 89
imp 123 8894
imp 12995 12996
all 12997
spec 140 17 4982
spec 12998 183 12999
spec 12991 255 13000
spec 117 17 4982
mp 12985 13001 13002
mp 3592 13003 4982
mp 12925 12981 13004
mp 12528 13005 4982
mp 207 4982 4982
intro 13007
intro 13008
mp 12921 13006 13009
intro 13010
dne 13011
subst 207 1 5 12885 13012
mp 1702 4982 13013
= 810 276
imp 13015 89
imp 10070 12973
all 13017
imp 13018 89
imp 1702 13019
= 1344 777
imp 13021 89
all 13022
imp 13023 89
= 7 12736
imp 13025 89
all 13026
imp 13027 89
+ 12741 5
= 1249 13029
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
imp 13028 13034
imp 13035 89
imp 10173 1418
imp 13037 89
imp 13038 89
all 13039
imp 13040 89
imp 1234 10188
imp 10182 13042
imp 13043 89
imp 13041 13044
imp 13045 89
imp 13046 89
imp 1417 13047
imp 13048 89
imp 13049 89
imp 10143 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
= 8714 673
imp 13056 89
all 13057
imp 13058 89
imp 13059 3567
= 5976 2823
imp 13061 89
all 13062
imp 13063 89
imp 13064 206
imp 13065 89
imp 13060 13066
imp 13067 89
imp 13055 13068
all 13069
imp 13070 89
imp 207 13071
imp 13072 89
imp 13036 13073
imp 13024 13074
spec 13075 5 4982
= 1344 256
imp 13077 89
all 13078
imp 13079 89
imp 10699 8894
imp 13080 13081
= 1503 5
imp 13083 89
all 13084
imp 13085 89
imp 123 13086
imp 8360 13087
all 13088
spec 140 127 4982
spec 13089 276 13090
spec 13082 673 13091
spec 117 127 4982
mp 12989 13092 13093
mp 4519 13094 4982
mp 12929 13076 13095
mp 12609 13096 4982
mp 13018 4982 4982
intro 13098
intro 13099
mp 13020 13097 13100
intro 13101
dne 13102
spec 13017 1 13103
mp 12904 13104 4982
mp 12909 4982 4982
intro 13106
intro 13107
mp 12916 13105 13108
intro 13109
dne 13110
= 4728 253
imp 13112 89
all 13113
imp 13114 89
= 5133 6
imp 13116 89
all 13117
imp 13118 89
= 6662 5
imp 13120 89
all 13121
imp 13122 89
imp 13119 13123
spec 464 810 4982
spec 13124 127 13125
= 1249 1
imp 13127 89
= 5133 5
imp 13129 89
all 13130
imp 13131 89
imp 13128 13132
imp 13123 13133
spec 225 810 4982
spec 13134 276 13135
mp 12551 13136 4982
mp 13016 13137 4982
mp 13115 13126 13138
mp 12908 13111 13139
intro 13140
mp 12552 4982 13141
mp 12914 4982 4982
intro 13143
intro 13144
mp 12916 13105 13145
intro 13146
dne 13147
= 254 887
imp 13149 89
all 13150
imp 13151 89
= 3396 4086
imp 13153 89
all 13154
imp 13155 89
+ 4086 1
= 13157 5
imp 13158 89
all 13159
imp 13160 89
imp 13161 10699
imp 13156 13162
spec 10712 1907 10714
spec 13163 810 13164
= 3396 6
imp 13166 89
all 13167
imp 13168 89
imp 8894 13169
spec 190 127 4982
spec 13170 276 13171
mp 12989 13172 13093
mp 13152 13165 13173
mp 12556 13174 4982
mp 12913 13148 13175
intro 13176
mp 12557 13142 13177
intro 13178
intro 13179
subst 4283 810 276 4982 4982
mp 12639 4982 13181
intro 13182
mp 13016 13180 13183
intro 13184
imp 8793 9263
imp 13186 89
imp 13187 89
all 13188
imp 13189 89
imp 1702 8764
imp 8758 13191
imp 13192 89
imp 13190 13193
imp 13194 89
imp 13195 89
imp 12413 13196
imp 13197 89
imp 13198 89
imp 8779 13199
imp 13200 89
imp 13201 89
all 13202
imp 13203 89
= 142 450
imp 13205 89
imp 12714 13206
imp 13207 89
imp 13208 89
imp 12700 13209
imp 13210 89
imp 13211 89
all 13212
imp 13213 89
imp 13214 89
all 13215
imp 13216 89
imp 12639 13217
imp 12727 37
imp 13219 89
imp 13218 13220
= 752 12611
imp 13222 89
all 13223
imp 13224 89
+ 12616 127
= 810 13226
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
imp 13225 13231
imp 13232 89
= 752 12736
imp 13234 89
all 13235
imp 13236 89
+ 12741 127
= 1249 13238
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
imp 13237 13243
imp 13244 89
= 17 1428
imp 13246 89
imp 12850 13247
imp 13248 89
imp 13249 89
imp 12836 13250
imp 13251 89
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
all 13256
imp 13257 89
imp 12775 13258
imp 12863 2025
imp 13260 89
imp 13259 13261
imp 13262 89
imp 12764 13263
imp 13245 13264
imp 9959 13265
* 876 1249
s 13267
= 184 13268
imp 13269 89
all 13270
imp 13271 89
* 1 13268
+ 13273 17
= 1511 13274
imp 13275 89
all 13276
imp 13277 89
imp 13278 89
imp 13272 13279
imp 13280 89
s 876
* 13282 1249
s 13283
= 7 13284
imp 13285 89
all 13286
imp 13287 89
* 1 13284
+ 13289 5
= 1511 13290
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
imp 13288 13295
imp 13296 89
= 59 1296
imp 13298 89
all 13299
imp 13300 89
= 1 876
imp 2348 13302
imp 13301 13303
all 13304
imp 13305 89
imp 12648 13306
imp 13307 89
= 5819 51
imp 13309 89
all 13310
imp 13311 89
imp 13312 1415
= 378 3234
imp 13314 89
all 13315
imp 13316 89
* 5 5900
s 13318
+ 13319 1
= 13320 403
imp 13321 89
all 13322
imp 13323 89
+ 408 13318
= 142 13325
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
imp 13324 13330
imp 13331 89
imp 322 13332
imp 1011 13333
all 13334
all 13335
imp 13336 1046
imp 13337 89
imp 13338 89
imp 393 13339
imp 13340 89
imp 13341 89
all 13342
imp 13343 89
imp 13344 89
all 13345
imp 13346 89
= 7289 4456
imp 13348 89
all 13349
imp 13350 89
imp 13351 89
imp 7287 13352
imp 13353 89
imp 13354 89
imp 13347 13355
imp 13356 89
imp 13357 89
all 13358
imp 13359 89
imp 7283 13360
imp 13317 13361
imp 13362 89
imp 7279 13363
imp 13364 89
imp 13365 89
imp 13313 13366
imp 13367 89
imp 770 12800
all 13369
all 13370
imp 13371 864
imp 13372 89
imp 13373 89
imp 393 13374
imp 13375 89
imp 13376 89
all 13377
imp 13378 89
imp 13379 89
all 13380
imp 13381 89
imp 13382 4487
imp 13383 89
imp 13384 89
imp 13368 13385
imp 13386 89
imp 13387 89
all 13388
imp 13389 89
imp 13390 89
all 13391
imp 13392 89
imp 13308 13393
imp 13308 89
imp 13395 3823
imp 13396 89
imp 13394 13397
imp 13398 89
imp 13297 13399
imp 13281 13400
imp 10001 13401
all 13402
imp 5121 5933
imp 5106 13404
imp 5889 13405
all 13406
all 13407
spec 13408 127 4982
spec 13403 5 13409
spec 13266 17 13410
mp 4519 13411 4982
mp 12609 13412 4982
mp 13233 13413 4982
mp 13219 4982 4982
intro 13415
intro 13416
mp 13221 13414 13417
intro 13418
dne 13419
mp 12727 13420 4982
subst 13204 17 5 13421 4982
mp 12904 13185 13422
intro 13423
gen 13424
mp 12562 13014 13425
intro 13426
mp 12565 4982 13427
intro 13428
mp 12579 4982 4982
intro 13430
intro 13431
mp 12582 12877 13432
intro 13433
dne 13434
mp 4382 13435 4982
= 6662 256
imp 13437 89
all 13438
imp 13439 89
imp 13440 2417
= 13157 1511
imp 13442 89
all 13443
imp 13444 89
imp 13445 206
imp 13446 89
imp 13441 13447
imp 13448 89
imp 8846 13449
all 13450
imp 13451 89
imp 1234 13452
imp 13453 89
imp 10173 2634
imp 13455 89
imp 13456 89
all 13457
imp 13458 89
imp 2524 10188
imp 10182 13460
imp 13461 89
imp 13459 13462
imp 13463 89
imp 13464 89
imp 4244 13465
imp 13466 89
imp 13467 89
imp 10143 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
= 8714 876
imp 13474 89
all 13475
imp 13476 89
imp 13477 3567
+ 13282 1
= 13479 2823
imp 13480 89
all 13481
imp 13482 89
imp 13483 206
imp 13484 89
imp 13478 13485
imp 13486 89
imp 13473 13487
all 13488
imp 13489 89
imp 1387 13490
imp 13491 89
subst 5576 127 70 4982 9292
= 0 70
= 371 163
imp 13495 89
all 13496
imp 13497 89
spec 7483 70 7484
= 371 2124
imp 13500 89
all 13501
imp 13502 89
imp 441 13503
imp 540 13504
spec 448 17 4982
spec 13505 1 13506
imp 7480 89
= 2 127
imp 13509 89
all 13510
imp 13511 89
spec 9522 17 9523
spec 112 17 4982
mp 13512 13513 13514
imp 10173 1588
imp 13516 89
imp 13517 89
all 13518
imp 13519 89
imp 1553 10188
imp 10182 13521
imp 13522 89
imp 13520 13523
imp 13524 89
imp 13525 89
imp 1572 13526
imp 13527 89
imp 13528 89
imp 10143 13529
imp 13530 89
imp 13531 89
all 13532
imp 13533 89
imp 13534 13068
all 13535
imp 13536 89
imp 1234 13537
= 1503 810
imp 13539 89
all 13540
imp 13541 89
= 7 13268
imp 13543 89
all 13544
imp 13545 89
+ 13273 5
= 1511 13547
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
imp 13546 13552
imp 13553 89
imp 10307 1418
imp 13555 89
imp 13556 89
all 13557
imp 13558 89
imp 1234 10322
imp 10316 13560
imp 13561 89
imp 13559 13562
imp 13563 89
imp 13564 89
imp 1417 13565
imp 13566 89
imp 13567 89
imp 10277 13568
imp 13569 89
imp 13570 89
all 13571
imp 13572 89
= 10138 680
imp 13574 89
all 13575
imp 13576 89
imp 13577 2516
= 6088 2554
imp 13579 89
all 13580
imp 13581 89
imp 13582 206
imp 13583 89
imp 13578 13584
imp 13585 89
imp 13573 13586
all 13587
imp 13588 89
imp 207 13589
imp 13590 89
imp 13554 13591
imp 13542 13592
spec 13593 17 4982
= 1503 876
imp 13595 89
all 13596
imp 13597 89
imp 10709 13086
imp 13598 13599
= 2816 17
imp 13601 89
all 13602
imp 13603 89
= 2816 5
imp 13605 89
all 13606
imp 13607 89
imp 123 13608
imp 13604 13609
all 13610
spec 140 142 4982
spec 13611 253 13612
spec 13600 680 13613
spec 117 142 4982
mp 13080 13614 13615
mp 9959 13616 4982
mp 13024 13594 13617
mp 13245 13618 4982
mp 1234 4982 4982
intro 13620
intro 13621
mp 13538 13619 13622
intro 13623
dne 13624
subst 206 0 17 4982 9527
mp 1233 13625 13626
intro 13627
mp 13508 13515 13628
mp 654 13507 13629
imp 4427 441
imp 12850 441
all 13632
= 371 256
imp 13634 89
all 13635
imp 13636 89
spec 1864 253 4982
spec 375 142 4982
mp 13637 13638 13639
spec 13633 5 13640
spec 13631 1 13641
mp 4485 13642 4982
mp 441 13630 13643
mp 13498 13499 13644
= 1 163
refl 70
law 13647
subst 13646 70 0 4982 13648
mp 13494 13645 13649
intro 13650
subst 207 70 127 13493 13651
mp 1387 4982 13652
imp 10307 2634
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 2524 10322
imp 10316 13659
imp 13660 89
imp 13658 13661
imp 13662 89
imp 13663 89
imp 4244 13664
imp 13665 89
imp 13666 89
imp 10277 13667
imp 13668 89
imp 13669 89
all 13670
imp 13671 89
imp 13672 89
all 13673
+ 5416 1
= 13675 51
imp 13676 89
all 13677
imp 13678 89
imp 13679 1415
v n20
* 5 13681
s 13682
+ 13683 1
= 13684 403
imp 13685 89
all 13686
imp 13687 89
+ 408 13682
= 142 13689
imp 13690 89
all 13691
imp 13692 89
imp 13693 89
imp 13688 13694
imp 13695 89
imp 322 13696
imp 1011 13697
all 13698
all 13699
imp 13700 1046
imp 13701 89
imp 13702 89
imp 393 13703
imp 13704 89
imp 13705 89
all 13706
imp 13707 89
imp 13708 89
all 13709
imp 13710 89
imp 13711 1418
imp 13712 89
imp 13713 89
all 13714
imp 13715 89
= 378 5416
imp 13717 89
all 13718
imp 13719 89
* 5416 1
= 13721 5
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
imp 1234 13726
imp 13720 13727
imp 13728 89
imp 13716 13729
imp 13730 89
imp 13731 89
imp 1417 13732
imp 13733 89
imp 13734 89
imp 13680 13735
imp 13736 89
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
all 13741
imp 13742 89
spec 1736 1511 4982
spec 13743 127 13744
= 10138 1296
imp 13746 89
all 13747
imp 13748 89
= 5 680
imp 13749 13750
s 1296
+ 13752 1
= 13753 2554
imp 13754 89
all 13755
imp 13756 89
imp 13757 1415
imp 13758 89
imp 13751 13759
imp 13760 89
imp 13711 1588
imp 13762 89
imp 13763 89
all 13764
imp 13765 89
imp 1553 13726
imp 13720 13767
imp 13768 89
imp 13766 13769
imp 13770 89
imp 13771 89
imp 1572 13772
imp 13773 89
imp 13774 89
imp 13680 13775
imp 13776 89
imp 13777 89
all 13778
imp 13779 89
imp 13780 89
all 13781
+ 5468 1
= 13783 51
imp 13784 89
all 13785
imp 13786 89
imp 13787 1415
v n21
* 5 13789
s 13790
+ 13791 1
= 13792 403
imp 13793 89
all 13794
imp 13795 89
+ 408 13790
= 142 13797
imp 13798 89
all 13799
imp 13800 89
imp 13801 89
imp 13796 13802
imp 13803 89
imp 322 13804
imp 1011 13805
all 13806
all 13807
imp 13808 1046
imp 13809 89
imp 13810 89
imp 393 13811
imp 13812 89
imp 13813 89
all 13814
imp 13815 89
imp 13816 89
all 13817
imp 13818 89
imp 13819 1418
imp 13820 89
imp 13821 89
all 13822
imp 13823 89
= 378 5468
imp 13825 89
all 13826
imp 13827 89
* 5468 1
= 13829 5
imp 13830 89
all 13831
imp 13832 89
imp 13833 89
imp 1234 13834
imp 13828 13835
imp 13836 89
imp 13824 13837
imp 13838 89
imp 13839 89
imp 1417 13840
imp 13841 89
imp 13842 89
imp 13788 13843
imp 13844 89
imp 13845 89
all 13846
imp 13847 89
imp 13848 89
all 13849
imp 13850 89
spec 1736 2823 4982
spec 13851 17 13852
= 10272 3234
imp 13854 89
all 13855
imp 13856 89
= 17 777
imp 13857 13858
s 3234
+ 13860 1
= 13861 3214
imp 13862 89
all 13863
imp 13864 89
imp 13865 1233
imp 13866 89
imp 13859 13867
imp 13868 89
= 2554 1296
imp 13870 89
= 10272 777
imp 13872 89
all 13873
imp 13874 89
= 5 777
imp 13875 13876
= 5819 3214
imp 13878 89
all 13879
imp 13880 89
imp 13881 1415
imp 13882 89
imp 13877 13883
imp 13679 1233
imp 1180 13697
all 13886
all 13887
imp 13888 1367
imp 13889 89
imp 13890 89
imp 393 13891
imp 13892 89
imp 13893 89
all 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
imp 13899 2586
imp 13900 89
imp 13901 89
all 13902
imp 13903 89
imp 2596 13726
imp 13720 13905
imp 13906 89
imp 13904 13907
imp 13908 89
imp 13909 89
imp 5541 13910
imp 13911 89
imp 13912 89
imp 13885 13913
imp 13914 89
imp 13915 89
all 13916
imp 13917 89
imp 13819 3263
imp 13919 89
imp 13920 89
all 13921
imp 13922 89
imp 3273 13834
imp 13828 13924
imp 13925 89
imp 13923 13926
imp 13927 89
imp 13928 89
imp 4388 13929
imp 13930 89
imp 13931 89
imp 13788 13932
imp 13933 89
imp 13934 89
all 13935
imp 13936 89
= 13675 810
imp 13938 89
all 13939
imp 13940 89
imp 13941 6492
= 4433 5416
imp 13943 89
all 13944
imp 13945 89
imp 13946 206
imp 13947 89
imp 13942 13948
imp 13949 89
imp 13937 13950
all 13951
imp 13952 89
imp 2524 13953
* 3234 2823
s 13955
= 5976 13956
imp 13957 89
all 13958
imp 13959 89
* 1 13956
+ 13961 673
= 2554 13962
imp 13963 89
all 13964
imp 13965 89
imp 13966 89
imp 13960 13967
imp 13968 89
= 2546 1511
imp 13970 89
all 13971
imp 13972 89
= 3202 2823
imp 13974 89
all 13975
imp 13976 89
* 4432 2554
s 13978
= 7 13979
imp 13980 89
all 13981
imp 13982 89
* 1 13979
+ 13984 5
= 3214 13985
imp 13986 89
all 13987
imp 13988 89
imp 13989 89
imp 13983 13990
imp 13991 89
+ 6275 1
= 13993 51
imp 13994 89
all 13995
imp 13996 89
imp 13997 1415
v n22
* 5 13999
s 14000
+ 14001 1
= 14002 403
imp 14003 89
all 14004
imp 14005 89
+ 408 14000
= 142 14007
imp 14008 89
all 14009
imp 14010 89
imp 14011 89
imp 14006 14012
imp 14013 89
imp 322 14014
imp 1011 14015
all 14016
all 14017
imp 14018 1046
imp 14019 89
imp 14020 89
imp 393 14021
imp 14022 89
imp 14023 89
all 14024
imp 14025 89
imp 14026 89
all 14027
imp 14028 89
imp 14029 1418
imp 14030 89
imp 14031 89
all 14032
imp 14033 89
= 378 6275
imp 14035 89
all 14036
imp 14037 89
* 6275 1
= 14039 5
imp 14040 89
all 14041
imp 14042 89
imp 14043 89
imp 1234 14044
imp 14038 14045
imp 14046 89
imp 14034 14047
imp 14048 89
imp 14049 89
imp 1417 14050
imp 14051 89
imp 14052 89
imp 13998 14053
imp 14054 89
imp 14055 89
all 14056
imp 14057 89
= 13783 1249
imp 14059 89
all 14060
imp 14061 89
imp 14062 6634
= 4728 5468
imp 14064 89
all 14065
imp 14066 89
imp 14067 206
imp 14068 89
imp 14063 14069
imp 14070 89
imp 14058 14071
all 14072
imp 14073 89
imp 207 14074
imp 14075 89
imp 13992 14076
imp 13977 14077
spec 14078 255 4982
= 5819 1511
imp 14080 89
all 14081
imp 14082 89
= 2546 3234
imp 14084 89
all 14085
imp 14086 89
= 3202 4432
imp 14088 89
all 14089
imp 14090 89
= 4433 5
imp 14092 89
all 14093
imp 14094 89
imp 14095 12351
imp 14091 14096
= 6555 17
imp 14098 89
all 14099
imp 14100 89
= 6555 5
imp 14102 89
all 14103
imp 14104 89
imp 123 14105
imp 14101 14106
all 14107
spec 140 680 4982
spec 14108 1296 14109
spec 14097 1249 14110
spec 117 680 4982
mp 14087 14111 14112
mp 14083 14113 4982
mp 13973 14079 14114
mp 13969 14115 4982
mp 13952 4982 4982
intro 14117
intro 14118
mp 13954 14116 14119
intro 14120
dne 14121
spec 13951 5 14122
mp 13918 14123 4982
mp 13877 4982 4982
intro 14125
intro 14126
mp 13884 14124 14127
intro 14128
dne 14129
= 6007 3234
imp 14131 89
all 14132
imp 14133 89
= 6149 6
imp 14135 89
all 14136
imp 14137 89
= 13675 5
imp 14139 89
all 14140
imp 14141 89
imp 14138 14142
spec 464 2554 4982
spec 14143 680 14144
= 3214 1
imp 14146 89
= 6149 5
imp 14148 89
all 14149
imp 14150 89
imp 14147 14151
imp 14142 14152
spec 225 2554 4982
spec 14153 1296 14154
mp 13857 14155 4982
mp 13871 14156 4982
mp 14134 14145 14157
mp 13875 14130 14158
= 18 25
imp 1292 12800
all 14161
all 14162
= 5976 1298
imp 14164 89
all 14165
imp 14166 89
+ 1303 673
= 17 14168
imp 14169 89
all 14170
imp 14171 89
imp 14172 89
imp 14167 14173
imp 14174 89
imp 14175 89
imp 14163 14176
imp 14177 89
imp 14178 89
imp 393 14179
imp 14180 89
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
all 14185
imp 14186 89
imp 3213 13333
all 14188
all 14189
= 6088 3236
imp 14191 89
all 14192
imp 14193 89
+ 3241 680
= 17 14195
imp 14196 89
all 14197
imp 14198 89
imp 14199 89
imp 14194 14200
imp 14201 89
imp 14202 89
imp 14190 14203
imp 14204 89
imp 14205 89
imp 393 14206
imp 14207 89
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
all 14212
imp 14213 89
imp 13819 2634
imp 14215 89
imp 14216 89
all 14217
imp 14218 89
imp 2524 13834
imp 13828 14220
imp 14221 89
imp 14219 14222
imp 14223 89
imp 14224 89
imp 4244 14225
imp 14226 89
imp 14227 89
imp 13788 14228
imp 14229 89
imp 14230 89
all 14231
imp 14232 89
imp 14233 206
imp 14214 14234
* 5 6006
s 14236
+ 14237 1
= 14238 403
imp 14239 89
all 14240
imp 14241 89
+ 408 14236
= 142 14243
imp 14244 89
all 14245
imp 14246 89
imp 14247 89
imp 14242 14248
imp 14249 89
imp 322 14250
imp 8139 14251
all 14252
all 14253
= 254 8144
imp 14255 89
all 14256
imp 14257 89
+ 8149 142
= 17 14259
imp 14260 89
all 14261
imp 14262 89
imp 14263 89
imp 14258 14264
imp 14265 89
imp 14266 89
imp 14254 14267
imp 14268 89
imp 14269 89
imp 393 14270
imp 14271 89
imp 14272 89
all 14273
imp 14274 89
imp 14275 89
all 14276
imp 14277 89
imp 14058 206
imp 14278 14279
all 14280
= 59 4432
imp 14282 89
all 14283
imp 14284 89
= 1 3234
imp 2348 14286
imp 14285 14287
all 14288
imp 14289 89
imp 13317 14290
imp 14291 89
= 1 3214
imp 2348 14293
imp 8595 14294
all 14295
imp 14296 89
imp 10316 14297
imp 14298 89
= 59 5468
imp 14300 89
all 14301
imp 14302 89
= 1 5416
imp 2348 14304
imp 14303 14305
all 14306
imp 14307 89
imp 13720 14308
imp 14309 89
= 378 4432
imp 14311 89
all 14312
imp 14313 89
= 59 4397
imp 14315 89
all 14316
imp 14317 89
= 1 4432
imp 2348 14319
imp 14318 14320
all 14321
imp 14322 89
imp 14314 14323
imp 14324 89
= 3214 3234
imp 14326 89
* 5 6148
s 14328
+ 14329 1
= 14330 403
imp 14331 89
all 14332
imp 14333 89
+ 408 14328
= 142 14335
imp 14336 89
all 14337
imp 14338 89
imp 14339 89
imp 14334 14340
imp 14341 89
imp 322 14342
imp 1011 14343
all 14344
all 14345
imp 14346 1082
imp 14347 89
imp 14348 89
imp 393 14349
imp 14350 89
imp 14351 89
all 14352
imp 14353 89
imp 14354 89
all 14355
imp 14356 89
+ 6414 1
= 14358 51
imp 14359 89
all 14360
imp 14361 89
imp 14362 1415
v n23
* 5 14364
s 14365
+ 14366 1
= 14367 403
imp 14368 89
all 14369
imp 14370 89
+ 408 14365
= 142 14372
imp 14373 89
all 14374
imp 14375 89
imp 14376 89
imp 14371 14377
imp 14378 89
imp 322 14379
imp 1011 14380
all 14381
all 14382
imp 14383 1046
imp 14384 89
imp 14385 89
imp 393 14386
imp 14387 89
imp 14388 89
all 14389
imp 14390 89
imp 14391 89
all 14392
imp 14393 89
imp 14394 1418
imp 14395 89
imp 14396 89
all 14397
imp 14398 89
= 378 6414
imp 14400 89
all 14401
imp 14402 89
* 6414 1
= 14404 5
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
imp 1234 14409
imp 14403 14410
imp 14411 89
imp 14399 14412
imp 14413 89
imp 14414 89
imp 1417 14415
imp 14416 89
imp 14417 89
imp 14363 14418
imp 14419 89
imp 14420 89
all 14421
imp 14422 89
imp 14423 206
imp 14357 14424
all 14425
all 14426
imp 14327 14427
imp 14325 14428
imp 14310 14429
= 59 6275
imp 14431 89
all 14432
imp 14433 89
= 1 5468
imp 2348 14435
imp 14434 14436
all 14437
imp 14438 89
imp 13828 14439
imp 14440 89
= 5416 5
imp 14442 89
+ 6534 1
= 14444 51
imp 14445 89
all 14446
imp 14447 89
imp 14448 1415
v n24
* 5 14450
s 14451
+ 14452 1
= 14453 403
imp 14454 89
all 14455
imp 14456 89
+ 408 14451
= 142 14458
imp 14459 89
all 14460
imp 14461 89
imp 14462 89
imp 14457 14463
imp 14464 89
imp 322 14465
imp 1011 14466
all 14467
all 14468
imp 14469 1046
imp 14470 89
imp 14471 89
imp 393 14472
imp 14473 89
imp 14474 89
all 14475
imp 14476 89
imp 14477 89
all 14478
imp 14479 89
imp 14480 1418
imp 14481 89
imp 14482 89
all 14483
imp 14484 89
= 378 6534
imp 14486 89
all 14487
imp 14488 89
* 6534 1
= 14490 5
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
imp 1234 14495
imp 14489 14496
imp 14497 89
imp 14485 14498
imp 14499 89
imp 14500 89
imp 1417 14501
imp 14502 89
imp 14503 89
imp 14449 14504
imp 14505 89
imp 14506 89
all 14507
imp 14508 89
imp 14509 206
imp 1093 14510
all 14511
all 14512
imp 14443 14513
imp 4277 14514
imp 14441 14515
all 14516
spec 4325 2554 4982
spec 14517 1296 14518
spec 14430 142 14519
mp 14299 14520 4982
mp 14292 14521 4982
mp 13871 14522 4982
spec 14281 127 14523
spec 14235 1 14524
mp 14187 14525 4982
mp 13780 14526 4982
refl 8
law 14528
subst 14160 1 0 14527 14529
subst 8033 8025 5 8038 14530
imp 13679 1350
* 673 142
= 14533 0
imp 14534 1350
imp 1292 13697
all 14536
all 14537
imp 14538 1312
imp 14539 89
imp 14540 89
imp 393 14541
imp 14542 89
imp 14543 89
all 14544
imp 14545 89
imp 14546 89
all 14547
imp 14548 89
* 680 255
= 64 14550
imp 14551 89
imp 14549 14552
imp 14553 89
imp 14554 89
all 14555
imp 14556 89
imp 14534 89
imp 14558 13726
imp 13720 14559
imp 14560 89
imp 14557 14561
imp 14562 89
imp 14563 89
imp 14535 14564
imp 14565 89
imp 14566 89
imp 14532 14567
imp 14568 89
imp 14569 89
all 14570
imp 14571 89
imp 13787 1509
= 14550 0
imp 14574 1509
imp 3213 13805
all 14576
all 14577
imp 14578 3250
imp 14579 89
imp 14580 89
imp 393 14581
imp 14582 89
imp 14583 89
all 14584
imp 14585 89
imp 14586 89
all 14587
imp 14588 89
* 777 673
= 64 14590
imp 14591 89
imp 14589 14592
imp 14593 89
imp 14594 89
all 14595
imp 14596 89
imp 14574 89
imp 14598 13834
imp 13828 14599
imp 14600 89
imp 14597 14601
imp 14602 89
imp 14603 89
imp 14575 14604
imp 14605 89
imp 14606 89
imp 14573 14607
imp 14608 89
imp 14609 89
all 14610
imp 14611 89
imp 13787 1350
imp 3208 1350
imp 1292 13805
all 14615
all 14616
imp 14617 1312
imp 14618 89
imp 14619 89
imp 393 14620
imp 14621 89
imp 14622 89
all 14623
imp 14624 89
imp 14625 89
all 14626
imp 14627 89
imp 14628 3263
imp 14629 89
imp 14630 89
all 14631
imp 14632 89
imp 14633 13926
imp 14634 89
imp 14635 89
imp 14614 14636
imp 14637 89
imp 14638 89
imp 14613 14639
imp 14640 89
imp 14641 89
all 14642
imp 14643 89
= 127 25
imp 14233 14645
imp 14644 14646
imp 14612 14647
imp 13997 2523
= 14590 0
imp 14650 2523
imp 8139 14015
all 14652
all 14653
imp 14654 8158
imp 14655 89
imp 14656 89
imp 393 14657
imp 14658 89
imp 14659 89
all 14660
imp 14661 89
imp 14662 89
all 14663
imp 14664 89
* 810 680
= 64 14666
imp 14667 89
imp 14665 14668
imp 14669 89
imp 14670 89
all 14671
imp 14672 89
imp 14650 89
imp 14674 14044
imp 14038 14675
imp 14676 89
imp 14673 14677
imp 14678 89
imp 14679 89
imp 14651 14680
imp 14681 89
imp 14682 89
imp 14649 14683
imp 14684 89
imp 14685 89
all 14686
imp 14687 89
imp 13997 1233
imp 1180 14015
all 14690
all 14691
imp 14692 1367
imp 14693 89
imp 14694 89
imp 393 14695
imp 14696 89
imp 14697 89
all 14698
imp 14699 89
imp 14700 89
all 14701
imp 14702 89
imp 14703 5671
imp 14704 89
imp 14705 89
all 14706
imp 14707 89
imp 5677 14044
imp 14038 14709
imp 14710 89
imp 14708 14711
imp 14712 89
imp 14713 89
imp 5669 14714
imp 14715 89
imp 14716 89
imp 14689 14717
imp 14718 89
imp 14719 89
all 14720
imp 14721 89
imp 14029 2586
imp 14723 89
imp 14724 89
all 14725
imp 14726 89
imp 2596 14044
imp 14038 14728
imp 14729 89
imp 14727 14730
imp 14731 89
imp 14732 89
imp 5645 14733
imp 14734 89
imp 14735 89
imp 13998 14736
imp 14737 89
imp 14738 89
all 14739
imp 14740 89
= 142 8
imp 14741 14742
imp 14722 14743
imp 14688 14744
all 14745
imp 14362 1350
= 14666 0
imp 14748 1350
imp 1292 14380
all 14750
all 14751
imp 14752 1312
imp 14753 89
imp 14754 89
imp 393 14755
imp 14756 89
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
all 14761
imp 14762 89
* 1249 777
= 64 14764
imp 14765 89
imp 14763 14766
imp 14767 89
imp 14768 89
all 14769
imp 14770 89
imp 14748 89
imp 14772 14409
imp 14403 14773
imp 14774 89
imp 14771 14775
imp 14776 89
imp 14777 89
imp 14749 14778
imp 14779 89
imp 14780 89
imp 14747 14781
imp 14782 89
imp 14783 89
all 14784
imp 14785 89
imp 14362 1233
imp 1180 14380
all 14788
all 14789
imp 14790 1367
imp 14791 89
imp 14792 89
imp 393 14793
imp 14794 89
imp 14795 89
all 14796
imp 14797 89
imp 14798 89
all 14799
imp 14800 89
imp 14801 8079
imp 14802 89
imp 14803 89
all 14804
imp 14805 89
imp 8085 14409
imp 14403 14807
imp 14808 89
imp 14806 14809
imp 14810 89
imp 14811 89
imp 9082 14812
imp 14813 89
imp 14814 89
imp 14787 14815
imp 14816 89
imp 14817 89
all 14818
imp 14819 89
imp 14394 3263
imp 14821 89
imp 14822 89
all 14823
imp 14824 89
imp 3273 14409
imp 14403 14826
imp 14827 89
imp 14825 14828
imp 14829 89
imp 14830 89
imp 4388 14831
imp 14832 89
imp 14833 89
imp 14363 14834
imp 14835 89
imp 14836 89
all 14837
imp 14838 89
imp 14839 3067
imp 14820 14840
imp 14786 14841
all 14842
all 14843
imp 14448 1350
* 1249 142
= 14846 0
imp 14847 1350
imp 1292 14466
all 14849
all 14850
imp 14851 1312
imp 14852 89
imp 14853 89
imp 393 14854
imp 14855 89
imp 14856 89
all 14857
imp 14858 89
imp 14859 89
all 14860
imp 14861 89
* 1511 255
= 64 14863
imp 14864 89
imp 14862 14865
imp 14866 89
imp 14867 89
all 14868
imp 14869 89
imp 14847 89
imp 14871 14495
imp 14489 14872
imp 14873 89
imp 14870 14874
imp 14875 89
imp 14876 89
imp 14848 14877
imp 14878 89
imp 14879 89
imp 14845 14880
imp 14881 89
imp 14882 89
all 14883
imp 14884 89
imp 14448 1233
imp 1180 14466
all 14887
all 14888
imp 14889 1367
imp 14890 89
imp 14891 89
imp 393 14892
imp 14893 89
imp 14894 89
all 14895
imp 14896 89
imp 14897 89
all 14898
imp 14899 89
imp 14900 8171
imp 14901 89
imp 14902 89
all 14903
imp 14904 89
imp 8177 14495
imp 14489 14906
imp 14907 89
imp 14905 14908
imp 14909 89
imp 14910 89
imp 8318 14911
imp 14912 89
imp 14913 89
imp 14886 14914
imp 14915 89
imp 14916 89
all 14917
imp 14918 89
imp 14480 1588
imp 14920 89
imp 14921 89
all 14922
imp 14923 89
imp 1553 14495
imp 14489 14925
imp 14926 89
imp 14924 14927
imp 14928 89
imp 14929 89
imp 1572 14930
imp 14931 89
imp 14932 89
imp 14449 14933
imp 14934 89
imp 14935 89
all 14936
imp 14937 89
imp 14938 3067
imp 14919 14939
imp 14885 14940
all 14941
all 14942
all 14943
imp 207 14944
imp 2596 14945
imp 14310 14946
+ 13681 1
= 14948 51
imp 14949 89
all 14950
imp 14951 89
imp 14952 1350
v n25
* 5 14954
s 14955
+ 14956 1
= 14957 403
imp 14958 89
all 14959
imp 14960 89
+ 408 14955
= 142 14962
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
imp 14961 14967
imp 14968 89
imp 322 14969
imp 1292 14970
all 14971
all 14972
imp 14973 1312
imp 14974 89
imp 14975 89
imp 393 14976
imp 14977 89
imp 14978 89
all 14979
imp 14980 89
imp 14981 89
all 14982
imp 14983 89
imp 14984 2997
imp 14985 89
imp 14986 89
all 14987
imp 14988 89
= 378 13681
imp 14990 89
all 14991
imp 14992 89
* 13681 1
= 14994 5
imp 14995 89
all 14996
imp 14997 89
imp 14998 89
imp 2966 14999
imp 14993 15000
imp 15001 89
imp 14989 15002
imp 15003 89
imp 15004 89
imp 2995 15005
imp 15006 89
imp 15007 89
imp 14953 15008
imp 15009 89
imp 15010 89
all 15011
imp 15012 89
imp 14952 1233
imp 1180 14970
all 15015
all 15016
imp 15017 1367
imp 15018 89
imp 15019 89
imp 393 15020
imp 15021 89
imp 15022 89
all 15023
imp 15024 89
imp 15025 89
all 15026
imp 15027 89
imp 15028 2634
imp 15029 89
imp 15030 89
all 15031
imp 15032 89
imp 2524 14999
imp 14993 15034
imp 15035 89
imp 15033 15036
imp 15037 89
imp 15038 89
imp 2618 15039
imp 15040 89
imp 15041 89
imp 15014 15042
imp 15043 89
imp 15044 89
all 15045
imp 15046 89
imp 14952 1415
imp 1011 14970
all 15049
all 15050
imp 15051 1046
imp 15052 89
imp 15053 89
imp 393 15054
imp 15055 89
imp 15056 89
all 15057
imp 15058 89
imp 15059 89
all 15060
imp 15061 89
imp 15062 1588
imp 15063 89
imp 15064 89
all 15065
imp 15066 89
imp 1553 14999
imp 14993 15068
imp 15069 89
imp 15067 15070
imp 15071 89
imp 15072 89
imp 1572 15073
imp 15074 89
imp 15075 89
imp 15048 15076
imp 15077 89
imp 15078 89
all 15079
imp 15080 89
imp 15081 3067
imp 15047 15082
imp 15013 15083
all 15084
all 15085
all 15086
imp 207 15087
imp 1702 15088
imp 14441 15089
all 15090
spec 3078 2554 4982
spec 15091 255 15092
spec 14947 127 15093
mp 14299 15094 4982
mp 2524 4982 4982
intro 15096
intro 15097
mp 13954 14116 15098
intro 15099
dne 15100
mp 2524 15095 15101
= 0 127
spec 7483 127 7484
imp 14190 3250
imp 15105 89
imp 15106 89
imp 393 15107
imp 15108 89
imp 15109 89
all 15110
imp 15111 89
imp 15112 89
all 15113
imp 15114 89
imp 15115 441
imp 770 14251
all 15117
all 15118
imp 15119 864
imp 15120 89
imp 15121 89
imp 393 15122
imp 15123 89
imp 15124 89
all 15125
imp 15126 89
imp 15127 89
all 15128
imp 15129 89
imp 15130 441
all 15131
= 371 3234
imp 15133 89
all 15134
imp 15135 89
spec 1864 1296 4982
spec 375 680 4982
mp 15136 15137 15138
spec 15132 142 15139
spec 15116 127 15140
mp 14187 15141 4982
mp 540 15104 15142
subst 5576 127 0 4982 9292
mp 15103 15143 15144
intro 15145
mp 1387 15102 15146
spec 14844 17 15147
spec 14746 5 15148
spec 14648 1 15149
imp 1415 1509
imp 14589 9263
imp 15152 89
imp 15153 89
all 15154
imp 15155 89
imp 1702 13834
imp 13828 15157
imp 15158 89
imp 15156 15159
imp 15160 89
imp 15161 89
imp 15151 15162
imp 15163 89
imp 15164 89
imp 14573 15165
imp 15166 89
imp 15167 89
all 15168
imp 15169 89
subst 15170 673 1138 4982 4982
mp 14572 15150 15171
mp 13918 15172 4982
mp 13780 15173 4982
subst 5869 8 5 14531 15174
subst 5869 5 777 14159 15175
intro 15176
mp 13859 4982 15177
mp 13882 4982 4982
intro 15179
intro 15180
mp 13884 14124 15181
intro 15182
dne 15183
= 5819 13860
imp 15185 89
all 15186
imp 15187 89
s 4432
= 4433 15189
imp 15190 89
all 15191
imp 15192 89
+ 15189 1
= 15194 5
imp 15195 89
all 15196
imp 15197 89
imp 15198 14095
imp 15193 15199
= 4728 17
imp 15201 89
all 15202
imp 15203 89
= 4728 5
imp 15205 89
all 15206
imp 15207 89
imp 123 15208
imp 15204 15209
all 15210
spec 140 1296 4982
spec 15211 13752 15212
spec 15200 2554 15213
= 4433 6
imp 15215 89
all 15216
imp 15217 89
imp 12351 15218
spec 190 680 4982
spec 15219 1296 15220
mp 14087 15221 14112
mp 15188 15214 15222
mp 13865 15223 4982
mp 13881 15184 15224
subst 5869 5 0 15225 15175
intro 15226
mp 13866 15178 15227
intro 15228
mp 13869 4982 15229
intro 15230
+ 0 5
= 15232 1
imp 10276 4718
imp 7278 4718
= 184 3214
imp 15236 89
all 15237
imp 15238 89
imp 15239 10293
all 15240
all 15241
* 7288 5
s 15243
= 752 15244
imp 15245 89
all 15246
imp 15247 89
* 1 15244
+ 15249 127
= 17 15250
imp 15251 89
all 15252
imp 15253 89
imp 15254 89
imp 15248 15255
imp 15256 89
imp 15257 89
imp 15242 15258
imp 15259 89
imp 15260 89
imp 393 15261
imp 15262 89
imp 15263 89
all 15264
imp 15265 89
imp 15266 89
all 15267
imp 15268 89
= 7289 6561
imp 15270 89
all 15271
imp 15272 89
imp 15273 89
imp 7287 15274
imp 15275 89
imp 15276 89
imp 15269 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
imp 7283 15282
imp 10316 15283
imp 15284 89
imp 15235 15285
imp 15286 89
imp 15287 89
imp 15234 15288
imp 15289 89
imp 10276 1509
imp 7278 1509
imp 3213 10293
all 15293
all 15294
imp 15295 3250
imp 15296 89
imp 15297 89
imp 393 15298
imp 15299 89
imp 15300 89
all 15301
imp 15302 89
imp 15303 89
all 15304
imp 15305 89
imp 15306 15277
imp 15307 89
imp 15308 89
all 15309
imp 15310 89
imp 7283 15311
imp 10316 15312
imp 15313 89
imp 15292 15314
imp 15315 89
imp 15316 89
imp 15291 15317
imp 15318 89
imp 13679 2523
imp 5890 2523
imp 8139 13697
all 15322
all 15323
imp 15324 8158
imp 15325 89
imp 15326 89
imp 393 15327
imp 15328 89
imp 15329 89
all 15330
imp 15331 89
imp 15332 89
all 15333
imp 15334 89
= 5901 6668
imp 15336 89
all 15337
imp 15338 89
imp 15339 89
imp 5899 15340
imp 15341 89
imp 15342 89
imp 15335 15343
imp 15344 89
imp 15345 89
all 15346
imp 15347 89
imp 5895 15348
imp 13720 15349
imp 15350 89
imp 15321 15351
imp 15352 89
imp 15353 89
imp 15320 15354
imp 15355 89
imp 13679 206
imp 5890 206
imp 770 13697
all 15359
all 15360
imp 15361 864
imp 15362 89
imp 15363 89
imp 393 15364
imp 15365 89
imp 15366 89
all 15367
imp 15368 89
imp 15369 89
all 15370
imp 15371 89
imp 15372 15343
imp 15373 89
imp 15374 89
all 15375
imp 15376 89
imp 5895 15377
imp 13720 15378
imp 15379 89
imp 15358 15380
imp 15381 89
imp 15382 89
imp 15357 15383
imp 15384 89
= 255 1
imp 15385 15386
imp 15356 15387
= 6007 8720
imp 15389 89
all 15390
imp 15391 89
imp 15392 89
imp 6005 15393
imp 15394 89
imp 15395 89
imp 13819 15396
imp 15397 89
imp 15398 89
all 15399
imp 15400 89
imp 6001 15401
imp 13828 15402
imp 15403 89
imp 5997 15404
imp 15405 89
imp 15406 89
imp 13788 15407
imp 15408 89
imp 13787 206
imp 5996 206
imp 770 13805
all 15412
all 15413
imp 15414 864
imp 15415 89
imp 15416 89
imp 393 15417
imp 15418 89
imp 15419 89
all 15420
imp 15421 89
imp 15422 89
all 15423
imp 15424 89
imp 15425 15396
imp 15426 89
imp 15427 89
all 15428
imp 15429 89
imp 6001 15430
imp 13828 15431
imp 15432 89
imp 15411 15433
imp 15434 89
imp 15435 89
imp 15410 15436
imp 15437 89
imp 15438 119
imp 15409 15439
all 15440
= 254 10144
imp 15442 89
all 15443
imp 15444 89
imp 15445 89
imp 544 15446
imp 15447 89
imp 15448 89
imp 14029 15449
imp 15450 89
imp 15451 89
all 15452
imp 15453 89
imp 654 15454
imp 14038 15455
imp 15456 89
imp 1417 15457
imp 15458 89
imp 15459 89
imp 13998 15460
imp 15461 89
imp 13997 206
imp 770 14015
all 15464
all 15465
imp 15466 864
imp 15467 89
imp 15468 89
imp 393 15469
imp 15470 89
imp 15471 89
all 15472
imp 15473 89
imp 15474 89
all 15475
imp 15476 89
imp 15477 15449
imp 15478 89
imp 15479 89
all 15480
imp 15481 89
imp 654 15482
imp 14038 15483
imp 15484 89
imp 3095 15485
imp 15486 89
imp 15487 89
imp 15463 15488
imp 15489 89
imp 15490 119
imp 15462 15491
all 15492
all 15493
spec 4366 2554 4982
spec 15494 1249 15495
spec 15441 142 15496
spec 15388 777 15497
imp 1939 2523
imp 8139 952
all 15500
all 15501
imp 15502 8158
imp 15503 89
imp 15504 89
imp 393 15505
imp 15506 89
imp 15507 89
all 15508
imp 15509 89
imp 15510 89
all 15511
imp 15512 89
= 5901 1949
imp 15514 89
all 15515
imp 15516 89
imp 15517 89
imp 5899 15518
imp 15519 89
imp 15520 89
imp 15513 15521
imp 15522 89
imp 15523 89
all 15524
imp 15525 89
imp 5895 15526
imp 1896 15527
imp 15528 89
imp 15321 15529
imp 15530 89
imp 15531 89
imp 15499 15532
imp 15533 89
refl 2554
law 15535
subst 14293 2554 1296 4982 15536
subst 15534 1296 2554 15537 4982
mp 15319 15498 15538
mp 15290 15539 4982
imp 1292 10159
all 15541
all 15542
imp 15543 14176
imp 15544 89
imp 15545 89
imp 393 15546
imp 15547 89
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
all 15552
imp 15553 89
imp 15295 14203
imp 15555 89
imp 15556 89
imp 393 15557
imp 15558 89
imp 15559 89
all 15560
imp 15561 89
imp 15562 89
all 15563
imp 15564 89
imp 14233 2417
imp 15565 15566
imp 15324 14267
imp 15568 89
imp 15569 89
imp 393 15570
imp 15571 89
imp 15572 89
all 15573
imp 15574 89
imp 15575 89
all 15576
imp 15577 89
imp 14058 3567
imp 15578 15579
all 15580
imp 13808 1082
imp 15582 89
imp 15583 89
imp 393 15584
imp 15585 89
imp 15586 89
all 15587
imp 15588 89
imp 15589 89
all 15590
imp 15591 89
imp 14423 2025
imp 15592 15593
all 15594
all 15595
imp 13720 15596
spec 4360 2554 4982
spec 15597 142 15598
mp 10316 4982 4982
intro 15600
intro 15601
mp 14298 4982 15602
intro 15603
dne 15604
mp 10316 15599 15605
spec 15581 127 15606
spec 15567 1 15607
imp 3213 417
all 15609
all 15610
imp 15611 14203
imp 15612 89
imp 15613 89
imp 393 15614
imp 15615 89
imp 15616 89
all 15617
imp 15618 89
imp 15619 89
all 15620
imp 15621 89
subst 15622 1296 2554 15537 4982
mp 15554 15608 15623
mp 13780 15624 4982
subst 119 142 777 15540 15625
spec 3 1 4982
subst 15233 1 777 15626 15627
= 18 13
spec 107 1296 4982
subst 14095 1296 2554 15537 15630
mp 13881 15184 15631
subst 15629 5 0 15632 14529
subst 8033 2 777 15628 15633
subst 5869 8 777 15634 15174
intro 15635
mp 13859 4982 15636
= 1296 2554
= 3234 1
imp 15639 89
imp 15198 15640
spec 204 1296 4982
spec 15641 2554 15642
mp 13865 15643 4982
mp 15638 15644 15537
intro 15645
dne 15646
intro 15647
mp 13866 15637 15648
intro 15649
mp 13869 4982 15650
intro 15651
mp 13871 15231 15652
intro 15653
dne 15654
mp 13869 4982 15655
intro 15656
gen 15657
mp 13782 13853 15658
intro 15659
dne 15660
mp 13761 4982 15661
intro 15662
gen 15663
mp 13674 13745 15664
intro 15665
dne 15666
intro 15667
gen 15668
mp 13489 13653 15669
intro 15670
intro 15671
mp 12566 4982 4982
intro 15673
intro 15674
mp 12568 4982 15675
intro 15676
dne 15677
mp 12566 15672 15678
intro 15679
mp 4485 4982 4982
intro 15681
intro 15682
mp 12568 4982 15683
intro 15684
dne 15685
mp 4485 15680 15686
intro 15687
mp 12569 4982 4982
intro 15689
intro 15690
mp 12571 4982 15691
intro 15692
dne 15693
mp 12569 15688 15694
intro 15695
mp 4455 4982 4982
intro 15697
intro 15698
mp 12571 4982 15699
intro 15700
dne 15701
mp 4455 15696 15702
intro 15703
mp 12572 15704 4982
mp 13492 4982 15705
intro 15706
gen 15707
mp 12574 4982 15708
intro 15709
dne 15710
mp 13454 4982 15711
intro 15712
gen 15713
mp 12577 13436 15714
intro 15715
dne 15716
mp 12565 4982 15717
intro 15718
mp 4500 13429 15719
intro 15720
dne 15721
mp 12565 4982 15722
intro 15723
gen 15724
mp 12530 12547 15725
intro 15726
dne 15727
intro 15728
intro 15729
gen 15730
intro 15731
gen 15732
mp 12209 12516 15733
spec 12171 17 15734
spec 12131 5 15735
mp 11149 15736 11189
mp 351 15737 4982
intro 15738
intro 15739
intro 15740
intro 15741
intro 15742
gen 15743
gen 15744
gen 15745
gen 15746
gen 15747
gen 15748
mp 4539 12093 15749
intro 15750
imp 1414 89
imp 476 2232
imp 136 15753
spec 229 5 4982
spec 15754 1 15755
imp 3537 3404
imp 15757 89
imp 15758 89
all 15759
imp 15760 89
imp 540 15761
imp 1248 15762
imp 15763 89
imp 7008 15764
imp 15765 89
imp 15766 89
imp 3523 15767
imp 15768 89
imp 15769 15761
imp 540 15770
imp 1248 15771
= 752 845
imp 15773 89
all 15774
imp 15775 89
imp 15776 89
imp 476 15777
imp 15778 89
imp 15779 89
imp 3659 15780
imp 15781 89
imp 15782 89
all 15783
imp 15784 89
imp 437 15785
imp 1552 15786
imp 15787 89
imp 1784 15788
imp 15789 89
imp 15790 89
imp 3645 15791
imp 15792 89
imp 15793 15785
imp 437 15794
imp 1552 15795
all 15796
spec 1825 127 4982
spec 15797 17 15798
spec 15772 5 15799
mp 1427 15800 4982
mp 654 15801 4982
mp 1851 15802 4982
spec 10712 1 10714
spec 10797 127 15804
= 5976 845
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
imp 7157 15810
imp 15811 89
imp 15812 89
imp 2439 15813
imp 15814 89
imp 15815 89
all 15816
imp 15817 89
imp 3382 15818
imp 1552 15819
imp 15820 89
imp 2425 15821
imp 15822 89
imp 15823 89
imp 2424 15824
imp 15825 89
imp 1378 10699
imp 11316 15827
imp 15826 15828
imp 3382 15829
imp 1552 15830
= 6088 1012
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
imp 7237 15836
imp 15837 89
imp 15838 89
imp 2853 15839
imp 15840 89
imp 15841 89
all 15842
imp 15843 89
imp 7233 15844
imp 2511 15845
imp 15846 89
imp 2822 15847
imp 15848 89
imp 15849 89
imp 2821 15850
imp 15851 89
imp 3659 10709
imp 10752 15853
imp 15852 15854
imp 7233 15855
imp 2511 15856
all 15857
= 5819 1100
imp 15859 89
all 15860
imp 15861 89
imp 15862 89
imp 5818 15863
imp 15864 89
imp 15865 89
imp 2632 15866
imp 15867 89
imp 15868 89
all 15869
imp 15870 89
imp 5814 15871
imp 2595 15872
imp 15873 89
imp 5541 15874
imp 15875 89
imp 15876 89
imp 2617 15877
imp 15878 89
= 6088 5
imp 15880 89
all 15881
imp 15882 89
imp 7877 15883
imp 3421 15884
imp 15879 15885
imp 5814 15886
imp 2595 15887
all 15888
all 15889
imp 3342 6506
imp 15891 89
imp 15892 89
all 15893
imp 15894 89
imp 540 15895
imp 3272 15896
imp 15897 89
imp 1351 15898
imp 15899 89
imp 15900 89
imp 3328 15901
imp 15902 89
imp 9767 3425
imp 3421 15904
imp 15903 15905
imp 540 15906
imp 3272 15907
all 15908
all 15909
all 15910
spec 3434 142 4982
spec 15911 127 15912
spec 15890 5 15913
spec 15858 17 15914
spec 15831 1 15915
mp 1248 15916 4982
mp 540 15917 4982
mp 3522 15918 4982
mp 827 15919 4982
mp 1224 15920 4982
mp 3425 15805 15921
mp 544 15922 4982
mp 10674 10675 15923
intro 15924
mp 1834 4982 4982
intro 15926
intro 15927
mp 1836 4982 15928
intro 15929
dne 15930
mp 1834 15925 15931
intro 15932
mp 544 4982 4982
intro 15934
intro 15935
mp 1836 4982 15936
intro 15937
dne 15938
mp 544 15933 15939
intro 15940
mp 1837 4982 4982
intro 15942
intro 15943
mp 1839 4982 15944
intro 15945
dne 15946
mp 1837 15941 15947
intro 15948
mp 1224 4982 4982
intro 15950
intro 15951
mp 1839 4982 15952
intro 15953
dne 15954
mp 1224 15949 15955
intro 15956
mp 1840 15957 4982
mp 89 4982 15958
intro 15959
gen 15960
mp 1842 15803 15961
intro 15962
dne 15963
intro 15964
mp 4646 11251 15965
mp 123 15756 15966
spec 15772 1 15799
mp 1427 15968 4982
mp 654 15969 4982
mp 3458 15970 4982
imp 1541 15813
imp 15972 89
imp 15973 89
all 15974
imp 15975 89
imp 3382 15976
imp 1552 15977
imp 15978 89
imp 1510 15979
imp 15980 89
imp 15981 89
imp 1508 15982
imp 15983 89
imp 1279 10699
imp 1719 15985
imp 15984 15986
imp 3382 15987
imp 1552 15988
imp 2523 1509
imp 8206 15839
imp 15991 89
imp 15992 89
all 15993
imp 15994 89
imp 7233 15995
imp 2511 15996
imp 15997 89
imp 15990 15998
imp 15999 89
imp 16000 89
imp 8192 16001
imp 16002 89
imp 10795 15853
imp 16003 16004
imp 7233 16005
imp 2511 16006
all 16007
spec 15890 17 15913
spec 16008 5 16009
spec 15989 1 16010
mp 1248 16011 4982
mp 540 16012 4982
mp 3417 16013 4982
mp 3421 16014 4982
mp 1129 16015 4982
mp 3425 15805 16016
mp 544 16017 4982
mp 10674 10675 16018
intro 16019
mp 1834 16020 15931
intro 16021
mp 544 16022 15939
intro 16023
mp 3446 4982 15944
intro 16025
dne 16026
mp 1837 16024 16027
intro 16028
mp 1129 4982 4982
intro 16030
intro 16031
mp 3446 4982 16032
intro 16033
dne 16034
mp 1129 16029 16035
intro 16036
mp 3447 16037 4982
mp 89 4982 16038
intro 16039
gen 16040
mp 3449 15971 16041
intro 16042
dne 16043
intro 16044
mp 1827 10667 16045
mp 219 15967 16046
intro 16047
mp 1233 4982 13626
intro 16049
mp 13508 13515 16050
mp 654 16048 16051
intro 16052
imp 8894 89
imp 16054 2226
spec 251 127 4982
spec 16055 51 16056
mp 15752 16057 4982
mp 1427 16053 16058
mp 119 4982 16059
intro 16060
= 371 398
imp 16062 89
all 16063
imp 16064 89
imp 16065 89
imp 1948 16066
imp 16067 89
imp 16068 89
imp 1129 16069
imp 16070 89
imp 16071 89
all 16072
imp 16073 89
imp 1945 16074
imp 1427 16075
imp 16076 89
imp 3130 16077
imp 16078 89
imp 16079 89
imp 3445 16080
imp 16081 89
= 371 937
imp 16083 89
all 16084
imp 16085 89
imp 16086 89
imp 1948 16087
imp 16088 89
imp 16089 89
imp 3537 16090
imp 16091 89
imp 16092 89
all 16093
imp 16094 89
imp 1945 16095
imp 1248 16096
imp 16097 89
imp 3130 16098
imp 16099 89
imp 16100 89
imp 3523 16101
imp 16102 89
imp 16103 206
spec 3508 127 4982
spec 16104 1 16105
= 184 937
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
imp 219 16111
imp 16112 89
imp 16113 89
imp 1279 16114
imp 16115 89
imp 16116 89
all 16117
imp 16118 89
imp 441 16119
imp 1248 16120
imp 16121 89
imp 1866 16122
imp 16123 89
imp 16124 89
imp 2316 16125
imp 16126 89
subst 16127 17 0 4982 4982
mp 16082 16106 16128
subst 3823 1 0 16129 5798
imp 1224 16069
imp 16131 89
imp 16132 89
all 16133
imp 16134 89
imp 1945 16135
imp 1427 16136
imp 16137 89
imp 1469 16138
imp 16139 89
imp 16140 89
imp 1416 16141
imp 16142 89
spec 16104 5 16105
imp 206 1233
imp 1378 16114
imp 16146 89
imp 16147 89
all 16148
imp 16149 89
imp 441 16150
imp 1248 16151
imp 16152 89
imp 16145 16153
imp 16154 89
imp 16155 89
imp 1349 16156
imp 16157 89
subst 16158 17 0 4982 4982
mp 16143 16144 16159
subst 2232 0 1 16130 16160
mp 119 4982 16161
intro 16162
mp 1234 16061 16163
intro 16164
dne 16165
mp 119 4982 16166
intro 16167
imp 15769 206
imp 1348 16169
imp 15793 206
imp 1507 16171
all 16172
spec 3478 127 4982
spec 16173 17 16174
spec 16170 1 16175
mp 1414 16176 4982
mp 3458 16177 4982
subst 3823 1 0 16178 5798
spec 16170 5 16175
mp 1414 16180 4982
mp 1851 16181 4982
subst 2232 0 1 16179 16182
mp 119 4982 16183
intro 16184
mp 15752 16168 16185
intro 16186
dne 16187
intro 16188
intro 16189
gen 16190
gen 16191
gen 16192
gen 16193
mp 4367 15751 16194
intro 16195
imp 2474 2006
= 52 17
imp 16198 89
imp 4836 16199
imp 16200 89
imp 16201 89
all 16202
imp 16203 89
= 1428 51
imp 16205 89
all 16206
imp 16207 89
imp 16208 89
imp 1702 16209
imp 1427 16210
imp 16211 89
imp 16204 16212
imp 16213 89
imp 16214 89
imp 12413 16215
imp 16216 89
imp 16217 89
imp 4825 16218
imp 16219 89
imp 1233 1350
imp 1323 1418
imp 16222 89
imp 16223 89
all 16224
imp 16225 89
imp 16226 2324
imp 16227 89
imp 16228 89
imp 16221 16229
imp 16230 89
imp 16231 89
imp 5583 16232
imp 16233 89
imp 3066 5576
all 16235
imp 16234 16236
imp 2668 2634
imp 16238 89
imp 16239 89
all 16240
imp 16241 89
imp 16242 2642
imp 16243 89
imp 16244 89
imp 4244 16245
imp 16246 89
imp 16247 89
imp 2654 16248
imp 16249 89
imp 16250 89
all 16251
imp 16252 89
imp 16253 2025
all 16254
imp 2471 16255
all 16256
imp 9950 2025
all 16258
imp 4186 16259
all 16260
all 16261
spec 2712 127 4982
spec 16262 5 16263
spec 16257 17 16264
spec 16237 51 16265
imp 206 1350
imp 1323 4328
imp 16268 89
imp 16269 89
all 16270
imp 16271 89
= 1283 51
imp 16273 89
all 16274
imp 16275 89
imp 16276 89
imp 207 16277
imp 1248 16278
imp 16279 89
imp 16272 16280
imp 16281 89
imp 16282 89
imp 16267 16283
imp 16284 89
imp 16285 89
imp 5583 16286
imp 16287 89
imp 4836 16288
imp 1248 16289
imp 1586 4328
imp 16291 89
imp 16292 89
all 16293
imp 16294 89
= 1554 51
imp 16296 89
all 16297
imp 16298 89
imp 16299 89
imp 207 16300
imp 1552 16301
imp 16302 89
imp 16295 16303
imp 16304 89
imp 16305 89
imp 1866 16306
imp 16307 89
imp 16308 89
imp 1571 16309
imp 16310 89
imp 3537 16311
imp 1552 16312
all 16313
spec 4353 127 4982
spec 16314 17 16315
spec 16290 5 16316
mp 1427 16317 4982
mp 1093 16318 4982
mp 16220 16266 16319
spec 16197 1 16320
mp 2335 16321 4982
intro 16322
intro 16323
gen 16324
gen 16325
intro 16326
gen 16327
gen 16328
mp 4361 16196 16329
intro 16330
imp 722 1896
imp 1427 16332
spec 10615 17 10616
spec 16333 51 16334
mp 1480 16335 4982
mp 1466 16336 4982
mp 7006 10612 16337
intro 16338
dne 16339
intro 16340
mp 1467 4982 16341
spec 7483 1 7484
imp 1057 441
imp 1129 441
all 16345
spec 1864 17 4982
mp 654 16347 10945
spec 16346 5 16348
spec 16344 1 16349
mp 875 16350 4982
mp 441 16343 16351
mp 7481 16352 9644
intro 16353
mp 206 16354 4982
intro 16355
dne 16356
intro 16357
mp 1866 4982 16358
imp 53 89
imp 875 16360
imp 16361 89
spec 4331 1 4982
mp 875 4982 4982
mp 53 16364 11931
intro 16365
mp 16362 16363 16366
intro 16367
mp 4333 4982 16368
= 51 17
spec 9549 17 9550
mp 1480 16371 4982
subst 2006 17 51 4982 7614
mp 16370 16372 16373
intro 16374
spec 1646 17 4982
mp 4337 16376 4982
mp 11693 16375 16377
intro 16378
intro 16379
intro 16380
mp 4340 16369 16381
intro 16382
mp 4343 16359 16383
intro 16384
mp 4346 16342 16385
intro 16386
intro 16387
intro 16388
gen 16389
gen 16390
gen 16391
mp 4354 16331 16392
intro 16393
imp 4260 89
all 16395
imp 2668 1418
imp 16397 89
imp 16398 89
all 16399
imp 16400 89
imp 1234 2602
imp 2595 16402
imp 16403 89
imp 16401 16404
imp 16405 89
imp 16406 89
imp 1417 16407
imp 16408 89
imp 16409 89
imp 2654 16410
imp 16411 89
imp 16412 89
all 16413
imp 16414 89
imp 16415 89
all 16416
imp 16417 89
spec 1736 142 4982
spec 16418 127 16419
= 2124 1
* 127 0
mul0 127
law 16423
= 2124 1428
imp 2668 2586
imp 16426 89
imp 16427 89
all 16428
imp 16429 89
imp 16430 2605
imp 16431 89
imp 16432 89
imp 5645 16433
imp 16434 89
imp 16435 89
imp 2654 16436
imp 16437 89
imp 16438 89
all 16439
imp 16440 89
imp 16441 206
= 255 142
imp 16443 89
= 673 1
imp 16445 89
imp 12124 206
all 16447
imp 16446 16448
imp 4283 16449
imp 2522 16450
spec 4295 255 4982
spec 16451 142 16452
mp 3573 16453 4982
mp 2423 16454 4982
mp 16444 16455 4982
spec 16442 1 16456
mp 4260 16457 4982
refl 450
law 16459
subst 16425 1 0 16458 16460
subst 16421 16422 0 16424 16461
imp 1295 14176
imp 16463 89
imp 16464 89
imp 393 16465
imp 16466 89
imp 16467 89
all 16468
imp 16469 89
imp 16470 89
all 16471
imp 16472 89
imp 2584 1588
imp 16474 89
imp 16475 89
all 16476
imp 16477 89
imp 16478 2676
imp 16479 89
imp 16480 89
imp 1510 16481
imp 16482 89
imp 16483 89
imp 2551 16484
imp 16485 89
imp 16486 89
all 16487
imp 16488 89
imp 16441 13246
imp 16489 16490
imp 16473 16491
imp 8066 14203
imp 16493 89
imp 16494 89
imp 393 16495
imp 16496 89
imp 16497 89
all 16498
imp 16499 89
imp 16500 89
all 16501
imp 16502 89
imp 6459 3263
imp 16504 89
imp 16505 89
all 16506
imp 16507 89
imp 16508 3282
imp 16509 89
imp 16510 89
imp 4388 16511
imp 16512 89
imp 16513 89
imp 6445 16514
imp 16515 89
imp 16516 89
all 16517
imp 16518 89
= 5 1283
imp 16519 16520
imp 3361 16521
imp 16503 16522
all 16523
= 3396 8144
imp 16525 89
all 16526
imp 16527 89
+ 8149 255
= 17 16529
imp 16530 89
all 16531
imp 16532 89
imp 16533 89
imp 16528 16534
imp 16535 89
imp 16536 89
imp 8142 16537
imp 16538 89
imp 16539 89
imp 393 16540
imp 16541 89
imp 16542 89
all 16543
imp 16544 89
imp 16545 89
all 16546
imp 16547 89
imp 8538 2359
imp 16549 89
imp 16550 89
all 16551
imp 16552 89
imp 16553 6608
imp 16554 89
imp 16555 89
imp 1351 16556
imp 16557 89
imp 16558 89
imp 8523 16559
imp 16560 89
imp 16561 89
all 16562
imp 16563 89
imp 6590 5671
imp 16565 89
imp 16566 89
all 16567
imp 16568 89
imp 5677 6605
imp 6599 16570
imp 16571 89
imp 16569 16572
imp 16573 89
imp 16574 89
imp 4719 16575
imp 16576 89
imp 16577 89
imp 6560 16578
imp 16579 89
imp 16580 89
all 16581
imp 16582 89
= 5 1554
imp 16583 16584
imp 16564 16585
imp 16548 16586
all 16587
all 16588
imp 2621 4213
imp 16590 89
imp 16591 89
imp 393 16592
imp 16593 89
imp 16594 89
all 16595
imp 16596 89
imp 16597 89
all 16598
imp 16599 89
imp 8656 2359
imp 16601 89
imp 16602 89
all 16603
imp 16604 89
imp 16605 6715
imp 16606 89
imp 16607 89
imp 1351 16608
imp 16609 89
imp 16610 89
imp 8642 16611
imp 16612 89
imp 16613 89
all 16614
imp 16615 89
imp 6697 8079
imp 16617 89
imp 16618 89
all 16619
imp 16620 89
imp 8085 6712
imp 6706 16622
imp 16623 89
imp 16621 16624
imp 16625 89
imp 16626 89
imp 5123 16627
imp 16628 89
imp 16629 89
imp 6667 16630
imp 16631 89
imp 16632 89
all 16633
imp 16634 89
imp 16635 4261
imp 16616 16636
imp 16600 16637
all 16638
all 16639
all 16640
imp 2522 16641
imp 8793 2359
imp 16643 89
imp 16644 89
all 16645
imp 16646 89
imp 16647 10059
imp 16648 89
imp 16649 89
imp 1351 16650
imp 16651 89
imp 16652 89
imp 8779 16653
imp 16654 89
imp 16655 89
all 16656
imp 16657 89
imp 8827 2634
imp 16659 89
imp 16660 89
all 16661
imp 16662 89
imp 16663 8801
imp 16664 89
imp 16665 89
imp 4244 16666
imp 16667 89
imp 16668 89
imp 8813 16669
imp 16670 89
imp 16671 89
all 16672
imp 16673 89
imp 16674 4261
imp 16658 16675
imp 4224 16676
all 16677
all 16678
all 16679
imp 3184 16680
all 16681
spec 4270 255 4982
spec 16682 142 16683
spec 16642 127 16684
mp 3573 16685 4982
spec 16589 17 16686
spec 16524 5 16687
spec 16492 1 16688
mp 4224 16689 4982
mp 4243 16690 4982
mp 4260 16691 4982
subst 2232 450 0 16462 16692
mp 1415 4982 16693
intro 16694
gen 16695
mp 16396 16420 16696
intro 16697
dne 16698
intro 16699
intro 16700
gen 16701
gen 16702
intro 16703
intro 16704
intro 16705
gen 16706
gen 16707
gen 16708
mp 4326 16394 16709
intro 16710
imp 2335 206
all 16712
imp 1482 16713
spec 1626 5 4982
spec 16714 1 16715
imp 931 2232
imp 2232 931
imp 16718 89
imp 16717 16719
imp 16720 89
imp 4283 16721
imp 2354 16722
spec 4290 5 4982
spec 16723 1 16724
mp 4277 16725 4982
mp 4283 16726 4982
mp 4284 4982 4982
intro 16728
intro 16729
mp 4286 16727 16730
intro 16731
dne 16732
mp 927 16733 4982
mp 119 4982 16734
intro 16735
mp 1619 16716 16736
intro 16737
intro 16738
intro 16739
gen 16740
gen 16741
mp 4296 16711 16742
intro 16743
intro 10659
intro 16745
mp 4276 4982 16746
intro 16747
dne 16748
mp 1743 11702 16749
mp 11701 16750 11704
intro 16751
mp 4604 11725 16752
intro 16753
mp 4284 4982 16754
spec 92 5 4982
subst 931 5 1 4982 16756
intro 16757
mp 2758 16755 16758
intro 16759
intro 16760
intro 16761
gen 16762
gen 16763
mp 4291 16744 16764
intro 16765
= 1 2124
imp 2687 16767
imp 16473 16768
= 254 3236
imp 16770 89
all 16771
imp 16772 89
+ 3241 142
= 17 16774
imp 16775 89
all 16776
imp 16777 89
imp 16778 89
imp 16773 16779
imp 16780 89
imp 16781 89
imp 8066 16782
imp 16783 89
imp 16784 89
imp 393 16785
imp 16786 89
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
all 16791
imp 16792 89
= 1 11066
imp 12124 16794
imp 16793 16795
all 16796
imp 3039 1082
imp 16798 89
imp 16799 89
imp 393 16800
imp 16801 89
imp 16802 89
all 16803
imp 16804 89
imp 16805 89
all 16806
imp 16807 89
imp 12154 4190
imp 16808 16809
all 16810
all 16811
imp 12904 4190
imp 8003 16813
all 16814
all 16815
all 16816
imp 16441 16817
imp 2522 16818
imp 12960 4190
imp 4170 16820
all 16821
all 16822
all 16823
imp 12124 16824
imp 3184 16825
all 16826
spec 4199 255 4982
spec 16827 142 16828
spec 16819 1 16829
mp 3573 16830 4982
mp 4260 16831 4982
spec 16812 127 16832
spec 16797 17 16833
spec 16769 5 16834
mp 4224 16835 4982
mp 4243 16836 4982
intro 16837
intro 16838
intro 16839
gen 16840
gen 16841
gen 16842
intro 16843
gen 16844
gen 16845
gen 16846
mp 4271 16766 16847
intro 16848
imp 4082 1115
all 16850
all 16851
= 254 4088
imp 16853 89
all 16854
imp 16855 89
+ 4093 142
= 17 16857
imp 16858 89
all 16859
imp 16860 89
imp 16861 89
imp 16856 16862
imp 16863 89
imp 16864 89
imp 16852 16865
imp 16866 89
imp 16867 89
imp 393 16868
imp 16869 89
imp 16870 89
all 16871
imp 16872 89
imp 16873 89
all 16874
imp 16875 89
= 1 308
imp 4189 16877
imp 16876 16878
all 16879
all 16880
imp 4194 16881
all 16882
imp 397 1027
all 16884
all 16885
= 254 380
imp 16887 89
all 16888
imp 16889 89
+ 385 142
= 17 16891
imp 16892 89
all 16893
imp 16894 89
imp 16895 89
imp 16890 16896
imp 16897 89
imp 16898 89
imp 16886 16899
imp 16900 89
imp 16901 89
imp 393 16902
imp 16903 89
imp 16904 89
all 16905
imp 16906 89
imp 16907 89
all 16908
imp 16909 89
* 0 17
= 1 16911
imp 4316 16912
imp 16910 16913
all 16914
all 16915
ind 4194
* 0 127
= 1 16918
spec 49 17 4982
refl 16911
law 16921
subst 16919 16911 0 16920 16922
imp 1586 1658
imp 16924 89
imp 16925 89
all 16926
imp 16927 89
imp 1664 1598
imp 1552 16929
imp 16930 89
imp 16928 16931
imp 16932 89
imp 16933 89
imp 1656 16934
imp 16935 89
imp 16936 89
imp 1571 16937
imp 16938 89
imp 16939 89
all 16940
imp 16941 89
imp 3050 1658
imp 16943 89
imp 16944 89
all 16945
imp 16946 89
imp 1664 2902
imp 2511 16948
imp 16949 89
imp 16947 16950
imp 16951 89
imp 16952 89
imp 1656 16953
imp 16954 89
imp 16955 89
imp 3036 16956
imp 16957 89
imp 16958 89
all 16959
imp 16960 89
imp 16961 206
spec 1680 142 4982
spec 16962 1 16963
imp 2892 9263
imp 16965 89
imp 16966 89
all 16967
imp 16968 89
imp 16969 9271
imp 16970 89
imp 16971 89
imp 12413 16972
imp 16973 89
imp 16974 89
imp 2878 16975
imp 16976 89
imp 16977 89
all 16978
imp 16979 89
imp 397 1115
all 16981
all 16982
imp 16983 968
imp 16984 89
imp 16985 89
imp 393 16986
imp 16987 89
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
all 16992
imp 16993 89
imp 16994 980
spec 982 127 4982
spec 16995 5 16996
mp 16910 16997 4982
subst 16980 5 51 16998 4982
mp 16942 16964 16999
subst 119 0 16911 16923 17000
intro 17001
intro 17002
gen 17003
gen 17004
mp 16916 16917 17005
imp 1378 89
all 17007
imp 3659 89
all 17009
imp 17010 89
spec 922 142 4982
spec 17011 17 17012
= 5 337
imp 12124 89
all 17015
imp 12154 89
all 17017
imp 17018 89
spec 1736 673 4982
spec 17019 1 17020
= 17 3747
+ 1 255
+ 5 673
= 17024 1
* 142 255
+ 17026 255
= 1 5172
= 5172 1
+ 51 142
* 17030 255
+ 51 255
* 17032 673
= 17033 1
+ 255 17026
+ 1 673
= 1503 17036
spec 15 255 4982
spec 17037 17026 17038
+ 3732 17026
* 255 673
+ 4886 17041
+ 1 17041
= 17042 17043
spec 56 255 4982
refl 17040
law 17046
subst 17044 3732 255 17045 17047
* 17032 1
+ 55 1283
= 17049 17050
spec 10547 142 10548
spec 17051 255 17052
subst 17034 17040 17035 17048 17053
subst 17034 17035 17027 17039 17054
* 1 673
= 5172 17056
= 256 1
+ 142 51
= 1344 17023
spec 15 142 4982
spec 17060 51 17061
+ 255 51
= 1 17063
= 17063 1
+ 142 0
s 17066
+ 255 0
s 17068
= 17069 208
add0 142
law 17071
refl 17067
law 17073
subst 17070 17066 142 17072 17074
addS 142 0
law 17076
subst 17065 17067 253 17075 17077
refl 17059
law 17079
subst 17064 17059 253 17078 17080
subst 17058 17059 17030 17062 17081
refl 3747
law 17083
subst 17057 253 17030 17082 17084
subst 17029 17031 17027 17055 17085
subst 17028 3747 17027 17086 17084
= 17024 17036
= 254 1298
imp 17089 89
all 17090
imp 17091 89
+ 1303 142
= 17 17093
imp 17094 89
all 17095
imp 17096 89
imp 17097 89
imp 17092 17098
imp 17099 89
imp 17100 89
imp 1530 17101
imp 17102 89
imp 17103 89
imp 393 17104
imp 17105 89
imp 17106 89
all 17107
imp 17108 89
imp 17109 89
all 17110
imp 17111 89
= 3396 3236
imp 17113 89
all 17114
imp 17115 89
+ 3241 255
= 17 17117
imp 17118 89
all 17119
imp 17120 89
imp 17121 89
imp 17116 17122
imp 17123 89
imp 17124 89
imp 8195 17125
imp 17126 89
imp 17127 89
imp 393 17128
imp 17129 89
imp 17130 89
all 17131
imp 17132 89
imp 17133 89
all 17134
imp 17135 89
= 1 17041
imp 6619 17137
imp 17136 17138
imp 8139 2570
all 17140
all 17141
imp 17142 14267
imp 17143 89
imp 17144 89
imp 393 17145
imp 17146 89
imp 17147 89
all 17148
imp 17149 89
imp 17150 89
all 17151
imp 17152 89
* 673 680
= 1 17154
imp 12904 17155
imp 17153 17156
all 17157
spec 17158 5 4982
spec 17139 1 17159
mp 17112 17160 4982
mp 12124 17161 4982
refl 17023
law 17163
subst 17088 1 17026 17162 17164
subst 17025 17027 3747 17087 17165
imp 3206 2552
imp 3208 2552
imp 8265 3230
all 17169
all 17170
imp 17171 8284
imp 17172 89
imp 17173 89
imp 393 17174
imp 17175 89
imp 17176 89
all 17177
imp 17178 89
imp 17179 89
all 17180
imp 17181 89
imp 17182 3263
imp 17183 89
imp 17184 89
all 17185
imp 17186 89
imp 17187 3282
imp 17188 89
imp 17189 89
imp 17168 17190
imp 17191 89
imp 17192 89
imp 17167 17193
imp 17194 89
imp 17195 89
all 17196
imp 17197 89
* 17 680
= 17199 0
imp 17200 1350
* 127 777
= 64 17202
imp 17203 89
imp 3308 17204
imp 17205 89
imp 17206 89
all 17207
imp 17208 89
imp 17200 89
imp 17210 3279
imp 3272 17211
imp 17212 89
imp 17209 17213
imp 17214 89
imp 17215 89
imp 17201 17216
imp 17217 89
imp 17218 89
imp 3294 17219
imp 17220 89
imp 17221 89
all 17222
imp 17223 89
imp 6559 1509
= 17202 0
imp 17226 1509
imp 3213 6576
all 17228
all 17229
imp 17230 3250
imp 17231 89
imp 17232 89
imp 393 17233
imp 17234 89
imp 17235 89
all 17236
imp 17237 89
imp 17238 89
all 17239
imp 17240 89
* 142 810
= 64 17242
imp 17243 89
imp 17241 17244
imp 17245 89
imp 17246 89
all 17247
imp 17248 89
imp 17226 89
imp 17250 6605
imp 6599 17251
imp 17252 89
imp 17249 17253
imp 17254 89
imp 17255 89
imp 17227 17256
imp 17257 89
imp 17258 89
imp 17225 17259
imp 17260 89
imp 17261 89
all 17262
imp 17263 89
= 127 8
imp 16583 17265
imp 16564 17266
imp 17264 17267
imp 6666 2523
= 17242 0
imp 17270 2523
imp 8139 6683
all 17272
all 17273
imp 17274 8158
imp 17275 89
imp 17276 89
imp 393 17277
imp 17278 89
imp 17279 89
all 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
* 255 1249
= 64 17286
imp 17287 89
imp 17285 17288
imp 17289 89
imp 17290 89
all 17291
imp 17292 89
imp 17270 89
imp 17294 6712
imp 6706 17295
imp 17296 89
imp 17293 17297
imp 17298 89
imp 17299 89
imp 17271 17300
imp 17301 89
imp 17302 89
imp 17269 17303
imp 17304 89
imp 17305 89
all 17306
imp 17307 89
imp 8656 1588
imp 17309 89
imp 17310 89
all 17311
imp 17312 89
imp 17313 8683
imp 17314 89
imp 17315 89
imp 2425 17316
imp 17317 89
imp 17318 89
imp 8642 17319
imp 17320 89
imp 17321 89
all 17322
imp 17323 89
imp 16635 14742
imp 17324 17325
imp 17308 17326
all 17327
= 17286 0
imp 17329 1350
* 673 1511
= 64 17331
imp 17332 89
imp 8749 17333
imp 17334 89
imp 17335 89
all 17336
imp 17337 89
imp 17329 89
imp 17339 8764
imp 8758 17340
imp 17341 89
imp 17338 17342
imp 17343 89
imp 17344 89
imp 17330 17345
imp 17346 89
imp 17347 89
imp 8719 17348
imp 17349 89
imp 17350 89
all 17351
imp 17352 89
imp 8827 8171
imp 17354 89
imp 17355 89
all 17356
imp 17357 89
imp 8177 8764
imp 8758 17359
imp 17360 89
imp 17358 17361
imp 17362 89
imp 17363 89
imp 7279 17364
imp 17365 89
imp 17366 89
imp 8813 17367
imp 17368 89
imp 17369 89
all 17370
imp 17371 89
imp 17372 3067
imp 8812 17373
imp 17353 17374
all 17375
all 17376
imp 10142 1350
imp 15543 1312
imp 17379 89
imp 17380 89
imp 393 17381
imp 17382 89
imp 17383 89
all 17384
imp 17385 89
imp 17386 89
all 17387
imp 17388 89
imp 17389 14552
imp 17390 89
imp 17391 89
all 17392
imp 17393 89
imp 14558 10188
imp 10182 17395
imp 17396 89
imp 17394 17397
imp 17398 89
imp 17399 89
imp 14535 17400
imp 17401 89
imp 17402 89
imp 17378 17403
imp 17404 89
imp 17405 89
all 17406
imp 17407 89
imp 10142 1233
imp 1180 10159
all 17410
all 17411
imp 17412 1367
imp 17413 89
imp 17414 89
imp 393 17415
imp 17416 89
imp 17417 89
all 17418
imp 17419 89
imp 17420 89
all 17421
imp 17422 89
imp 17423 2586
imp 17424 89
imp 17425 89
all 17426
imp 17427 89
imp 2596 10188
imp 10182 17429
imp 17430 89
imp 17428 17431
imp 17432 89
imp 17433 89
imp 5541 17434
imp 17435 89
imp 17436 89
imp 17409 17437
imp 17438 89
imp 17439 89
all 17440
imp 17441 89
imp 13534 3067
imp 17442 17443
imp 17408 17444
all 17445
all 17446
all 17447
imp 207 17448
imp 1234 17449
imp 6498 17450
imp 10276 1350
imp 1292 10293
all 17453
all 17454
imp 17455 1312
imp 17456 89
imp 17457 89
imp 393 17458
imp 17459 89
imp 17460 89
all 17461
imp 17462 89
imp 17463 89
all 17464
imp 17465 89
imp 17466 2997
imp 17467 89
imp 17468 89
all 17469
imp 17470 89
imp 2966 10322
imp 10316 17472
imp 17473 89
imp 17471 17474
imp 17475 89
imp 17476 89
imp 2995 17477
imp 17478 89
imp 17479 89
imp 17452 17480
imp 17481 89
imp 17482 89
all 17483
imp 17484 89
imp 10276 1233
imp 1180 10293
all 17487
all 17488
imp 17489 1367
imp 17490 89
imp 17491 89
imp 393 17492
imp 17493 89
imp 17494 89
all 17495
imp 17496 89
imp 17497 89
all 17498
imp 17499 89
imp 17500 2634
imp 17501 89
imp 17502 89
all 17503
imp 17504 89
imp 17505 13661
imp 17506 89
imp 17507 89
imp 2618 17508
imp 17509 89
imp 17510 89
imp 17486 17511
imp 17512 89
imp 17513 89
all 17514
imp 17515 89
imp 10307 1588
imp 17517 89
imp 17518 89
all 17519
imp 17520 89
imp 1553 10322
imp 10316 17522
imp 17523 89
imp 17521 17524
imp 17525 89
imp 17526 89
imp 1572 17527
imp 17528 89
imp 17529 89
imp 10277 17530
imp 17531 89
imp 17532 89
all 17533
imp 17534 89
imp 17535 3067
imp 17516 17536
imp 17485 17537
all 17538
all 17539
all 17540
imp 207 17541
imp 1702 17542
imp 6640 17543
all 17544
spec 3078 680 4982
spec 17545 5 17546
spec 17451 673 17547
mp 3184 17548 4982
imp 8206 441
imp 9767 441
all 17551
spec 1864 673 4982
= 0 673
imp 17554 89
= 2 680
imp 17556 89
all 17557
imp 17558 89
spec 9522 673 9523
spec 112 673 4982
mp 17559 17560 17561
subst 206 0 673 4982 9527
mp 2552 4982 17563
intro 17564
mp 17555 17562 17565
mp 5814 17553 17566
spec 17552 142 17567
spec 17550 5 17568
mp 17112 17569 4982
mp 437 11371 17570
mp 11370 17571 11376
intro 17572
mp 1702 17549 17573
mp 2596 17574 4982
spec 17377 17 17575
spec 17328 1 17576
spec 17268 255 17577
imp 17241 9263
imp 17579 89
imp 17580 89
all 17581
imp 17582 89
imp 17583 12421
imp 17584 89
imp 17585 89
imp 15151 17586
imp 17587 89
imp 17588 89
imp 17225 17589
imp 17590 89
imp 17591 89
all 17592
imp 17593 89
= 184 4432
imp 17595 89
all 17596
imp 17597 89
imp 17598 1527
all 17599
all 17600
* 13752 5
s 17602
= 5976 17603
imp 17604 89
all 17605
imp 17606 89
* 1 17603
+ 17608 673
= 17 17609
imp 17610 89
all 17611
imp 17612 89
imp 17613 89
imp 17607 17614
imp 17615 89
imp 17616 89
imp 17601 17617
imp 17618 89
imp 17619 89
imp 393 17620
imp 17621 89
imp 17622 89
all 17623
imp 17624 89
imp 17625 89
all 17626
imp 17627 89
= 184 4397
imp 17629 89
all 17630
imp 17631 89
imp 17632 2839
all 17633
all 17634
* 13860 5
s 17636
= 752 17637
imp 17638 89
all 17639
imp 17640 89
* 1 17637
+ 17642 127
= 17 17643
imp 17644 89
all 17645
imp 17646 89
imp 17647 89
imp 17641 17648
imp 17649 89
imp 17650 89
imp 17635 17651
imp 17652 89
imp 17653 89
imp 393 17654
imp 17655 89
imp 17656 89
all 17657
imp 17658 89
imp 17659 89
all 17660
imp 17661 89
= 1 17199
imp 17662 17663
imp 17136 17664
= 184 5132
imp 17666 89
all 17667
imp 17668 89
imp 17669 2570
all 17670
all 17671
* 15189 5
s 17673
= 752 17674
imp 17675 89
all 17676
imp 17677 89
* 1 17674
+ 17679 127
= 17 17680
imp 17681 89
all 17682
imp 17683 89
imp 17684 89
imp 17678 17685
imp 17686 89
imp 17687 89
imp 17672 17688
imp 17689 89
imp 17690 89
imp 393 17691
imp 17692 89
imp 17693 89
all 17694
imp 17695 89
imp 17696 89
all 17697
imp 17698 89
= 1 1012
imp 17699 17700
imp 17153 17701
all 17702
imp 6448 1082
imp 17704 89
imp 17705 89
imp 393 17706
imp 17707 89
imp 17708 89
all 17709
imp 17710 89
imp 17711 89
all 17712
imp 17713 89
imp 4082 3230
all 17715
all 17716
imp 17717 4102
imp 17718 89
imp 17719 89
imp 393 17720
imp 17721 89
imp 17722 89
all 17723
imp 17724 89
imp 17725 89
all 17726
imp 17727 89
= 1 1100
imp 17728 17729
imp 17714 17730
all 17731
all 17732
spec 4119 673 4982
spec 17733 142 17734
spec 17703 5 17735
spec 17665 127 17736
mp 17112 17737 4982
mp 17628 17738 4982
subst 17594 127 937 17739 4982
mp 17224 17578 17740
mp 12124 17741 4982
mp 17198 17742 4982
subst 5869 17023 3747 17166 17743
mp 17022 4982 17744
intro 17745
gen 17746
mp 17016 17021 17747
intro 17748
dne 17749
mp 17014 4982 17750
intro 17751
gen 17752
mp 17008 17013 17753
intro 17754
dne 17755
mp 16877 4982 17756
intro 17757
* 183 0
* 276 0
= 17760 281
imp 1468 1509
imp 8206 1471
imp 17763 89
imp 17764 89
all 17765
imp 17766 89
imp 1481 2902
imp 2511 17768
imp 17769 89
imp 17767 17770
imp 17771 89
imp 17772 89
imp 17762 17773
imp 17774 89
imp 17775 89
imp 8192 17776
imp 17777 89
imp 17778 89
all 17779
imp 17780 89
imp 2668 1471
imp 17782 89
imp 17783 89
all 17784
imp 17785 89
imp 1481 2602
imp 2595 17787
imp 17788 89
imp 17786 17789
imp 17790 89
imp 17791 89
imp 1469 17792
imp 17793 89
imp 17794 89
imp 2654 17795
imp 17796 89
imp 17797 89
all 17798
imp 17799 89
imp 17800 206
spec 4125 255 4982
spec 17801 127 17802
imp 2550 2523
imp 17142 8158
imp 17805 89
imp 17806 89
imp 393 17807
imp 17808 89
imp 17809 89
all 17810
imp 17811 89
imp 17812 89
all 17813
imp 17814 89
imp 17815 9263
imp 17816 89
imp 17817 89
all 17818
imp 17819 89
imp 1702 2602
imp 2595 17821
imp 17822 89
imp 17820 17823
imp 17824 89
imp 17825 89
imp 9261 17826
imp 17827 89
imp 17828 89
imp 17804 17829
imp 17830 89
imp 17831 89
all 17832
imp 17833 89
subst 17834 142 0 4982 4982
mp 17781 17803 17835
subst 5576 127 0 17836 9292
refl 17759
law 17838
subst 17761 0 127 17837 17839
= 1 17760
= 17760 1
+ 51 17
* 17843 0
mul0 17843
law 17845
* 1 0
= 17760 17847
= 276 1
+ 17 51
+ 1 127
= 128 17851
spec 15 17 4982
spec 17852 51 17853
+ 127 51
= 1 17855
= 17855 1
s 8035
+ 127 0
s 17859
= 17860 208
add0 17
law 17862
refl 17858
law 17864
subst 17861 8035 17 17863 17865
addS 17 0
law 17867
subst 17857 17858 183 17866 17868
refl 17850
law 17870
subst 17856 17850 183 17869 17871
subst 17849 17850 17843 17854 17872
subst 17848 183 17843 17873 17839
subst 17842 17844 0 17846 17874
subst 17841 17759 0 17875 17839
subst 7481 17759 308 17840 17876
imp 3050 1471
imp 17878 89
imp 17879 89
all 17880
imp 17881 89
imp 17882 17770
imp 17883 89
imp 17884 89
imp 1469 17885
imp 17886 89
imp 17887 89
imp 3036 17888
imp 17889 89
imp 17890 89
all 17891
imp 17892 89
spec 17801 1 17802
imp 2632 9263
imp 17895 89
imp 17896 89
all 17897
imp 17898 89
imp 17899 17823
imp 17900 89
imp 17901 89
imp 12413 17902
imp 17903 89
imp 17904 89
imp 2617 17905
imp 17906 89
imp 17907 89
all 17908
imp 17909 89
imp 4082 4142
all 17911
all 17912
imp 17913 16865
imp 17914 89
imp 17915 89
imp 393 17916
imp 17917 89
imp 17918 89
all 17919
imp 17920 89
imp 17921 89
all 17922
imp 17923 89
= 184 3234
imp 17925 89
all 17926
imp 17927 89
imp 17928 4142
all 17929
all 17930
* 13282 5
s 17932
= 752 17933
imp 17934 89
all 17935
imp 17936 89
* 1 17933
+ 17938 127
= 17 17939
imp 17940 89
all 17941
imp 17942 89
imp 17943 89
imp 17937 17944
imp 17945 89
imp 17946 89
imp 17931 17947
imp 17948 89
imp 17949 89
imp 393 17950
imp 17951 89
imp 17952 89
all 17953
imp 17954 89
imp 17955 89
all 17956
imp 17957 89
imp 17958 206
spec 4158 17 4982
spec 17959 5 17960
imp 17928 417
all 17962
all 17963
= 3396 17933
imp 17965 89
all 17966
imp 17967 89
+ 17938 255
= 17 17969
imp 17970 89
all 17971
imp 17972 89
imp 17973 89
imp 17968 17974
imp 17975 89
imp 17976 89
imp 17964 17977
imp 17978 89
imp 17979 89
imp 393 17980
imp 17981 89
imp 17982 89
all 17983
imp 17984 89
imp 17985 89
all 17986
imp 17987 89
subst 17988 142 0 4982 4982
mp 17924 17961 17989
subst 17910 5 0 17990 4982
mp 17893 17894 17991
subst 119 0 308 17877 17992
mp 16877 4982 17993
intro 17994
mp 1553 17758 17995
intro 17996
dne 17997
intro 17998
intro 17999
gen 18000
gen 18001
intro 18002
gen 18003
mp 16883 17006 18004
intro 18005
intro 18006
gen 18007
gen 18008
gen 18009
mp 4200 16849 18010
intro 18011
imp 1011 4142
all 18013
all 18014
imp 18015 1046
imp 18016 89
imp 18017 89
imp 393 18018
imp 18019 89
imp 18020 89
all 18021
imp 18022 89
imp 18023 89
all 18024
imp 18025 89
= 5 17847
imp 18027 89
imp 18026 18028
imp 18029 89
imp 18030 89
all 18031
imp 17913 4102
imp 18033 89
imp 18034 89
imp 393 18035
imp 18036 89
imp 18037 89
all 18038
imp 18039 89
imp 18040 89
all 18041
imp 18042 89
imp 1180 4142
all 18044
all 18045
imp 18046 1367
imp 18047 89
imp 18048 89
imp 393 18049
imp 18050 89
imp 18051 89
all 18052
imp 18053 89
imp 18054 89
all 18055
imp 18056 89
imp 18057 18028
imp 18058 89
imp 18059 89
all 18060
imp 18061 89
imp 18043 18062
imp 18032 89
imp 4156 18064
all 18065
spec 1068 0 4982
spec 18066 5 18067
spec 18063 1 18068
mp 4156 18069 4982
mul0 1
law 18071
subst 2232 17847 0 18072 4982
intro 18073
mp 18027 4982 4982
intro 18075
intro 18076
mp 18029 4982 18077
intro 18078
dne 18079
mp 18027 18074 18080
intro 18081
mp 18026 4982 4982
intro 18083
intro 18084
mp 18029 4982 18085
intro 18086
dne 18087
mp 18026 18082 18088
intro 18089
mp 18030 18090 4982
mp 1415 4982 18091
intro 18092
gen 18093
mp 18032 18070 18094
intro 18095
dne 18096
intro 18097
gen 18098
gen 18099
mp 4159 18012 18100
intro 18101
imp 1468 1233
imp 4836 1471
imp 18104 89
imp 18105 89
all 18106
imp 18107 89
imp 1481 1433
imp 1427 18109
imp 18110 89
imp 18108 18111
imp 18112 89
imp 18113 89
imp 18103 18114
imp 18115 89
imp 18116 89
imp 4825 18117
imp 18118 89
imp 18119 1233
imp 1279 1471
imp 18121 89
imp 18122 89
all 18123
imp 18124 89
imp 1481 1288
imp 1248 18126
imp 18127 89
imp 18125 18128
imp 18129 89
imp 18130 89
imp 1469 18131
imp 18132 89
imp 18133 89
imp 2316 18134
imp 18135 89
imp 18136 1415
all 18137
spec 1496 17 4982
spec 18138 5 18139
spec 18120 1 18140
mp 1493 18141 4982
mp 1415 4982 18142
intro 18143
gen 18144
mp 4122 4982 18145
intro 18146
dne 18147
intro 18148
gen 18149
gen 18150
mp 4126 18102 18151
intro 18152
* 142 673
s 18154
+ 18155 1
= 18156 4088
imp 18157 89
all 18158
imp 18159 89
+ 4093 18154
= 17 18161
imp 18162 89
all 18163
imp 18164 89
imp 18165 89
imp 18160 18166
imp 18167 89
imp 18168 89
imp 4085 18169
imp 18170 89
imp 18171 89
imp 393 18172
imp 18173 89
imp 18174 89
all 18175
imp 18176 89
imp 18177 89
all 18178
imp 18179 89
imp 17928 1115
all 18181
all 18182
= 254 17933
imp 18184 89
all 18185
imp 18186 89
+ 17938 142
= 17 18188
imp 18189 89
all 18190
imp 18191 89
imp 18192 89
imp 18187 18193
imp 18194 89
imp 18195 89
imp 18183 18196
imp 18197 89
imp 18198 89
imp 393 18199
imp 18200 89
imp 18201 89
all 18202
imp 18203 89
imp 18204 89
all 18205
imp 18206 89
imp 18183 17947
imp 18208 89
imp 18209 89
imp 393 18210
imp 18211 89
imp 18212 89
all 18213
imp 18214 89
imp 18215 89
all 18216
imp 18217 89
imp 18218 119
imp 18207 18219
imp 17598 1265
all 18221
all 18222
= 254 17603
imp 18224 89
all 18225
imp 18226 89
+ 17608 142
= 17 18228
imp 18229 89
all 18230
imp 18231 89
imp 18232 89
imp 18227 18233
imp 18234 89
imp 18235 89
imp 18223 18236
imp 18237 89
imp 18238 89
imp 393 18239
imp 18240 89
imp 18241 89
all 18242
imp 18243 89
imp 18244 89
all 18245
imp 18246 89
= 752 17603
imp 18248 89
all 18249
imp 18250 89
+ 17608 127
= 17 18252
imp 18253 89
all 18254
imp 18255 89
imp 18256 89
imp 18251 18257
imp 18258 89
imp 18259 89
imp 18223 18260
imp 18261 89
imp 18262 89
imp 393 18263
imp 18264 89
imp 18265 89
all 18266
imp 18267 89
imp 18268 89
all 18269
imp 18270 89
imp 18271 119
imp 18247 18272
all 18273
imp 1575 1082
imp 18275 89
imp 18276 89
imp 393 18277
imp 18278 89
imp 18279 89
all 18280
imp 18281 89
imp 18282 89
all 18283
imp 18284 89
imp 1586 119
imp 18285 18286
all 18287
all 18288
spec 1098 127 4982
spec 18289 183 18290
spec 18274 1 18291
spec 18220 1758 18292
mp 4113 18293 4982
* 127 680
s 18295
+ 18296 1
= 18297 17933
imp 18298 89
all 18299
imp 18300 89
+ 17938 18295
= 17 18302
imp 18303 89
all 18304
imp 18305 89
imp 18306 89
imp 18301 18307
imp 18308 89
imp 18309 89
imp 18183 18310
imp 18311 89
imp 18312 89
imp 393 18313
imp 18314 89
imp 18315 89
all 18316
imp 18317 89
imp 18318 89
all 18319
imp 18320 89
imp 4836 18321
imp 880 1265
all 18323
all 18324
s 17202
+ 18326 1
= 18327 889
imp 18328 89
all 18329
imp 18330 89
+ 894 17202
= 17 18332
imp 18333 89
all 18334
imp 18335 89
imp 18336 89
imp 18331 18337
imp 18338 89
imp 18339 89
imp 18325 18340
imp 18341 89
imp 18342 89
imp 393 18343
imp 18344 89
imp 18345 89
all 18346
imp 18347 89
imp 18348 89
all 18349
imp 18350 89
imp 3537 18351
all 18352
spec 917 127 4982
spec 18353 17 18354
spec 18322 5 18355
mp 1093 18356 4982
mp 18180 18294 18357
intro 18358
intro 18359
gen 18360
gen 18361
gen 18362
gen 18363
mp 4120 18153 18364
intro 18365
imp 11370 89
= 2 17
imp 18368 89
all 18369
imp 18370 89
spec 9522 5 9523
spec 112 5 4982
mp 18371 18372 18373
imp 7476 441
spec 3968 17 4982
spec 18375 1 18376
mp 3955 18377 4982
mp 441 16343 18378
mp 7481 18379 9644
intro 18380
imp 7476 931
imp 3801 18382
imp 3761 18383
imp 3746 18384
imp 7511 927
imp 5192 18386
imp 5186 18387
imp 4900 18388
all 18389
imp 5268 4049
imp 3607 18391
imp 4999 18392
all 18393
all 18394
imp 5373 4049
imp 5353 18396
imp 5346 18397
all 18398
all 18399
all 18400
spec 4068 142 4982
spec 18401 127 18402
spec 18395 17 18403
spec 18390 5 18404
spec 18385 1 18405
mp 3588 18406 4982
mp 351 18407 4982
mp 3644 18408 4982
mp 3955 18409 4982
subst 480 5 0 4982 18410
mp 1635 11442 18411
mp 206 18381 18412
intro 18413
subst 206 0 5 4982 9527
mp 1415 18414 18415
intro 18416
mp 18367 18374 18417
intro 18418
intro 18419
intro 18420
intro 18421
gen 18422
gen 18423
gen 18424
gen 18425
gen 18426
mp 4078 18366 18427
intro 18428
imp 3395 480
imp 441 18430
all 18431
imp 18432 931
imp 3801 18433
imp 3761 18434
imp 3746 18435
imp 7157 480
imp 441 18437
all 18438
imp 18439 927
imp 5192 18440
imp 5186 18441
imp 4900 18442
all 18443
imp 5268 3973
imp 3607 18445
imp 4999 18446
all 18447
all 18448
imp 5373 3973
imp 5353 18450
imp 5346 18451
all 18452
all 18453
all 18454
spec 3980 142 4982
spec 18455 127 18456
spec 18449 17 18457
spec 18444 5 18458
spec 18436 1 18459
mp 3588 18460 4982
mp 351 18461 4982
mp 3644 18462 4982
spec 4060 1 4982
spec 4059 127 18464
mp 441 18465 4982
mp 544 18466 4982
spec 18386 5 18467
mp 4048 18468 4982
intro 18469
intro 18470
gen 18471
mp 3972 18463 18472
intro 18473
intro 18474
intro 18475
intro 18476
gen 18477
gen 18478
gen 18479
gen 18480
gen 18481
mp 4069 18429 18482
intro 18483
imp 927 1287
imp 1391 18485
= 1554 17
imp 18487 89
all 18488
imp 18489 89
imp 927 1597
imp 18490 18491
all 18492
spec 935 127 4982
spec 18493 1 18494
spec 18486 5 18495
imp 7511 1287
imp 3382 18497
spec 3984 127 4982
spec 18498 1 18499
mp 540 18500 4982
mp 7476 18501 4982
mp 1432 18496 18502
imp 7500 17101
imp 18504 89
imp 18505 89
imp 393 18506
imp 18507 89
imp 18508 89
all 18509
imp 18510 89
imp 18511 89
all 18512
imp 18513 89
imp 7476 927
imp 18514 18515
imp 7537 16782
imp 18517 89
imp 18518 89
imp 393 18519
imp 18520 89
imp 18521 89
all 18522
imp 18523 89
imp 18524 89
all 18525
imp 18526 89
imp 18527 18386
all 18528
imp 8139 3852
all 18530
all 18531
imp 18532 14267
imp 18533 89
imp 18534 89
imp 393 18535
imp 18536 89
imp 18537 89
all 18538
imp 18539 89
imp 18540 89
all 18541
imp 18542 89
imp 18543 4049
all 18544
all 18545
imp 8894 18546
spec 4054 127 4982
spec 18547 17 18548
mp 147 18549 4982
spec 18529 1 18550
spec 18516 5 18551
mp 7476 18552 4982
mp 3996 18553 4982
mp 480 18503 18554
mp 1685 4982 18555
intro 18556
gen 18557
mp 7478 7479 18558
intro 18559
dne 18560
intro 18561
gen 18562
intro 18563
intro 18564
gen 18565
gen 18566
mp 4061 18484 18567
intro 18568
+ 810 255
= 184 18570
imp 18571 89
all 18572
imp 18573 89
imp 18574 3852
all 18575
all 18576
+ 680 127
s 18578
* 18579 5
s 18580
= 254 18581
imp 18582 89
all 18583
imp 18584 89
* 1 18581
+ 18586 142
= 17 18587
imp 18588 89
all 18589
imp 18590 89
imp 18591 89
imp 18585 18592
imp 18593 89
imp 18594 89
imp 18577 18595
imp 18596 89
imp 18597 89
imp 393 18598
imp 18599 89
imp 18600 89
all 18601
imp 18602 89
imp 18603 89
all 18604
imp 18605 89
+ 1249 673
= 184 18607
imp 18608 89
all 18609
imp 18610 89
imp 18611 3852
all 18612
all 18613
+ 777 142
s 18615
* 18616 5
s 18617
= 752 18618
imp 18619 89
all 18620
imp 18621 89
* 1 18618
+ 18623 127
= 17 18624
imp 18625 89
all 18626
imp 18627 89
imp 18628 89
imp 18622 18629
imp 18630 89
imp 18631 89
imp 18614 18632
imp 18633 89
imp 18634 89
imp 393 18635
imp 18636 89
imp 18637 89
all 18638
imp 18639 89
imp 18640 89
all 18641
imp 18642 89
imp 18643 1432
+ 1511 673
= 184 18645
imp 18646 89
all 18647
imp 18648 89
imp 18649 3852
all 18650
all 18651
+ 810 142
s 18653
* 18654 5
s 18655
= 752 18656
imp 18657 89
all 18658
imp 18659 89
* 1 18656
+ 18661 127
= 17 18662
imp 18663 89
all 18664
imp 18665 89
imp 18666 89
imp 18660 18667
imp 18668 89
imp 18669 89
imp 18652 18670
imp 18671 89
imp 18672 89
imp 393 18673
imp 18674 89
imp 18675 89
all 18676
imp 18677 89
imp 18678 89
all 18679
imp 18680 89
imp 18681 1287
all 18682
= 3396 1298
imp 18684 89
all 18685
imp 18686 89
+ 1303 255
= 17 18688
imp 18689 89
all 18690
imp 18691 89
imp 18692 89
imp 18687 18693
imp 18694 89
imp 18695 89
imp 7500 18696
imp 18697 89
imp 18698 89
imp 393 18699
imp 18700 89
imp 18701 89
all 18702
imp 18703 89
imp 18704 89
all 18705
imp 18706 89
+ 2823 673
= 184 18708
imp 18709 89
all 18710
imp 18711 89
imp 18712 3852
all 18713
all 18714
+ 1249 142
s 18716
* 18717 5
s 18718
= 752 18719
imp 18720 89
all 18721
imp 18722 89
* 1 18719
+ 18724 127
= 17 18725
imp 18726 89
all 18727
imp 18728 89
imp 18729 89
imp 18723 18730
imp 18731 89
imp 18732 89
imp 18715 18733
imp 18734 89
imp 18735 89
imp 393 18736
imp 18737 89
imp 18738 89
all 18739
imp 18740 89
imp 18741 89
all 18742
imp 18743 89
imp 18744 931
all 18745
all 18746
imp 7548 18747
spec 4033 142 4982
spec 18748 17 18749
mp 18707 18750 4982
spec 18683 1 18751
spec 18644 5 18752
imp 672 3852
all 18754
all 18755
* 276 5
s 18757
= 3396 18758
imp 18759 89
all 18760
imp 18761 89
* 1 18758
+ 18763 255
= 17 18764
imp 18765 89
all 18766
imp 18767 89
imp 18768 89
imp 18762 18769
imp 18770 89
imp 18771 89
imp 18756 18772
imp 18773 89
imp 18774 89
imp 393 18775
imp 18776 89
imp 18777 89
all 18778
imp 18779 89
imp 18780 89
all 18781
imp 18782 89
= 1 636
refl 143
law 18785
subst 18784 143 127 4982 18786
subst 18783 127 143 18787 4982
mp 18606 18753 18788
mp 454 4982 18789
intro 18790
gen 18791
mp 146 4982 18792
intro 18793
dne 18794
intro 18795
intro 18796
gen 18797
gen 18798
intro 18799
gen 18800
gen 18801
mp 4055 18569 18802
intro 18803
+ 777 876
= 184 18805
imp 18806 89
all 18807
imp 18808 89
imp 18809 3852
all 18810
all 18811
+ 673 253
s 18813
* 18814 5
s 18815
= 752 18816
imp 18817 89
all 18818
imp 18819 89
* 1 18816
+ 18821 127
= 17 18822
imp 18823 89
all 18824
imp 18825 89
imp 18826 89
imp 18820 18827
imp 18828 89
imp 18829 89
imp 18812 18830
imp 18831 89
imp 18832 89
imp 393 18833
imp 18834 89
imp 18835 89
all 18836
imp 18837 89
imp 18838 89
all 18839
imp 18840 89
imp 18841 931
all 18842
imp 4030 18843
all 18844
+ 680 0
= 184 18846
imp 18847 89
all 18848
imp 18849 89
imp 18850 3852
all 18851
all 18852
* 17069 5
s 18854
= 752 18855
imp 18856 89
all 18857
imp 18858 89
* 1 18855
+ 18860 127
= 17 18861
imp 18862 89
all 18863
imp 18864 89
imp 18865 89
imp 18859 18866
imp 18867 89
imp 18868 89
imp 18853 18869
imp 18870 89
imp 18871 89
imp 393 18872
imp 18873 89
imp 18874 89
all 18875
imp 18876 89
imp 18877 89
all 18878
imp 18879 89
imp 18880 927
all 18881
ind 4030
spec 2759 5 4982
spec 16718 1 18884
imp 4037 4213
imp 18886 89
imp 18887 89
imp 393 18888
imp 18889 89
imp 18890 89
all 18891
imp 18892 89
imp 18893 89
all 18894
imp 18895 89
imp 7476 2232
imp 18896 18897
imp 7511 119
imp 18514 18899
all 18900
spec 4000 17 4982
spec 18901 5 18902
spec 18898 1 18903
mp 3996 18904 4982
= 254 18758
imp 18906 89
all 18907
imp 18908 89
+ 18763 142
= 17 18910
imp 18911 89
all 18912
imp 18913 89
imp 18914 89
imp 18909 18915
imp 18916 89
imp 18917 89
imp 18756 18918
imp 18919 89
imp 18920 89
imp 393 18921
imp 18922 89
imp 18923 89
all 18924
imp 18925 89
imp 18926 89
all 18927
imp 18928 89
subst 18929 8035 17 17863 4982
mp 3955 18905 18930
mp 119 18885 18931
intro 18932
gen 18933
mp 18882 18883 18934
+ 810 680
= 184 18936
imp 18937 89
all 18938
imp 18939 89
imp 18940 3852
all 18941
all 18942
+ 680 255
s 18944
* 18945 5
s 18946
= 752 18947
imp 18948 89
all 18949
imp 18950 89
* 1 18947
+ 18952 127
= 17 18953
imp 18954 89
all 18955
imp 18956 89
imp 18957 89
imp 18951 18958
imp 18959 89
imp 18960 89
imp 18943 18961
imp 18962 89
imp 18963 89
imp 393 18964
imp 18965 89
imp 18966 89
all 18967
imp 18968 89
imp 18969 89
all 18970
imp 18971 89
s 148
* 18973 1
= 5 18974
imp 18975 89
imp 18972 18976
imp 18977 89
imp 18978 89
all 18979
s 1130
= 184 18981
imp 18982 89
all 18983
imp 18984 89
imp 18985 3852
all 18986
all 18987
s 1142
* 18989 5
s 18990
= 752 18991
imp 18992 89
all 18993
imp 18994 89
* 1 18991
+ 18996 127
= 17 18997
imp 18998 89
all 18999
imp 19000 89
imp 19001 89
imp 18995 19002
imp 19003 89
imp 19004 89
imp 18988 19005
imp 19006 89
imp 19007 89
imp 393 19008
imp 19009 89
imp 19010 89
all 19011
imp 19012 89
imp 19013 89
all 19014
imp 19015 89
s 18936
= 184 19017
imp 19018 89
all 19019
imp 19020 89
imp 19021 3852
all 19022
all 19023
s 18945
* 19025 5
s 19026
= 752 19027
imp 19028 89
all 19029
imp 19030 89
* 1 19027
+ 19032 127
= 17 19033
imp 19034 89
all 19035
imp 19036 89
imp 19037 89
imp 19031 19038
imp 19039 89
imp 19040 89
imp 19024 19041
imp 19042 89
imp 19043 89
imp 393 19044
imp 19045 89
imp 19046 89
all 19047
imp 19048 89
imp 19049 89
all 19050
imp 19051 89
+ 1249 777
= 184 19053
imp 19054 89
all 19055
imp 19056 89
imp 19057 3852
all 19058
all 19059
* 18981 5
s 19061
= 752 19062
imp 19063 89
all 19064
imp 19065 89
* 1 19062
+ 19067 127
= 17 19068
imp 19069 89
all 19070
imp 19071 89
imp 19072 89
imp 19066 19073
imp 19074 89
imp 19075 89
imp 19060 19076
imp 19077 89
imp 19078 89
imp 393 19079
imp 19080 89
imp 19081 89
all 19082
imp 19083 89
imp 19084 89
all 19085
imp 19086 89
+ 255 127
s 19088
* 19089 1
= 5 19090
imp 19091 89
imp 19087 19092
imp 19093 89
imp 19094 89
all 19095
imp 19096 89
imp 19052 19097
spec 3965 150 4982
spec 19098 1 19099
+ 127 6
s 150
+ 142 183
= 19103 1
+ 5 127
+ 51 19105
= 1 18973
= 18973 1
+ 19105 51
+ 17 142
+ 19110 51
= 19111 1
+ 51 127
+ 5 19113
+ 17 371
+ 51 25
= 19115 19116
+ 127 8
+ 5 128
= 19118 19119
all 19120
spec 34 5 4982
spec 19121 51 19122
spec 19117 127 19123
+ 5 17855
+ 17 17059
= 19126 25
+ 1 142
= 143 19128
spec 15 127 4982
spec 19129 51 19130
refl 19125
law 19132
subst 19127 17855 19113 19131 19133
+ 19110 1
+ 17 143
= 19135 19136
= 174 19118
all 19138
spec 23 5 4982
spec 19139 127 19140
spec 19137 51 19141
subst 19112 19125 19114 19134 19142
subst 19112 19114 19106 19124 19143
s 19105
= 1 19111
+ 19105 0
s 19147
+ 19110 0
s 19149
= 19150 208
add0 19105
law 19152
refl 19148
law 19154
subst 19151 19147 19105 19153 19155
addS 19105 0
law 19157
subst 19112 19148 19145 19156 19158
refl 19109
law 19160
subst 19146 19109 19145 19159 19161
= 18973 208
spec 19129 5 19130
refl 19102
law 19165
subst 19163 150 19105 19164 19166
subst 19108 19145 19109 19162 19167
subst 19108 19109 19106 19144 19168
subst 19107 19102 19106 19169 19166
+ 127 10493
+ 142 17843
= 19172 1
+ 51 150
+ 51 148
= 19175 371
refl 19174
law 19177
subst 19176 150 19105 19164 19178
+ 142 371
+ 51 143
= 19180 19181
+ 255 8
+ 5 1344
= 19183 19184
all 19185
spec 34 127 4982
spec 19186 51 19187
spec 19182 5 19188
subst 19173 19174 19106 19179 19189
= 19103 143
= 183 1
= 25 42
spec 15 5 4982
spec 19193 51 19194
= 1 17850
= 17850 1
= 17858 208
refl 11604
law 19199
subst 19198 8025 5 8038 19200
addS 5 0
law 19202
subst 19197 11604 6 19201 19203
refl 11600
law 19205
subst 19196 11600 6 19204 19206
subst 19192 11600 10493 19195 19207
refl 19101
law 19209
subst 19191 6 10493 19208 19210
subst 19104 19171 19106 19190 19211
subst 19104 19106 19102 19170 19212
subst 18929 19101 19102 19213 4982
mp 19016 19100 19214
subst 2025 5 18974 4982 6752
* 1 18973
* 5 19089
= 19218 1
* 1 142
+ 1379 19220
+ 1 19221
* 19089 5
= 1 19223
= 19223 1
+ 51 19110
* 19226 1
+ 127 255
+ 51 19228
* 19229 5
= 19230 1
* 19110 1
+ 55 19232
* 19228 5
+ 379 19234
= 19235 1
+ 1 19232
+ 5 19234
= 19238 8
= 19234 1
+ 70 1428
+ 163 2092
= 19242 1
+ 1379 1428
+ 1758 2092
+ 1758 1
= 19245 19246
* 1 255
= 1283 19248
spec 66 142 4982
spec 19249 1 19250
refl 19244
law 19252
subst 19247 1428 19220 19251 19253
+ 1 2092
= 19242 19255
= 450 1058
spec 66 17 4982
spec 19257 1 19258
refl 19241
law 19260
subst 19256 70 1379 19259 19261
subst 19243 19244 19221 19254 19262
* 19228 1
+ 450 1283
= 19264 19265
+ 142 5
* 19267 1
+ 1428 59
= 19268 19269
all 19270
spec 80 17 4982
spec 19271 142 19272
spec 19266 1 19273
subst 19240 19241 19221 19263 19274
refl 19237
law 19276
subst 19239 19232 19221 19275 19277
+ 1 19234
= 19235 19279
refl 19233
law 19281
subst 19280 55 1 9415 19282
subst 19236 19237 19222 19278 19283
* 19229 1
+ 55 19264
= 19285 19286
spec 10547 19110 10548
spec 19287 1 19288
subst 19231 19233 19222 19284 19289
= 19223 64
= 19089 1
+ 19228 51
= 19293 1
+ 17 17030
+ 127 371
+ 51 128
= 19296 19297
+ 142 8
+ 5 143
= 19299 19300
all 19301
spec 34 17 4982
spec 19302 51 19303
spec 19298 142 19304
+ 127 17063
= 19306 128
refl 19126
law 19308
subst 19307 17059 17030 17062 19309
+ 19228 1
+ 127 1344
= 19311 19312
+ 19267 1
= 19314 19299
all 19315
spec 23 17 4982
spec 19316 142 19317
spec 19313 51 19318
subst 19294 19126 19295 19310 19319
subst 19294 19295 19226 19305 19320
s 19110
= 1 19293
+ 19228 0
s 19324
= 19325 208
add0 19110
law 19327
refl 19150
law 19329
subst 19326 19149 19110 19328 19330
addS 19110 0
law 19332
subst 19294 19150 19322 19331 19333
refl 19111
law 19335
subst 19323 19111 19322 19334 19336
= 19089 208
spec 17060 17 17061
refl 18973
law 19340
subst 19338 148 19110 19339 19341
subst 19292 19322 19111 19337 19342
subst 19292 19111 19226 19321 19343
refl 18974
law 19345
subst 19291 18973 19226 19344 19346
subst 19225 19227 19222 19290 19347
subst 19224 18974 19222 19348 19346
* 1 19226
* 5 19229
= 19351 1
* 1 19110
+ 52 19353
* 5 19228
+ 7697 19355
= 19356 1
+ 1 19353
+ 5 19355
= 19359 8
* 5 128
+ 1758 59
= 19361 19362
spec 73 17 11938
spec 19363 142 19364
refl 19358
law 19366
subst 19360 19353 19221 19365 19367
+ 1 19355
= 19356 19369
refl 19354
law 19371
subst 19370 52 1 11931 19372
subst 19357 19358 19222 19368 19373
spec 11937 19110 11939
subst 19352 19354 19222 19374 19375
= 19218 59
refl 19217
law 19378
subst 19377 18973 19226 19344 19379
subst 19219 19350 19222 19376 19380
subst 19219 19222 18974 19349 19381
= 1283 69
imp 19383 89
all 19384
imp 19385 89
imp 1391 19386
= 1554 69
imp 19388 89
all 19389
imp 19390 89
imp 18490 19391
all 19392
spec 461 127 4982
spec 19393 1 19394
spec 19387 18973 19395
imp 19087 1287
spec 19397 1 4982
mp 18972 19398 4982
mp 1432 19396 19399
subst 1287 19217 18974 19382 19400
subst 1287 18974 5 19216 19401
intro 19402
mp 18975 4982 4982
intro 19404
intro 19405
mp 18977 4982 19406
intro 19407
dne 19408
mp 18975 19403 19409
intro 19410
mp 18972 4982 4982
intro 19412
intro 19413
mp 18977 4982 19414
intro 19415
dne 19416
mp 18972 19411 19417
intro 19418
mp 18978 19419 4982
mp 1685 4982 19420
intro 19421
gen 19422
mp 18980 19215 19423
intro 19424
dne 19425
intro 19426
gen 19427
intro 19428
gen 19429
mp 18845 18935 19430
intro 19431
gen 19432
gen 19433
mp 4034 18804 19434
intro 19435
imp 4082 3852
all 19437
all 19438
imp 19439 16865
imp 19440 89
imp 19441 89
imp 393 19442
imp 19443 89
imp 19444 89
all 19445
imp 19446 89
imp 19447 89
all 19448
imp 19449 89
imp 19439 4102
imp 19451 89
imp 19452 89
imp 393 19453
imp 19454 89
imp 19455 89
all 19456
imp 19457 89
imp 19458 89
all 19459
imp 19460 89
imp 19461 119
imp 19450 19462
all 19463
all 19464
imp 4000 19465
all 19466
imp 3855 16899
imp 19468 89
imp 19469 89
imp 393 19470
imp 19471 89
imp 19472 89
all 19473
imp 19474 89
imp 19475 89
all 19476
imp 19477 89
imp 3928 119
imp 19478 19479
all 19480
all 19481
ind 4000
spec 3929 1 4982
mp 3928 19484 4982
subst 3823 1 51 19485 5798
spec 3929 5 4982
mp 19478 19487 4982
subst 2232 51 1 19486 19488
intro 19489
intro 19490
gen 19491
gen 19492
mp 19482 19483 19493
= 17 281
imp 19495 89
imp 7476 19496
imp 19497 89
imp 19498 89
all 19499
imp 17928 3852
all 19501
all 19502
imp 19503 17947
imp 19504 89
imp 19505 89
imp 393 19506
imp 19507 89
imp 19508 89
all 19509
imp 19510 89
imp 19511 89
all 19512
imp 19513 89
= 5 264
imp 19515 89
imp 7511 19516
imp 19517 89
imp 19518 89
all 19519
imp 19520 89
imp 19514 19521
spec 3965 17 4982
spec 19522 5 19523
mp 19450 19524 4982
= 17 264
imp 19526 89
imp 7511 19527
imp 19528 89
imp 19529 89
all 19530
imp 19503 18196
imp 19532 89
imp 19533 89
imp 393 19534
imp 19535 89
imp 19536 89
all 19537
imp 19538 89
imp 19539 89
all 19540
imp 19541 89
imp 17598 3852
all 19543
all 19544
imp 19545 18260
imp 19546 89
imp 19547 89
imp 393 19548
imp 19549 89
imp 19550 89
all 19551
imp 19552 89
imp 19553 89
all 19554
imp 19555 89
* 256 1
= 5 19557
imp 19558 89
imp 7548 19559
imp 19560 89
imp 19561 89
all 19562
imp 19563 89
imp 19556 19564
spec 3965 127 4982
spec 19565 5 19566
mp 19542 19567 4982
= 127 17
= 10763 1
mp 19526 4982 4982
intro 19571
intro 19572
mp 19528 4982 19573
intro 19574
dne 19575
subst 2006 17 264 19576 7614
= 10763 19557
imp 7537 17125
imp 19579 89
imp 19580 89
imp 393 19581
imp 19582 89
imp 19583 89
all 19584
imp 19585 89
imp 19586 89
all 19587
imp 19588 89
imp 7548 2232
imp 19589 19590
imp 18532 8158
imp 19592 89
imp 19593 89
imp 393 19594
imp 19595 89
imp 19596 89
all 19597
imp 19598 89
imp 19599 89
all 19600
imp 19601 89
imp 19602 119
imp 18543 19603
all 19604
spec 19605 5 4982
spec 19591 1 19606
= 127 261
imp 19608 89
imp 18514 19609
mp 18514 4982 4982
intro 19611
intro 19612
mp 19610 4982 19613
intro 19614
dne 19615
mp 18514 19607 19616
mp 7511 4982 4982
intro 19618
intro 19619
mp 19528 4982 19620
intro 19621
dne 19622
mp 7511 19617 19623
refl 261
law 19625
subst 19578 5 1 19624 19626
subst 19570 264 17 19577 19627
mp 19608 4982 4982
intro 19629
intro 19630
mp 19610 4982 19631
intro 19632
dne 19633
subst 8034 261 17 19628 19634
mp 19569 4982 19635
intro 19636
gen 19637
mp 19531 19568 19638
intro 19639
dne 19640
mp 37 4982 19641
intro 19642
gen 19643
mp 19500 19525 19644
intro 19645
dne 19646
intro 19647
intro 19648
gen 19649
gen 19650
intro 19651
gen 19652
mp 19467 19494 19653
mp 4001 19436 19654
intro 19655
= 17 208
imp 19657 89
all 19658
spec 518 5 4982
mp 437 19660 4982
= 17 58
imp 19662 89
imp 3880 19663
imp 19664 89
imp 19665 89
all 19666
= 184 256
imp 19668 89
all 19669
imp 19670 89
imp 19671 3852
all 19672
all 19673
* 1907 5
s 19675
= 254 19676
imp 19677 89
all 19678
imp 19679 89
* 1 19676
+ 19681 142
= 17 19682
imp 19683 89
all 19684
imp 19685 89
imp 19686 89
imp 19680 19687
imp 19688 89
imp 19689 89
imp 19674 19690
imp 19691 89
imp 19692 89
imp 393 19693
imp 19694 89
imp 19695 89
all 19696
imp 19697 89
imp 19698 89
all 19699
imp 19700 89
spec 3965 1 4982
spec 3964 5 19702
subst 18783 17 208 4982 4982
mp 19701 19703 19704
spec 2148 1 4982
subst 2006 17 58 4982 7614
= 2124 64
subst 19708 127 6 4982 16460
subst 16421 58 17 19707 19709
mp 451 19706 19710
intro 19711
intro 19712
mp 19662 4982 4982
intro 19714
intro 19715
mp 19664 4982 19716
intro 19717
dne 19718
mp 19662 19713 19719
intro 19720
mp 3880 4982 4982
intro 19722
intro 19723
mp 19664 4982 19724
intro 19725
dne 19726
mp 3880 19721 19727
intro 19728
mp 19665 19729 4982
mp 2150 4982 19730
intro 19731
gen 19732
mp 19667 19705 19733
intro 19734
dne 19735
mp 454 4982 19736
intro 19737
gen 19738
mp 19659 19661 19739
intro 19740
dne 19741
intro 19742
intro 19743
gen 19744
gen 19745
mp 3985 19656 19746
intro 19747
imp 12105 480
imp 11153 19749
imp 689 592
imp 12135 19751
all 19752
imp 12186 592
imp 672 19754
all 19755
imp 19753 19756
all 19757
imp 12225 480
imp 12213 19759
all 19760
ind 19753
spec 97 5 4982
subst 592 51 1 12332 19763
intro 19764
intro 19765
gen 19766
mp 19761 19762 19767
= 281 142
imp 19769 89
all 19770
imp 19771 89
= 281 17
imp 19773 89
all 19774
imp 19775 89
imp 3630 932
all 19777
imp 19778 89
imp 480 19779
imp 19780 89
imp 19781 89
imp 19776 19782
imp 19783 89
= 264 127
imp 19785 89
all 19786
imp 19787 89
= 19557 5
imp 19789 89
all 19790
imp 19791 89
imp 931 1432
imp 19792 19793
all 19794
imp 19795 89
imp 2493 19796
imp 19797 89
imp 19798 89
imp 19788 19799
imp 19800 89
imp 19801 19777
= 19557 17
imp 19803 89
all 19804
imp 19805 89
* 876 1
= 19807 5
imp 19808 89
all 19809
imp 19810 89
imp 19811 1686
all 19812
imp 19813 89
imp 454 19814
imp 19815 89
imp 19816 89
imp 19806 19817
imp 19818 89
imp 19792 1695
imp 19819 19820
all 19821
= 19807 17
imp 19823 89
all 19824
imp 19825 89
* 1296 1
= 19827 5
imp 19828 89
all 19829
imp 19830 89
imp 19831 1686
all 19832
imp 19833 89
imp 454 19834
imp 19835 89
imp 19836 89
imp 19826 19837
imp 19838 89
imp 19811 1695
imp 19839 19840
all 19841
all 19842
spec 1700 183 4982
spec 19843 1 19844
spec 19822 5 19845
spec 19802 127 19846
all 19820
imp 19848 89
imp 927 19849
imp 19850 89
imp 19851 89
imp 3630 19852
imp 19853 89
imp 12624 19854
imp 12609 19855
imp 4519 19856
all 19840
imp 19858 89
imp 927 19859
imp 19860 89
imp 19861 89
imp 19792 19862
imp 19863 89
imp 12764 19864
imp 12749 19865
imp 9959 19866
all 19867
spec 7533 17 4982
spec 19868 1 19869
spec 19857 5 19870
mp 3592 19871 4982
mp 12528 19872 4982
mp 12594 19873 4982
mp 19784 19847 19874
= 371 276
imp 19876 89
all 19877
imp 19878 89
imp 7237 548
imp 441 19880
spec 19881 183 4982
spec 375 17 4982
mp 19879 19882 19883
mp 3592 19884 4982
mp 19772 19875 19885
imp 12941 548
imp 12929 19887
spec 19888 1 4982
mp 12925 19889 13004
mp 12528 19890 4982
mp 658 19886 19891
mp 2489 4982 19892
intro 19893
gen 19894
mp 12530 12547 19895
intro 19896
dne 19897
intro 19898
intro 19899
gen 19900
intro 19901
gen 19902
mp 19758 19768 19903
spec 19753 17 19904
spec 19750 5 19905
mp 11149 19906 11189
mp 351 19907 4982
intro 19908
intro 19909
intro 19910
intro 19911
gen 19912
gen 19913
gen 19914
gen 19915
gen 19916
mp 3981 19748 19917
intro 19918
imp 3941 441
all 19920
imp 3968 19921
all 19922
imp 3928 441
all 19924
ind 3968
subst 441 51 1 19486 12339
intro 19927
gen 19928
mp 19925 19926 19929
= 5 281
imp 19931 89
imp 7476 19932
imp 19933 89
imp 19934 89
all 19935
imp 19936 89
imp 19461 19937
spec 3965 5 4982
spec 19938 1 19939
mp 3941 19940 4982
subst 2025 5 3956 4982 6752
= 371 253
imp 19943 89
all 19944
imp 19945 89
= 371 261
imp 19947 89
all 19948
imp 19949 89
imp 441 19950
imp 19946 19951
spec 448 183 4982
spec 19952 1 19953
mp 19879 19954 19883
spec 18375 1 4982
mp 3955 19956 4982
mp 441 19955 19957
subst 441 3956 5 19942 19958
intro 19959
mp 3957 4982 4982
intro 19961
intro 19962
mp 3959 4982 19963
intro 19964
dne 19965
mp 3957 19960 19966
intro 19967
mp 3955 4982 4982
intro 19969
intro 19970
mp 3959 4982 19971
intro 19972
dne 19973
mp 3955 19968 19974
intro 19975
mp 3960 19976 4982
mp 437 4982 19977
intro 19978
gen 19979
mp 3962 19941 19980
intro 19981
dne 19982
intro 19983
gen 19984
intro 19985
gen 19986
mp 19923 19930 19987
mp 3969 19919 19988
intro 19989
imp 19500 89
= 127 264
imp 19992 89
imp 7511 19993
imp 19994 89
imp 19995 89
all 19996
imp 19997 89
s 10763
= 7 19999
imp 20000 89
all 20001
imp 20002 89
* 1 19999
+ 20004 5
= 127 20005
imp 20006 89
all 20007
imp 20008 89
imp 20009 89
imp 20003 20010
imp 20011 89
imp 20012 89
all 20013
= 255 315
imp 20015 89
all 20016
imp 20017 89
imp 20018 89
imp 313 20019
imp 20020 89
imp 20021 89
all 20022
imp 20023 89
all 20024
spec 516 5 4982
spec 20025 1 20026
spec 514 127 20027
= 142 19557
imp 20029 89
imp 7548 20030
imp 20031 89
imp 20032 89
all 20033
imp 20034 89
spec 20033 1 4982
= 142 386
imp 20037 89
all 20038
imp 20039 89
imp 20040 89
imp 384 20041
imp 20042 89
= 673 315
imp 20044 89
all 20045
imp 20046 89
imp 20047 89
imp 313 20048
imp 20049 89
= 673 3844
imp 20051 89
all 20052
imp 20053 89
imp 20054 89
imp 3843 20055
imp 20056 89
imp 20050 20057
imp 1180 20058
all 20059
all 20060
= 184 1185
imp 20062 89
all 20063
imp 20064 89
+ 1190 17
= 142 20066
imp 20067 89
all 20068
imp 20069 89
imp 20070 89
imp 20065 20071
imp 20072 89
imp 20073 89
imp 20061 20074
imp 20075 89
imp 20076 89
imp 20043 20077
imp 20078 89
imp 20079 89
all 20080
imp 20081 89
spec 7509 17 4982
= 378 11576
imp 20084 89
all 20085
imp 20086 89
* 1 11576
+ 20088 51
= 127 20089
imp 20090 89
all 20091
imp 20092 89
imp 20093 89
imp 20087 20094
imp 20095 89
* 401 142
s 20097
= 3839 20098
imp 20099 89
all 20100
imp 20101 89
* 1 20098
+ 20103 3837
= 255 20104
imp 20105 89
all 20106
imp 20107 89
imp 20108 89
imp 20102 20109
imp 20110 89
imp 834 20111
imp 1011 20112
all 20113
all 20114
imp 20115 20013
imp 20116 89
imp 20117 89
imp 20096 20118
imp 20119 89
spec 20080 5 4982
mp 20096 4982 4982
= 752 3234
imp 20123 89
all 20124
imp 20125 89
= 7 560
imp 20127 89
all 20128
imp 20129 89
* 1 560
+ 20131 5
= 673 20132
imp 20133 89
all 20134
imp 20135 89
imp 20136 89
imp 20130 20137
imp 20138 89
+ 18758 1
* 1907 255
s 20141
= 20140 20142
imp 20143 89
all 20144
imp 20145 89
* 1 20142
+ 20147 18757
= 673 20148
imp 20149 89
all 20150
imp 20151 89
imp 20152 89
imp 20146 20153
imp 20154 89
imp 20139 20155
imp 20126 20156
= 3839 12173
imp 20158 89
all 20159
imp 20160 89
+ 12178 3837
= 680 20162
imp 20163 89
all 20164
imp 20165 89
imp 20166 89
imp 20161 20167
imp 20168 89
imp 689 20169
imp 17598 20170
all 20171
spec 20172 5 4982
spec 20157 1 20173
= 2816 1296
imp 20175 89
all 20176
imp 20177 89
imp 9923 9498
imp 5091 20179
spec 10876 673 10877
spec 20180 876 20181
mp 1011 20182 4982
spec 117 673 4982
mp 20178 20183 20184
mp 4082 20174 20185
mp 834 20186 4982
intro 20187
intro 20188
gen 20189
gen 20190
mp 20115 4982 20191
mp 20012 20192 4982
intro 20193
mp 20117 20122 20194
intro 20195
mp 20120 20121 20196
intro 20197
mp 20082 20083 20198
intro 20199
mp 7511 4982 20200
+ 1032 1
* 4086 17
s 20203
= 20202 20204
imp 20205 89
all 20206
imp 20207 89
* 1 20204
+ 20209 1031
= 127 20210
imp 20211 89
all 20212
imp 20213 89
imp 20214 89
imp 20208 20215
imp 20216 89
= 254 20204
imp 20218 89
all 20219
imp 20220 89
+ 20209 142
= 127 20222
imp 20223 89
all 20224
imp 20225 89
imp 20226 89
imp 20221 20227
imp 20228 89
* 13282 127
s 20230
= 3396 20231
imp 20232 89
all 20233
imp 20234 89
* 1 20231
+ 20236 255
= 142 20237
imp 20238 89
all 20239
imp 20240 89
imp 20241 89
imp 20235 20242
imp 20243 89
= 7 20231
imp 20245 89
all 20246
imp 20247 89
+ 20236 5
= 142 20249
imp 20250 89
all 20251
imp 20252 89
imp 20253 89
imp 20248 20254
imp 20255 89
imp 20256 8034
imp 20244 20257
* 13752 142
s 20259
= 184 20260
imp 20261 89
all 20262
imp 20263 89
* 1 20260
+ 20265 17
= 255 20266
imp 20267 89
all 20268
imp 20269 89
imp 20270 89
imp 20264 20271
imp 20272 89
= 7 20260
imp 20274 89
all 20275
imp 20276 89
+ 20265 5
= 255 20278
imp 20279 89
all 20280
imp 20281 89
imp 20282 89
imp 20277 20283
imp 20284 89
imp 20285 119
imp 20273 20286
all 20287
= 184 560
imp 20289 89
all 20290
imp 20291 89
+ 20131 17
= 673 20293
imp 20294 89
all 20295
imp 20296 89
imp 20297 89
imp 20292 20298
imp 20299 89
imp 20139 119
imp 20300 20301
all 20302
all 20303
= 680 344
imp 20305 89
all 20306
imp 20307 89
imp 20308 89
imp 342 20309
imp 20310 89
= 680 356
imp 20312 89
all 20313
imp 20314 89
imp 20315 89
imp 355 20316
imp 20317 89
imp 20318 119
imp 20311 20319
all 20320
all 20321
all 20322
spec 369 17 4982
spec 20323 5 20324
spec 20304 253 20325
spec 20288 127 20326
spec 20258 264 20327
mp 20229 20328 4982
= 3396 256
imp 20330 89
all 20331
imp 20332 89
= 5976 876
imp 20334 89
all 20335
imp 20336 89
* 876 127
s 20338
= 7 20339
imp 20340 89
all 20341
imp 20342 89
* 1 20339
+ 20344 5
= 142 20345
imp 20346 89
all 20347
imp 20348 89
imp 20349 89
imp 20343 20350
imp 20351 89
+ 1185 1
= 20353 20231
imp 20354 89
all 20355
imp 20356 89
+ 20236 1184
= 142 20358
imp 20359 89
all 20360
imp 20361 89
imp 20362 89
imp 20357 20363
imp 20364 89
imp 20352 20365
imp 20337 20366
imp 4082 20112
all 20368
spec 20369 142 4982
spec 20367 1 20370
spec 107 253 4982
mp 20333 20371 20372
mp 20012 20373 4982
mp 20217 20329 20374
mp 19992 20201 20375
intro 20376
mp 19995 20036 20377
intro 20378
mp 20035 4982 20379
intro 20380
gen 20381
mp 20014 20028 20382
intro 20383
dne 20384
intro 20385
mp 995 4982 4982
intro 20387
intro 20388
mp 3931 4982 20389
intro 20390
dne 20391
mp 995 20386 20392
intro 20393
mp 3883 4982 4982
intro 20395
intro 20396
mp 3931 4982 20397
intro 20398
dne 20399
mp 3883 20394 20400
intro 20401
mp 3932 4982 4982
intro 20403
intro 20404
mp 3934 4982 20405
intro 20406
dne 20407
mp 3932 20402 20408
intro 20409
mp 393 4982 4982
intro 20411
intro 20412
mp 3934 4982 20413
intro 20414
dne 20415
mp 393 20410 20416
intro 20417
mp 3935 20418 4982
mp 19998 4982 20419
intro 20420
gen 20421
mp 3937 4982 20422
intro 20423
dne 20424
mp 19991 4982 20425
intro 20426
gen 20427
mp 3940 4982 20428
intro 20429
dne 20430
intro 20431
gen 20432
gen 20433
mp 3966 19990 20434
intro 20435
= 254 11576
imp 20437 89
all 20438
imp 20439 89
+ 20088 142
= 127 20441
imp 20442 89
all 20443
imp 20444 89
imp 20445 89
imp 20440 20446
imp 20447 89
= 7 11576
imp 20449 89
all 20450
imp 20451 89
+ 20088 5
= 127 20453
imp 20454 89
all 20455
imp 20456 89
imp 20457 89
imp 20452 20458
imp 20459 89
imp 20460 5869
imp 20448 20461
= 184 11635
imp 20463 89
all 20464
imp 20465 89
* 1 11635
+ 20467 17
= 142 20468
imp 20469 89
all 20470
imp 20471 89
imp 20472 89
imp 20466 20473
imp 20474 89
= 7 11635
imp 20476 89
all 20477
imp 20478 89
+ 20467 5
= 142 20480
imp 20481 89
all 20482
imp 20483 89
imp 20484 89
imp 20479 20485
imp 20486 89
imp 20487 119
imp 20475 20488
all 20489
= 673 344
imp 20491 89
all 20492
imp 20493 89
imp 20494 89
imp 342 20495
imp 20496 89
= 673 356
imp 20498 89
all 20499
imp 20500 89
imp 20501 89
imp 355 20502
imp 20503 89
imp 20504 119
imp 20497 20505
all 20506
all 20507
all 20508
spec 369 5 4982
spec 20509 1 20510
spec 367 0 20511
spec 20490 17 20512
spec 20462 51 20513
mp 967 20514 4982
mp 393 20515 4982
intro 20516
mp 967 4982 4982
intro 20518
intro 20519
mp 3918 4982 20520
intro 20521
dne 20522
mp 967 20517 20523
intro 20524
mp 3855 4982 4982
intro 20526
intro 20527
mp 3918 4982 20528
intro 20529
dne 20530
mp 3855 20525 20531
intro 20532
mp 3919 4982 4982
intro 20534
intro 20535
mp 3921 4982 20536
intro 20537
dne 20538
mp 3919 20533 20539
intro 20540
mp 3921 4982 20413
intro 20542
dne 20543
mp 393 20541 20544
intro 20545
mp 3922 20546 4982
mp 11693 4982 20547
intro 20548
gen 20549
mp 3924 4982 20550
intro 20551
dne 20552
mp 4603 4982 20553
intro 20554
gen 20555
mp 3927 4982 20556
intro 20557
dne 20558
intro 20559
gen 20560
mp 3930 20436 20561
intro 20562
imp 3941 89
all 20564
imp 20565 89
imp 3916 20566
all 20567
imp 3928 89
all 20569
imp 20570 89
ind 3916
spec 20569 51 4982
mp 3866 20573 4982
intro 20574
mp 20571 20572 20575
imp 19461 89
all 20577
imp 20578 89
spec 20577 58 4982
* 256 127
s 20581
+ 20582 1
= 20583 4088
imp 20584 89
all 20585
imp 20586 89
+ 4093 20581
= 17 20588
imp 20589 89
all 20590
imp 20591 89
imp 20592 89
imp 20587 20593
imp 20594 89
imp 20595 89
imp 19439 20596
imp 20597 89
imp 20598 89
imp 393 20599
imp 20600 89
imp 20601 89
all 20602
imp 20603 89
imp 20604 89
all 20605
imp 20606 89
imp 3955 20607
spec 3912 5 4982
spec 20608 1 20609
mp 3880 20610 4982
mp 3910 20580 20611
intro 20612
mp 20579 4982 20613
intro 20614
gen 20615
mp 3915 4982 20616
intro 20617
dne 20618
intro 20619
gen 20620
mp 20568 20576 20621
mp 3917 20563 20622
intro 20623
* 256 142
s 20625
+ 20626 1
= 20627 4088
imp 20628 89
all 20629
imp 20630 89
+ 4093 20625
= 17 20632
imp 20633 89
all 20634
imp 20635 89
imp 20636 89
imp 20631 20637
imp 20638 89
imp 20639 89
imp 19439 20640
imp 20641 89
imp 20642 89
imp 393 20643
imp 20644 89
imp 20645 89
all 20646
imp 20647 89
imp 20648 89
all 20649
imp 20650 89
* 876 255
s 20652
+ 20653 1
= 20654 17933
imp 20655 89
all 20656
imp 20657 89
+ 17938 20652
= 17 20659
imp 20660 89
all 20661
imp 20662 89
imp 20663 89
imp 20658 20664
imp 20665 89
imp 20666 89
imp 19503 20667
imp 20668 89
imp 20669 89
imp 393 20670
imp 20671 89
imp 20672 89
all 20673
imp 20674 89
imp 20675 89
all 20676
imp 20677 89
= 7 557
imp 20679 89
all 20680
imp 20681 89
* 1 557
+ 20683 5
= 673 20684
imp 20685 89
all 20686
imp 20687 89
imp 20688 89
imp 20682 20689
imp 20690 89
imp 20691 322
imp 17928 20692
all 20693
all 20694
imp 20695 89
imp 20666 20696
imp 20697 89
imp 20698 89
all 20699
imp 20700 89
imp 20701 89
all 20702
imp 689 322
imp 17598 20704
all 20705
all 20706
imp 20707 89
imp 18259 20708
imp 20709 89
imp 20710 89
all 20711
imp 20712 89
imp 20713 89
all 20714
imp 20715 89
= 810 779
imp 20717 89
all 20718
imp 20719 89
imp 20720 89
imp 776 20721
imp 20722 89
imp 20723 322
imp 770 20724
all 20725
all 20726
imp 20727 89
imp 766 20728
imp 20729 89
imp 20730 89
all 20731
imp 20732 89
imp 20733 89
all 20734
imp 20735 89
all 20736
all 20737
spec 802 5 4982
spec 20738 1 20739
spec 800 276 20740
spec 20716 11317 20741
* 1296 673
s 20743
+ 20744 1
= 20745 17603
imp 20746 89
all 20747
imp 20748 89
+ 17608 20743
= 17 20750
imp 20751 89
all 20752
imp 20753 89
imp 20754 89
imp 20749 20755
imp 20756 89
imp 20757 89
imp 19545 20758
imp 20759 89
imp 20760 89
imp 393 20761
imp 20762 89
imp 20763 89
all 20764
imp 20765 89
imp 20766 89
all 20767
imp 20768 89
imp 17632 3852
all 20770
all 20771
* 3234 680
s 20773
+ 20774 1
= 20775 17637
imp 20776 89
all 20777
imp 20778 89
+ 17642 20773
= 17 20780
imp 20781 89
all 20782
imp 20783 89
imp 20784 89
imp 20779 20785
imp 20786 89
imp 20787 89
imp 20772 20788
imp 20789 89
imp 20790 89
imp 393 20791
imp 20792 89
imp 20793 89
all 20794
imp 20795 89
imp 20796 89
all 20797
imp 20798 89
= 127 386
imp 20800 89
all 20801
imp 20802 89
imp 20803 89
imp 384 20804
imp 20805 89
= 255 3844
imp 20807 89
all 20808
imp 20809 89
imp 20810 89
imp 3843 20811
imp 20812 89
imp 20021 20813
imp 17598 20814
all 20815
all 20816
= 127 20750
imp 20818 89
all 20819
imp 20820 89
imp 20821 89
imp 20749 20822
imp 20823 89
imp 20824 89
imp 20817 20825
imp 20826 89
imp 20827 89
imp 20806 20828
imp 20829 89
imp 20830 89
all 20831
imp 20832 89
spec 20797 5 4982
spec 20831 1 4982
= 378 11635
imp 20836 89
all 20837
imp 20838 89
+ 20467 51
= 142 20840
imp 20841 89
all 20842
imp 20843 89
imp 20844 89
imp 20839 20845
imp 20846 89
= 371 876
imp 20848 89
all 20849
imp 20850 89
= 371 1296
imp 20852 89
all 20853
imp 20854 89
= 7 3575
imp 20856 89
all 20857
imp 20858 89
+ 3580 5
= 255 20860
imp 20861 89
all 20862
imp 20863 89
imp 20864 89
imp 20859 20865
imp 20866 89
imp 20867 20460
imp 20855 20868
spec 20694 0 4982
spec 20869 51 20870
spec 375 255 4982
mp 20851 20871 20872
mp 20847 20873 4982
mp 393 4982 20874
imp 13750 89
* 401 255
s 20877
= 3839 20878
imp 20879 89
all 20880
imp 20881 89
* 1 20878
+ 20883 3837
= 673 20884
imp 20885 89
all 20886
imp 20887 89
imp 20888 89
imp 20882 20889
imp 20890 89
= 11740 3234
imp 20892 89
all 20893
imp 20894 89
= 1908 4432
imp 20896 89
all 20897
imp 20898 89
* 1907 673
s 20900
= 7 20901
imp 20902 89
all 20903
imp 20904 89
* 1 20901
+ 20906 5
= 680 20907
imp 20908 89
all 20909
imp 20910 89
imp 20911 89
imp 20905 20912
imp 20913 89
* 1907 142
s 20915
= 7 20916
imp 20917 89
all 20918
imp 20919 89
* 1 20916
+ 20921 5
= 255 20922
imp 20923 89
all 20924
imp 20925 89
imp 20926 89
imp 20920 20927
imp 20928 89
imp 20914 20929
imp 20899 20930
imp 786 20691
imp 17632 20932
all 20933
spec 20934 6 4982
spec 20931 58 20935
= 1908 6
imp 20937 89
all 20938
imp 20939 89
imp 9498 20940
spec 190 6 4982
spec 20941 680 20942
mp 1180 20943 4982
mp 20895 20936 20944
= 20140 20901
imp 20946 89
all 20947
imp 20948 89
+ 20906 18757
= 680 20950
imp 20951 89
all 20952
imp 20953 89
imp 20954 89
imp 20949 20955
imp 20956 89
imp 4915 20957
imp 7277 20958
* 401 680
s 20960
= 3839 20961
imp 20962 89
all 20963
imp 20964 89
* 1 20961
+ 20966 3837
= 777 20967
imp 20968 89
all 20969
imp 20970 89
imp 20971 89
imp 20965 20972
imp 20973 89
imp 786 20974
imp 3213 20975
all 20976
spec 20977 5 4982
spec 20959 1 20978
mp 1180 20979 4982
all 20934
imp 17669 820
all 20982
all 20983
= 752 4432
imp 20985 89
all 20986
imp 20987 89
imp 363 4915
imp 20988 20989
imp 20984 20990
= 184 7288
imp 20992 89
all 20993
imp 20994 89
* 183 810
s 20996
= 7 20997
imp 20998 89
all 20999
imp 21000 89
* 1 20997
+ 21002 5
= 1249 21003
imp 21004 89
all 21005
imp 21006 89
imp 21007 89
imp 21001 21008
imp 21009 89
imp 21010 786
imp 20995 21011
all 21012
all 21013
imp 20691 786
imp 17632 21015
imp 21014 21016
all 21017
* 183 1249
s 21019
= 7 21020
imp 21021 89
all 21022
imp 21023 89
* 1 21020
+ 21025 5
= 1511 21026
imp 21027 89
all 21028
imp 21029 89
imp 21030 89
imp 21024 21031
imp 21032 89
imp 21033 819
imp 672 21034
all 21035
all 21036
imp 689 819
imp 827 21038
imp 21037 21039
all 21040
all 21041
* 183 1511
s 21043
= 7 21044
imp 21045 89
all 21046
imp 21047 89
* 1 21044
+ 21049 5
= 2823 21050
imp 21051 89
all 21052
imp 21053 89
imp 21054 89
imp 21048 21055
imp 21056 89
= 1249 682
imp 21058 89
all 21059
imp 21060 89
imp 21061 89
imp 679 21062
imp 21063 89
imp 21057 21064
imp 672 21065
all 21066
all 21067
= 777 730
imp 21069 89
all 21070
imp 21071 89
imp 21072 89
imp 728 21073
imp 21074 89
imp 21075 21010
imp 827 21076
imp 21068 21077
all 21078
all 21079
all 21080
* 183 2823
s 21082
= 7 21083
imp 21084 89
all 21085
imp 21086 89
* 1 21083
+ 21088 5
= 2554 21089
imp 21090 89
all 21091
imp 21092 89
imp 21093 89
imp 21087 21094
imp 21095 89
imp 21096 689
imp 672 21097
all 21098
all 21099
imp 834 21033
imp 827 21101
imp 21100 21102
all 21103
all 21104
all 21105
all 21106
= 3214 812
imp 21108 89
all 21109
imp 21110 89
imp 21111 89
imp 809 21112
imp 21113 89
imp 21114 689
imp 672 21115
all 21116
all 21117
= 2823 682
imp 21119 89
all 21120
imp 21121 89
imp 21122 89
imp 679 21123
imp 21124 89
imp 834 21125
imp 827 21126
imp 21118 21127
all 21128
all 21129
all 21130
all 21131
all 21132
spec 843 255 4982
spec 21133 142 21134
spec 21107 127 21135
spec 21081 17 21136
spec 21042 1296 21137
spec 21018 5 21138
spec 20991 1 21139
mp 20981 21140 4982
mp 17928 21141 4982
mp 322 21142 4982
mp 20691 20980 21143
mp 20891 20945 21144
intro 21145
= 25 777
imp 21147 89
all 21148
imp 21149 89
imp 2233 9498
imp 136 21151
spec 225 5 4982
spec 21152 680 21153
spec 9669 680 9670
mp 17928 21155 4982
mp 21150 21154 21156
mp 20876 21157 4982
mp 1180 21146 21158
mp 3851 4982 21159
intro 21160
* 6 17
s 21162
+ 21163 1
* 11806 142
s 21165
= 21164 21166
imp 21167 89
all 21168
imp 21169 89
* 1 21166
+ 21171 21162
= 255 21172
imp 21173 89
all 21174
imp 21175 89
imp 21176 89
imp 21170 21177
imp 21178 89
subst 2025 5 680 4982 6752
+ 8144 1
* 15189 142
s 21182
= 21181 21183
imp 21184 89
all 21185
imp 21186 89
* 1 21183
+ 21188 8143
= 255 21189
imp 21190 89
all 21191
imp 21192 89
imp 21193 89
imp 21187 21194
imp 21195 89
* 3234 127
s 21197
= 7 21198
imp 21199 89
all 21200
imp 21201 89
* 1 21198
+ 21203 5
= 142 21204
imp 21205 89
all 21206
imp 21207 89
imp 21208 89
imp 21202 21209
imp 21210 89
= 6088 21198
imp 21212 89
all 21213
imp 21214 89
+ 21203 680
= 142 21216
imp 21217 89
all 21218
imp 21219 89
imp 21220 89
imp 21215 21221
imp 21222 89
* 4432 142
s 21224
= 5819 21225
imp 21226 89
all 21227
imp 21228 89
* 1 21225
+ 21230 777
= 255 21231
imp 21232 89
all 21233
imp 21234 89
imp 21235 89
imp 21229 21236
imp 21237 89
= 7 21225
imp 21239 89
all 21240
imp 21241 89
+ 21230 5
= 255 21243
imp 21244 89
all 21245
imp 21246 89
imp 21247 89
imp 21242 21248
imp 21249 89
= 680 1
imp 21250 21251
imp 21238 21252
* 4397 255
s 21254
= 184 21255
imp 21256 89
all 21257
imp 21258 89
* 1 21255
+ 21260 17
= 673 21261
imp 21262 89
all 21263
imp 21264 89
imp 21265 89
imp 21259 21266
imp 21267 89
= 7 21255
imp 21269 89
all 21270
imp 21271 89
+ 21260 5
= 673 21273
imp 21274 89
all 21275
imp 21276 89
imp 21277 89
imp 21272 21278
imp 21279 89
imp 21280 119
imp 21268 21281
all 21282
= 184 4902
imp 21284 89
all 21285
imp 21286 89
+ 4907 17
= 680 21288
imp 21289 89
all 21290
imp 21291 89
imp 21292 89
imp 21287 21293
imp 21294 89
imp 4915 119
imp 21295 21296
all 21297
all 21298
= 777 344
imp 21300 89
all 21301
imp 21302 89
imp 21303 89
imp 342 21304
imp 21305 89
= 777 356
imp 21307 89
all 21308
imp 21309 89
imp 21310 89
imp 355 21311
imp 21312 89
imp 21313 119
imp 21306 21314
all 21315
all 21316
all 21317
spec 369 127 4982
spec 21318 17 21319
spec 21299 680 21320
spec 21283 673 21321
spec 21253 1 21322
* 3234 255
s 21324
= 6088 21325
imp 21326 89
all 21327
imp 21328 89
* 1 21325
+ 21330 680
= 673 21331
imp 21332 89
all 21333
imp 21334 89
imp 21335 89
imp 21329 21336
imp 21337 89
= 5819 3234
imp 21339 89
all 21340
imp 21341 89
= 4433 4432
imp 21343 89
all 21344
imp 21345 89
* 4432 673
s 21347
= 7 21348
imp 21349 89
all 21350
imp 21351 89
* 1 21348
+ 21353 5
= 680 21354
imp 21355 89
all 21356
imp 21357 89
imp 21358 89
imp 21352 21359
imp 21360 89
imp 21361 21250
imp 21346 21362
spec 20934 680 4982
spec 21363 673 21364
mp 21342 21365 15630
mp 21338 21366 4982
mp 21223 21323 21367
= 184 601
imp 21369 89
all 21370
imp 21371 89
* 1 601
+ 21373 17
= 255 21374
imp 21375 89
all 21376
imp 21377 89
imp 21378 89
imp 21372 21379
imp 21380 89
subst 21381 5 680 4982 4982
mp 21211 21368 21382
subst 21196 673 1 21383 4982
subst 21179 680 5 21180 21384
mp 3851 4982 21385
intro 21386
mp 20876 21161 21387
intro 21388
dne 21389
intro 21390
intro 21391
gen 21392
gen 21393
mp 19503 4982 21394
mp 20666 21395 4982
intro 21396
mp 20669 20875 21397
intro 21398
mp 20672 20835 21399
intro 21400
mp 20833 20834 21401
intro 21402
intro 21403
mp 20695 4982 4982
intro 21405
intro 21406
mp 20697 4982 21407
intro 21408
dne 21409
mp 20695 21404 21410
intro 21411
mp 20666 4982 4982
intro 21413
intro 21414
mp 20697 4982 21415
intro 21416
dne 21417
mp 20666 21412 21418
intro 21419
mp 20698 21420 4982
mp 20799 4982 21421
intro 21422
gen 21423
mp 20700 4982 21424
intro 21425
dne 21426
mp 20769 4982 21427
intro 21428
gen 21429
mp 20703 20742 21430
intro 21431
dne 21432
intro 21433
mp 766 4982 4982
intro 21435
intro 21436
mp 3870 4982 21437
intro 21438
dne 21439
mp 766 21434 21440
intro 21441
mp 3869 4982 4982
intro 21443
intro 21444
mp 3870 4982 21445
intro 21446
dne 21447
mp 3869 21442 21448
intro 21449
mp 3871 4982 4982
intro 21451
intro 21452
mp 3873 4982 21453
intro 21454
dne 21455
mp 3871 21450 21456
intro 21457
mp 3873 4982 20413
intro 21459
dne 21460
mp 393 21458 21461
intro 21462
mp 3874 21463 4982
mp 20678 4982 21464
intro 21465
gen 21466
mp 3876 4982 21467
intro 21468
dne 21469
mp 20651 4982 21470
intro 21471
gen 21472
mp 3879 4982 21473
intro 21474
dne 21475
intro 21476
gen 21477
gen 21478
mp 3913 20624 21479
intro 21480
= 51 386
imp 21482 89
all 21483
imp 21484 89
imp 21485 89
imp 384 21486
imp 21487 89
= 51 315
imp 21489 89
all 21490
imp 21491 89
imp 21492 89
imp 313 21493
imp 21494 89
= 51 3844
imp 21496 89
all 21497
imp 21498 89
imp 21499 89
imp 3843 21500
imp 21501 89
imp 21495 21502
imp 397 21503
all 21504
all 21505
imp 21488 89
imp 21506 21507
imp 21508 89
imp 21509 89
imp 21488 21510
imp 21511 89
imp 21512 89
all 21513
imp 21514 89
spec 3864 51 4982
s 4546
= 378 21517
imp 21518 89
all 21519
imp 21520 89
* 1 21517
+ 21522 51
= 51 21523
imp 21524 89
all 21525
imp 21526 89
imp 21527 89
imp 21521 21528
imp 21529 89
* 183 51
s 21531
= 7 21532
imp 21533 89
all 21534
imp 21535 89
* 1 21532
+ 21537 5
= 51 21538
imp 21539 89
all 21540
imp 21541 89
imp 21542 89
imp 21536 21543
imp 21544 89
* 401 51
s 21546
= 3839 21547
imp 21548 89
all 21549
imp 21550 89
* 1 21547
+ 21552 3837
= 51 21553
imp 21554 89
all 21555
imp 21556 89
imp 21557 89
imp 21551 21558
imp 21559 89
imp 21545 21560
imp 397 21561
all 21562
all 21563
imp 21530 89
imp 21564 21565
imp 21566 89
imp 21567 89
imp 21530 21568
imp 21569 89
spec 21513 51 4982
= 10443 21517
spec 21519 0 4982
= 1 21517
= 21517 1
= 21517 208
refl 21517
law 21577
subst 21576 4546 51 10511 21578
subst 21575 377 10447 10463 21579
subst 21574 21517 10447 21580 21578
subst 10446 10447 21517 21581 10474
mp 21572 21573 21582
intro 21583
mp 21521 4982 21584
* 0 21517
+ 21586 51
= 51 21587
spec 21525 0 4982
= 1 21587
= 21587 1
+ 0 51
spec 3 51 4982
= 21587 10581
= 21586 1
* 0 10447
spec 49 10447 4982
= 21586 48
refl 21586
law 21599
subst 21598 21517 10447 21580 21600
subst 21595 21596 0 21597 21601
refl 21587
law 21603
subst 21594 21586 0 21602 21604
subst 21591 21592 51 21593 21605
subst 21590 21587 51 21606 21604
mp 21588 21589 21607
intro 21608
mp 21527 21585 21609
intro 21610
mp 21530 4982 21611
= 752 0
imp 21613 89
all 21614
imp 21615 89
imp 112 9498
imp 21616 21617
spec 10876 0 10877
spec 21618 5 21619
mp 397 21620 4982
mp 18371 21621 18373
mp 11504 11505 21622
intro 21623
dne 21624
intro 21625
intro 21626
gen 21627
gen 21628
mp 21564 4982 21629
mp 21530 21630 21611
intro 21631
mp 21567 21612 21632
intro 21633
mp 21570 21571 21634
intro 21635
mp 21515 21516 21636
intro 21637
mp 3866 21481 21638
intro 21639
imp 9950 476
all 21641
imp 21642 89
imp 1234 21643
imp 21644 89
spec 229 1 4982
spec 228 5 21646
mp 21642 4982 4982
intro 21648
intro 21649
mp 21644 4982 21650
intro 21651
dne 21652
spec 21641 1 21653
mp 3699 21654 4982
mp 219 21647 21655
imp 9950 136
imp 3050 658
all 21658
all 21657
imp 21659 21660
imp 21660 21659
imp 21662 89
imp 21661 21663
imp 9767 548
all 21665
imp 9992 123
all 21667
imp 21666 21668
imp 21668 21666
imp 21670 89
imp 21669 21671
imp 21672 89
imp 1387 21673
imp 3184 21674
imp 9818 592
all 21676
imp 6726 123
all 21678
imp 21677 21679
imp 21679 21677
imp 21681 89
imp 21680 21682
imp 21683 89
imp 1702 21684
imp 6498 21685
all 21686
spec 2389 673 4982
spec 21687 17 21688
spec 21675 5 21689
mp 2522 21690 4982
mp 1234 21691 4982
mp 21661 4982 4982
intro 21693
intro 21694
mp 21664 21692 21695
intro 21696
dne 21697
= 3396 7517
imp 21699 89
all 21700
imp 21701 89
+ 7522 255
= 777 21703
imp 21704 89
all 21705
imp 21706 89
imp 21707 89
imp 21702 21708
imp 21709 89
imp 7157 548
imp 441 21711
imp 7534 21712
imp 21710 21713
imp 4999 21714
= 184 6761
imp 21716 89
all 21717
imp 21718 89
+ 6766 17
= 810 21720
imp 21721 89
all 21722
imp 21723 89
imp 21724 89
imp 21719 21725
imp 21726 89
imp 7237 480
imp 441 21728
imp 6759 21729
imp 21727 21730
imp 5072 21731
all 21732
imp 3592 6791
all 21734
all 21735
all 21736
imp 21737 482
imp 4930 21738
imp 5214 21739
all 21740
all 21741
= 1511 3581
imp 21743 89
all 21744
imp 21745 89
imp 21746 89
imp 3579 21747
imp 21748 89
= 3214 3600
imp 21750 89
all 21751
imp 21752 89
imp 21753 89
imp 3598 21754
imp 21755 89
= 3214 3615
imp 21757 89
all 21758
imp 21759 89
imp 21760 89
imp 3613 21761
imp 21762 89
imp 21763 3638
imp 21756 21764
imp 3592 21765
all 21766
all 21767
all 21768
imp 21769 482
imp 12484 21770
imp 21749 21771
all 21772
all 21773
all 21774
spec 3730 673 4982
spec 21775 255 21776
spec 21742 142 21777
spec 21733 127 21778
spec 21715 1 21779
mp 4900 21780 4982
mp 7497 21781 4982
mp 5192 21782 4982
imp 2632 441
imp 9818 441
all 21785
spec 1864 680 4982
mp 4396 21787 12364
spec 21786 17 21788
spec 21784 1 21789
mp 3050 21790 4982
mp 441 21783 21791
imp 2632 9739
imp 21793 89
imp 21794 89
all 21795
imp 21796 89
imp 3382 21797
imp 2595 21798
imp 21799 89
imp 2425 21800
imp 21801 89
imp 21802 89
imp 2617 21803
imp 21804 89
imp 3308 9790
imp 21806 89
imp 21807 89
all 21808
imp 21809 89
imp 7233 21810
imp 3272 21811
imp 21812 89
imp 2822 21813
imp 21814 89
imp 21815 89
imp 3294 21816
imp 21817 89
imp 2632 7157
imp 11153 21819
imp 21818 21820
imp 7233 21821
imp 2552 1509
= 5819 1512
imp 21824 89
all 21825
imp 21826 89
imp 21827 89
imp 5818 21828
imp 21829 89
imp 21830 89
imp 17241 21831
imp 21832 89
imp 21833 89
all 21834
imp 21835 89
imp 5814 21836
imp 6599 21837
imp 21838 89
imp 21823 21839
imp 21840 89
imp 21841 89
imp 17225 21842
imp 21843 89
imp 9818 7237
imp 12135 21845
imp 21844 21846
imp 5814 21847
all 21848
= 4433 2824
imp 21850 89
all 21851
imp 21852 89
imp 21853 89
imp 4431 21854
imp 21855 89
imp 21856 89
imp 8656 21857
imp 21858 89
imp 21859 89
all 21860
imp 21861 89
imp 4396 21862
imp 6706 21863
imp 21864 89
imp 5625 21865
imp 21866 89
imp 21867 89
imp 8642 21868
imp 21869 89
imp 9870 5818
imp 555 21871
imp 21870 21872
imp 4396 21873
all 21874
all 21875
= 3396 2555
imp 21877 89
all 21878
imp 21879 89
imp 21880 89
imp 3395 21881
imp 21882 89
imp 21883 89
imp 8793 21884
imp 21885 89
imp 21886 89
all 21887
imp 21888 89
imp 540 21889
imp 8758 21890
imp 21891 89
imp 1351 21892
imp 21893 89
imp 21894 89
imp 8779 21895
imp 21896 89
imp 10110 544
imp 555 21898
imp 21897 21899
imp 540 21900
all 21901
all 21902
all 21903
spec 3483 680 4982
spec 21904 142 21905
spec 21876 17 21906
spec 21849 17 21907
spec 21822 1 21908
= 0 142
imp 21910 89
= 2 255
imp 21912 89
all 21913
imp 21914 89
spec 9522 142 9523
spec 112 142 4982
mp 21915 21916 21917
subst 206 0 142 4982 9527
mp 1509 4982 21919
intro 21920
mp 21911 21918 21921
mp 3382 21909 21922
mp 21805 21923 4982
mp 11149 21924 11189
mp 3050 21925 4982
mp 3395 21792 21926
intro 21927
gen 21928
mp 21659 21698 21929
spec 21657 1 21930
mp 3699 21931 4982
intro 21932
mp 21644 4982 13622
intro 21934
dne 21935
mp 1234 21933 21936
mp 123 4982 21937
intro 21938
= 371 1012
imp 21940 89
all 21941
imp 21942 89
imp 21943 89
imp 1948 21944
imp 21945 89
imp 21946 89
imp 3050 21947
imp 21948 89
imp 21949 89
all 21950
imp 21951 89
imp 1945 21952
imp 2511 21953
imp 21954 89
imp 1469 21955
imp 21956 89
imp 21957 89
imp 3036 21958
imp 21959 89
= 371 1100
imp 21961 89
all 21962
imp 21963 89
imp 21964 89
imp 1948 21965
imp 21966 89
imp 21967 89
imp 9767 21968
imp 21969 89
imp 21970 89
all 21971
imp 21972 89
imp 1945 21973
imp 2595 21974
imp 21975 89
imp 3130 21976
imp 21977 89
imp 21978 89
imp 9753 21979
imp 21980 89
imp 21981 206
spec 3508 673 4982
spec 21982 5 21983
imp 2632 9903
imp 21985 89
imp 21986 89
all 21987
imp 21988 89
imp 441 21989
imp 2595 21990
imp 21991 89
imp 16145 21992
imp 21993 89
imp 21994 89
imp 2617 21995
imp 21996 89
subst 21997 127 0 4982 4982
mp 21960 21984 21998
subst 2025 5 0 21999 6752
subst 219 0 5 22000 9506
mp 123 4982 22001
intro 22002
mp 1387 21939 22003
intro 22004
dne 22005
mp 123 21656 22006
intro 22007
imp 9992 219
all 22009
imp 22010 89
imp 1387 22011
imp 22012 89
imp 9780 22013
imp 5192 22014
imp 7497 22015
imp 4900 22016
imp 3184 22017
imp 6726 219
all 22019
imp 22020 89
imp 1702 22021
imp 22022 89
imp 9831 22023
imp 7534 22024
imp 7530 22025
imp 4999 22026
imp 6498 22027
all 22028
imp 10070 219
all 22030
imp 22031 89
imp 1702 22032
imp 22033 89
imp 9883 22034
imp 7557 22035
imp 3780 22036
imp 5072 22037
imp 6640 22038
all 22039
all 22040
imp 10202 219
all 22042
imp 22043 89
imp 1702 22044
imp 22045 89
imp 10131 22046
imp 7596 22047
imp 7576 22048
imp 7569 22049
imp 8713 22050
all 22051
all 22052
all 22053
imp 10336 219
all 22055
imp 22056 89
imp 1702 22057
imp 22058 89
imp 10271 22059
imp 3644 22060
imp 351 22061
imp 3588 22062
imp 10235 22063
all 22064
all 22065
all 22066
all 22067
spec 3714 673 4982
spec 22068 255 22069
spec 22054 142 22070
spec 22041 127 22071
spec 22029 17 22072
spec 22018 5 22073
mp 2522 22074 4982
mp 3746 22075 4982
mp 3761 22076 4982
mp 3801 22077 4982
mp 3822 22078 4982
mp 21645 22008 22079
intro 22080
intro 22081
intro 22082
intro 22083
intro 22084
intro 22085
gen 22086
gen 22087
gen 22088
gen 22089
gen 22090
gen 22091
gen 22092
mp 3836 21640 22093
intro 22094
= 25 142
imp 22096 89
all 22097
imp 22098 89
imp 22099 927
imp 12105 22100
imp 11153 22101
imp 132 931
imp 689 22103
imp 12135 22104
all 22105
= 128 183
imp 22107 89
all 22108
imp 22109 89
imp 22110 931
imp 12186 22111
imp 672 22112
all 22113
imp 22106 22114
all 22115
= 25 0
imp 22117 89
all 22118
imp 22119 89
imp 22120 927
imp 12225 22121
imp 12213 22122
all 22123
ind 22106
imp 136 441
imp 654 22126
spec 7808 5 7809
spec 22127 0 22128
mp 437 22129 4982
mp 22120 22130 4982
mp 1945 7805 22131
intro 22132
dne 22133
intro 22134
intro 22135
intro 22136
gen 22137
mp 22124 22125 22138
= 127 183
imp 22140 89
imp 8229 1287
imp 12941 22142
imp 12929 22143
spec 22144 1 4982
mp 12925 22145 13004
mp 12528 22146 4982
= 254 276
imp 22148 89
all 22149
imp 22150 89
imp 13169 8894
spec 464 127 4982
spec 22152 17 22153
= 143 276
imp 22155 89
all 22156
imp 22157 89
imp 8034 89
imp 22159 10699
imp 8894 22160
spec 225 127 4982
spec 22161 183 22162
mp 22158 22163 4982
mp 22141 22164 4982
mp 22151 22154 22165
mp 147 22147 22166
mp 1432 18496 22167
imp 19854 927
imp 19864 927
all 22170
spec 3718 183 4982
spec 22171 1 22172
spec 22169 5 22173
mp 19784 22174 19874
mp 480 22168 22175
mp 1685 4982 22176
intro 22177
subst 5576 127 183 4982 9292
imp 19854 3630
imp 19864 19792
all 22181
spec 3722 183 4982
spec 22182 1 22183
spec 22180 5 22184
mp 19784 22185 19874
subst 592 183 127 22179 22186
mp 1685 4982 22187
intro 22188
mp 22141 22178 22189
intro 22190
dne 22191
mp 1685 4982 22192
intro 22193
gen 22194
mp 12530 12547 22195
intro 22196
dne 22197
intro 22198
intro 22199
intro 22200
gen 22201
intro 22202
gen 22203
mp 22116 22139 22204
spec 22106 17 22205
spec 22102 5 22206
mp 11149 22207 11189
mp 351 22208 4982
mp 476 22209 4982
intro 22210
intro 22211
intro 22212
intro 22213
intro 22214
gen 22215
gen 22216
gen 22217
gen 22218
gen 22219
mp 3731 22095 22220
intro 22221
mp 931 4982 4982
intro 22223
intro 22224
mp 1708 4982 22225
intro 22226
dne 22227
intro 22228
gen 22229
gen 22230
gen 22231
mp 3723 22222 22232
intro 22233
mp 1706 4982 4982
intro 22235
intro 22236
mp 1708 4982 22237
intro 22238
dne 22239
intro 9390
mp 1705 22240 22241
intro 22242
dne 22243
intro 22244
gen 22245
gen 22246
gen 22247
mp 3719 22234 22248
intro 22249
imp 12124 476
all 22251
imp 22252 89
imp 207 22253
imp 22254 89
imp 12105 22255
imp 11153 22256
imp 12154 544
all 22258
imp 22259 89
imp 207 22260
imp 22261 89
imp 689 22262
imp 12135 22263
all 22264
imp 12186 22262
imp 672 22266
all 22267
imp 22265 22268
all 22269
imp 12225 22255
imp 12213 22271
all 22272
ind 22265
subst 3823 1 0 12505 5798
subst 544 0 1 22275 13514
intro 22276
gen 22277
mp 22252 12347 22278
intro 22279
intro 22280
intro 22281
gen 22282
mp 22273 22274 22283
imp 6726 3395
all 22285
imp 22286 89
imp 1702 22287
imp 22288 89
= 183 0
imp 22290 89
= 276 0
imp 22292 89
imp 19854 207
imp 1702 22294
imp 22293 22295
= 253 0
imp 22297 89
imp 19864 207
imp 1702 22299
imp 22298 22300
all 22301
spec 1714 183 4982
spec 22302 1 22303
spec 22296 5 22304
= 0 183
spec 7483 183 7484
mp 19879 22307 19883
refl 183
law 22309
subst 4376 183 0 4982 22310
mp 22306 22308 22311
intro 22312
mp 22291 22305 22313
imp 12904 3395
all 22315
imp 22316 89
imp 207 22317
imp 12960 7157
all 22319
imp 22320 89
imp 207 22321
imp 22322 89
imp 12941 22323
imp 12929 22324
spec 22325 1 4982
mp 12925 22326 13004
mp 12528 22327 4982
mp 22318 22328 13009
intro 22329
dne 22330
mp 207 22314 22331
mp 19784 22332 19874
mp 1702 4982 22333
imp 10070 89
all 22335
imp 13055 89
all 22337
imp 22338 89
spec 1736 810 4982
spec 22339 5 22340
= 25 673
imp 22342 89
all 22343
imp 22344 89
= 876 0
imp 22346 1415
= 64 1296
imp 22348 89
imp 10173 22349
imp 22350 89
imp 22351 89
all 22352
imp 22353 89
imp 22346 89
imp 22355 10188
imp 10182 22356
imp 22357 89
imp 22354 22358
imp 22359 89
imp 22360 89
imp 22347 22361
imp 22362 89
imp 22363 89
imp 10143 22364
imp 22365 89
imp 22366 89
all 22367
imp 22368 89
imp 22369 89
all 22370
imp 13573 89
all 22372
imp 22373 89
spec 1736 1249 4982
spec 22374 253 22375
= 128 680
imp 22377 89
all 22378
imp 22379 89
imp 10142 206
imp 22346 206
imp 770 10159
all 22383
all 22384
imp 22385 864
imp 22386 89
imp 22387 89
imp 393 22388
imp 22389 89
imp 22390 89
all 22391
imp 22392 89
imp 22393 89
all 22394
imp 22395 89
= 8 3234
imp 22397 89
all 22398
imp 22399 89
= 13861 3215
imp 22401 89
all 22402
imp 22403 89
imp 22404 89
imp 22400 22405
imp 22406 89
imp 22407 89
imp 22396 22408
imp 22409 89
imp 22410 89
all 22411
imp 22412 89
imp 20855 22413
imp 10182 22414
imp 22415 89
imp 22382 22416
imp 22417 89
imp 22418 89
imp 22381 22419
imp 22420 89
imp 22421 89
all 22422
imp 10276 206
imp 770 10293
all 22425
all 22426
imp 22427 864
imp 22428 89
imp 22429 89
imp 393 22430
imp 22431 89
imp 22432 89
all 22433
imp 22434 89
imp 22435 89
all 22436
imp 22437 89
= 752 6561
imp 22439 89
all 22440
imp 22441 89
imp 22442 89
imp 476 22443
imp 22444 89
imp 22445 89
imp 22438 22446
imp 22447 89
imp 22448 89
all 22449
imp 22450 89
imp 437 22451
imp 10316 22452
imp 22453 89
imp 1784 22454
imp 22455 89
imp 22456 89
imp 22424 22457
imp 22458 89
imp 22459 89
all 22460
imp 22461 89
spec 1978 1511 4982
spec 22462 256 22463
= 143 777
imp 22465 89
all 22466
imp 22467 89
= 128 777
imp 22469 89
all 22470
imp 22471 89
imp 15306 2586
imp 22473 89
imp 22474 89
all 22475
imp 22476 89
imp 2596 10322
imp 10316 22478
imp 22479 89
imp 22477 22480
imp 22481 89
imp 22482 89
imp 21823 22483
imp 22484 89
imp 22485 89
imp 15291 22486
imp 22487 89
imp 22488 89
all 22489
imp 22490 89
imp 17466 2634
imp 22492 89
imp 22493 89
all 22494
imp 22495 89
imp 22496 13661
imp 22497 89
imp 22498 89
imp 2822 22499
imp 22500 89
imp 22501 89
imp 17452 22502
imp 22503 89
imp 22504 89
all 22505
imp 22506 89
= 1296 0
imp 22508 1233
= 64 3234
imp 22510 89
imp 17500 22511
imp 22512 89
imp 22513 89
all 22514
imp 22515 89
imp 22508 89
imp 22517 10322
imp 10316 22518
imp 22519 89
imp 22516 22520
imp 22521 89
imp 22522 89
imp 22509 22523
imp 22524 89
imp 22525 89
imp 17486 22526
imp 22527 89
imp 22528 89
all 22529
imp 22530 89
= 19827 673
imp 22532 89
all 22533
imp 22534 89
= 1283 673
imp 22536 89
all 22537
imp 22538 89
* 3234 1
= 22540 5
imp 22541 89
all 22542
imp 22543 89
imp 1597 2901
imp 22544 22545
all 22546
imp 22547 89
imp 22539 22548
imp 22549 89
imp 22550 89
imp 22535 22551
imp 22552 89
= 1 2554
imp 2348 22554
imp 8475 22555
all 22556
imp 22557 89
imp 10182 22558
imp 22559 89
= 22540 680
imp 22561 89
all 22562
imp 22563 89
= 1554 680
imp 22565 89
all 22566
imp 22567 89
* 4432 1
= 22569 5
imp 22570 89
all 22571
imp 22572 89
imp 2901 2601
imp 22573 22574
all 22575
imp 22576 89
imp 22568 22577
imp 22578 89
imp 22579 89
imp 22564 22580
imp 22581 89
= 3234 0
imp 22583 1350
= 64 4432
imp 22585 89
imp 14549 22586
imp 22587 89
imp 22588 89
all 22589
imp 22590 89
imp 22583 89
imp 22592 13726
imp 13720 22593
imp 22594 89
imp 22591 22595
imp 22596 89
imp 22597 89
imp 22584 22598
imp 22599 89
imp 22600 89
imp 14532 22601
imp 22602 89
imp 22603 89
all 22604
imp 22605 89
imp 13679 1509
imp 3213 13697
all 22608
all 22609
imp 22610 3250
imp 22611 89
imp 22612 89
imp 393 22613
imp 22614 89
imp 22615 89
all 22616
imp 22617 89
imp 22618 89
all 22619
imp 22620 89
imp 22621 2586
imp 22622 89
imp 22623 89
all 22624
imp 22625 89
imp 22626 13907
imp 22627 89
imp 22628 89
imp 21823 22629
imp 22630 89
imp 22631 89
imp 22607 22632
imp 22633 89
imp 22634 89
all 22635
imp 22636 89
imp 3208 2523
imp 15335 3263
imp 22639 89
imp 22640 89
all 22641
imp 22642 89
imp 3273 13726
imp 13720 22644
imp 22645 89
imp 22643 22646
imp 22647 89
imp 22648 89
imp 22638 22649
imp 22650 89
imp 22651 89
imp 15320 22652
imp 22653 89
imp 22654 89
all 22655
imp 22656 89
imp 722 8894
imp 136 22658
imp 22657 22659
imp 22637 22660
imp 22606 22661
imp 22582 22662
imp 2524 22663
imp 22517 22664
imp 14299 22665
= 22569 777
imp 22667 89
all 22668
imp 22669 89
* 4397 1
= 22671 5
imp 22672 89
all 22673
imp 22674 89
imp 2601 3278
imp 22675 22676
all 22677
imp 22678 89
imp 8107 22679
imp 22680 89
imp 22681 89
imp 22670 22682
imp 22683 89
= 4432 0
imp 22685 1509
= 64 4397
imp 22687 89
imp 14589 22688
imp 22689 89
imp 22690 89
all 22691
imp 22692 89
imp 22685 89
imp 22694 13834
imp 13828 22695
imp 22696 89
imp 22693 22697
imp 22698 89
imp 22699 89
imp 22686 22700
imp 22701 89
imp 22702 89
imp 14573 22703
imp 22704 89
imp 22705 89
all 22706
imp 22707 89
imp 13787 2523
imp 8139 13805
all 22710
all 22711
imp 22712 8158
imp 22713 89
imp 22714 89
imp 393 22715
imp 22716 89
imp 22717 89
all 22718
imp 22719 89
imp 22720 89
all 22721
imp 22722 89
imp 22723 3263
imp 22724 89
imp 22725 89
all 22726
imp 22727 89
imp 22728 13926
imp 22729 89
imp 22730 89
imp 22638 22731
imp 22732 89
imp 22733 89
imp 22709 22734
imp 22735 89
imp 22736 89
all 22737
imp 22738 89
imp 13787 1233
imp 1180 13805
all 22741
all 22742
imp 22743 1367
imp 22744 89
imp 22745 89
imp 393 22746
imp 22747 89
imp 22748 89
all 22749
imp 22750 89
imp 22751 89
all 22752
imp 22753 89
imp 22754 5671
imp 22755 89
imp 22756 89
all 22757
imp 22758 89
imp 5677 13834
imp 13828 22760
imp 22761 89
imp 22759 22762
imp 22763 89
imp 22764 89
imp 5669 22765
imp 22766 89
imp 22767 89
imp 22740 22768
imp 22769 89
imp 22770 89
all 22771
imp 22772 89
imp 8894 123
imp 722 22774
imp 22773 22775
imp 22739 22776
imp 22708 22777
imp 22684 22778
imp 2596 22779
imp 22592 22780
imp 14310 22781
all 22782
= 22671 810
imp 22784 89
all 22785
imp 22786 89
* 5132 1
= 22788 5
imp 22789 89
all 22790
imp 22791 89
imp 3278 6604
imp 22792 22793
all 22794
imp 22795 89
imp 8124 22796
imp 22797 89
imp 22798 89
imp 22787 22799
imp 22800 89
= 4397 0
imp 22802 2523
= 64 5132
imp 22804 89
imp 14665 22805
imp 22806 89
imp 22807 89
all 22808
imp 22809 89
imp 22802 89
imp 22811 14044
imp 14038 22812
imp 22813 89
imp 22810 22814
imp 22815 89
imp 22816 89
imp 22803 22817
imp 22818 89
imp 22819 89
imp 14649 22820
imp 22821 89
imp 22822 89
all 22823
imp 22824 89
imp 13997 1350
imp 1292 14015
all 22827
all 22828
imp 22829 1312
imp 22830 89
imp 22831 89
imp 393 22832
imp 22833 89
imp 22834 89
all 22835
imp 22836 89
imp 22837 89
all 22838
imp 22839 89
imp 22840 5671
imp 22841 89
imp 22842 89
all 22843
imp 22844 89
imp 22845 14711
imp 22846 89
imp 22847 89
imp 8042 22848
imp 22849 89
imp 22850 89
imp 22826 22851
imp 22852 89
imp 22853 89
all 22854
imp 22855 89
imp 14703 8079
imp 22857 89
imp 22858 89
all 22859
imp 22860 89
imp 8085 14044
imp 14038 22862
imp 22863 89
imp 22861 22864
imp 22865 89
imp 22866 89
imp 9082 22867
imp 22868 89
imp 22869 89
imp 14689 22870
imp 22871 89
imp 22872 89
all 22873
imp 22874 89
imp 8894 3362
imp 22875 22876
imp 22856 22877
imp 22825 22878
imp 22801 22879
imp 3273 22880
imp 22694 22881
imp 14441 22882
all 22883
all 22884
= 59 6414
imp 22886 89
all 22887
imp 22888 89
= 1 6275
imp 2348 22890
imp 22889 22891
all 22892
imp 22893 89
imp 14038 22894
imp 22895 89
= 22788 1249
imp 22897 89
all 22898
imp 22899 89
* 7288 1
= 22901 5
imp 22902 89
all 22903
imp 22904 89
imp 6604 6711
imp 22905 22906
all 22907
imp 22908 89
imp 8246 22909
imp 22910 89
imp 22911 89
imp 22900 22912
imp 22913 89
imp 14362 1509
= 5132 0
imp 22916 1509
imp 3213 14380
all 22918
all 22919
imp 22920 3250
imp 22921 89
imp 22922 89
imp 393 22923
imp 22924 89
imp 22925 89
all 22926
imp 22927 89
imp 22928 89
all 22929
imp 22930 89
= 64 7288
imp 22932 89
imp 22931 22933
imp 22934 89
imp 22935 89
all 22936
imp 22937 89
imp 22916 89
imp 22939 14409
imp 14403 22940
imp 22941 89
imp 22938 22942
imp 22943 89
imp 22944 89
imp 22917 22945
imp 22946 89
imp 22947 89
imp 22915 22948
imp 22949 89
imp 22950 89
all 22951
imp 22952 89
imp 5122 1350
imp 14763 8079
imp 22955 89
imp 22956 89
all 22957
imp 22958 89
imp 22959 14809
imp 22960 89
imp 22961 89
imp 22954 22962
imp 22963 89
imp 22964 89
imp 14747 22965
imp 22966 89
imp 22967 89
all 22968
imp 22969 89
imp 14801 8171
imp 22971 89
imp 22972 89
all 22973
imp 22974 89
imp 8177 14409
imp 14403 22976
imp 22977 89
imp 22975 22978
imp 22979 89
imp 22980 89
imp 8318 22981
imp 22982 89
imp 22983 89
imp 14787 22984
imp 22985 89
imp 22986 89
all 22987
imp 22988 89
imp 22989 3363
imp 22970 22990
imp 22953 22991
imp 22914 22992
imp 5677 22993
imp 22811 22994
imp 22896 22995
all 22996
all 22997
all 22998
= 59 6534
imp 23000 89
all 23001
imp 23002 89
= 1 6414
imp 2348 23004
imp 23003 23005
all 23006
imp 23007 89
imp 14403 23008
imp 23009 89
= 22901 255
imp 23011 89
all 23012
imp 23013 89
= 6600 255
imp 23015 89
all 23016
imp 23017 89
* 5900 1
= 23019 5
imp 23020 89
all 23021
imp 23022 89
imp 6711 1597
imp 23023 23024
all 23025
imp 23026 89
imp 23018 23027
imp 23028 89
imp 23029 89
imp 23014 23030
imp 23031 89
imp 14448 1509
= 7288 0
imp 23034 1509
imp 3213 14466
all 23036
all 23037
imp 23038 3250
imp 23039 89
imp 23040 89
imp 393 23041
imp 23042 89
imp 23043 89
all 23044
imp 23045 89
imp 23046 89
all 23047
imp 23048 89
= 64 5900
imp 23050 89
imp 23049 23051
imp 23052 89
imp 23053 89
all 23054
imp 23055 89
imp 23034 89
imp 23057 14495
imp 14489 23058
imp 23059 89
imp 23056 23060
imp 23061 89
imp 23062 89
imp 23035 23063
imp 23064 89
imp 23065 89
imp 23033 23066
imp 23067 89
imp 23068 89
all 23069
imp 23070 89
imp 7278 1350
imp 14862 8171
imp 23073 89
imp 23074 89
all 23075
imp 23076 89
imp 23077 14908
imp 23078 89
imp 23079 89
imp 23072 23080
imp 23081 89
imp 23082 89
imp 14845 23083
imp 23084 89
imp 23085 89
all 23086
imp 23087 89
imp 14900 2634
imp 23089 89
imp 23090 89
all 23091
imp 23092 89
imp 2524 14495
imp 14489 23094
imp 23095 89
imp 23093 23096
imp 23097 89
imp 23098 89
imp 2618 23099
imp 23100 89
imp 23101 89
imp 14886 23102
imp 23103 89
imp 23104 89
all 23105
imp 23106 89
imp 23107 3363
imp 23088 23108
imp 23071 23109
imp 23032 23110
imp 8085 23111
imp 22939 23112
imp 23010 23113
all 23114
all 23115
all 23116
all 23117
= 59 13681
imp 23119 89
all 23120
imp 23121 89
= 1 6534
imp 2348 23123
imp 23122 23124
all 23125
imp 23126 89
imp 14489 23127
imp 23128 89
= 23019 255
imp 23130 89
all 23131
imp 23132 89
* 6006 1
= 23134 5
imp 23135 89
all 23136
imp 23137 89
imp 23138 3193
all 23139
imp 23140 89
imp 3192 23141
imp 23142 89
imp 23143 89
imp 23133 23144
imp 23145 89
imp 14952 1509
= 5900 0
imp 23148 1509
imp 3213 14970
all 23150
all 23151
imp 23152 3250
imp 23153 89
imp 23154 89
imp 393 23155
imp 23156 89
imp 23157 89
all 23158
imp 23159 89
imp 23160 89
all 23161
imp 23162 89
= 64 6006
imp 23164 89
imp 23163 23165
imp 23166 89
imp 23167 89
all 23168
imp 23169 89
imp 23148 89
imp 23171 14999
imp 14993 23172
imp 23173 89
imp 23170 23174
imp 23175 89
imp 23176 89
imp 23149 23177
imp 23178 89
imp 23179 89
imp 23147 23180
imp 23181 89
imp 23182 89
all 23183
imp 23184 89
imp 14984 2586
imp 23186 89
imp 23187 89
all 23188
imp 23189 89
imp 2596 14999
imp 14993 23191
imp 23192 89
imp 23190 23193
imp 23194 89
imp 23195 89
imp 2553 23196
imp 23197 89
imp 23198 89
imp 14953 23199
imp 23200 89
imp 23201 89
all 23202
imp 23203 89
imp 15047 3363
imp 23204 23205
imp 23185 23206
imp 23146 23207
imp 2524 23208
imp 23057 23209
imp 23129 23210
all 23211
all 23212
all 23213
all 23214
all 23215
= 59 13789
imp 23217 89
all 23218
imp 23219 89
= 1 13681
imp 2348 23221
imp 23220 23222
all 23223
imp 23224 89
imp 14993 23225
imp 23226 89
+ 13789 1
= 23228 51
imp 23229 89
all 23230
imp 23231 89
imp 23232 1509
v n26
* 5 23234
s 23235
+ 23236 1
= 23237 403
imp 23238 89
all 23239
imp 23240 89
+ 408 23235
= 142 23242
imp 23243 89
all 23244
imp 23245 89
imp 23246 89
imp 23241 23247
imp 23248 89
imp 322 23249
imp 3213 23250
all 23251
all 23252
imp 23253 3250
imp 23254 89
imp 23255 89
imp 393 23256
imp 23257 89
imp 23258 89
all 23259
imp 23260 89
imp 23261 89
all 23262
imp 23263 89
imp 23264 3263
imp 23265 89
imp 23266 89
all 23267
imp 23268 89
= 378 13789
imp 23270 89
all 23271
imp 23272 89
* 13789 1
= 23274 5
imp 23275 89
all 23276
imp 23277 89
imp 23278 89
imp 3273 23279
imp 23273 23280
imp 23281 89
imp 23269 23282
imp 23283 89
imp 23284 89
imp 3209 23285
imp 23286 89
imp 23287 89
imp 23233 23288
imp 23289 89
imp 23290 89
all 23291
imp 23292 89
imp 23232 1350
imp 1292 23250
all 23295
all 23296
imp 23297 1312
imp 23298 89
imp 23299 89
imp 393 23300
imp 23301 89
imp 23302 89
all 23303
imp 23304 89
imp 23305 89
all 23306
imp 23307 89
imp 23308 2586
imp 23309 89
imp 23310 89
all 23311
imp 23312 89
imp 2596 23279
imp 23273 23314
imp 23315 89
imp 23313 23316
imp 23317 89
imp 23318 89
imp 2553 23319
imp 23320 89
imp 23321 89
imp 23294 23322
imp 23323 89
imp 23324 89
all 23325
imp 23326 89
imp 23232 1233
imp 1180 23250
all 23329
all 23330
imp 23331 1367
imp 23332 89
imp 23333 89
imp 393 23334
imp 23335 89
imp 23336 89
all 23337
imp 23338 89
imp 23339 89
all 23340
imp 23341 89
imp 23342 2634
imp 23343 89
imp 23344 89
all 23345
imp 23346 89
imp 2524 23279
imp 23273 23348
imp 23349 89
imp 23347 23350
imp 23351 89
imp 23352 89
imp 2618 23353
imp 23354 89
imp 23355 89
imp 23328 23356
imp 23357 89
imp 23358 89
all 23359
imp 23360 89
imp 23361 3363
imp 23327 23362
imp 23293 23363
imp 3201 23364
imp 2524 23365
imp 2596 23366
imp 23227 23367
all 23368
all 23369
all 23370
all 23371
all 23372
all 23373
spec 3377 2823 4982
spec 23374 876 23375
spec 23216 142 23376
spec 23118 255 23377
spec 22999 5 23378
spec 22885 17 23379
spec 22783 127 23380
spec 22666 680 23381
mp 22560 23382 4982
= 0 876
spec 7483 876 7484
spec 375 673 4982
mp 20855 23385 23386
= 1 1296
refl 876
law 23389
subst 23388 876 0 4982 23390
mp 23384 23387 23391
intro 23392
mp 22355 23383 23393
imp 13711 2586
imp 23395 89
imp 23396 89
all 23397
imp 23398 89
imp 23399 13907
imp 23400 89
imp 23401 89
imp 5645 23402
imp 23403 89
imp 23404 89
imp 13680 23405
imp 23406 89
imp 23407 89
all 23408
imp 23409 89
imp 23410 4431
all 23411
imp 23412 89
imp 1553 23413
* 1296 1511
s 23415
= 3396 23416
imp 23417 89
all 23418
imp 23419 89
* 1 23416
+ 23421 255
= 2823 23422
imp 23423 89
all 23424
imp 23425 89
imp 23426 89
imp 23420 23427
imp 23428 89
= 2816 1249
imp 23430 89
all 23431
imp 23432 89
= 7 13956
imp 23434 89
all 23435
imp 23436 89
+ 13961 5
= 2554 23438
imp 23439 89
all 23440
imp 23441 89
imp 23442 89
imp 23437 23443
imp 23444 89
imp 13848 4727
all 23446
imp 23447 89
imp 207 23448
imp 23449 89
imp 23445 23450
imp 13973 23451
spec 23452 142 4982
= 5819 5
imp 23454 89
all 23455
imp 23456 89
imp 23457 9923
imp 14087 23458
= 3202 17
imp 23460 89
all 23461
imp 23462 89
imp 123 12351
imp 23463 23464
all 23465
spec 140 673 4982
spec 23466 876 23467
spec 23459 810 23468
mp 20178 23469 20184
mp 10030 23470 4982
mp 23433 23453 23471
mp 23429 23472 4982
mp 1553 4982 4982
intro 23474
intro 23475
mp 23414 23473 23476
intro 23477
dne 23478
mp 1553 23394 23479
* 13752 1511
s 23481
= 5976 23482
imp 23483 89
all 23484
imp 23485 89
* 1 23482
+ 23487 673
= 2823 23488
imp 23489 89
all 23490
imp 23491 89
imp 23492 89
imp 23486 23493
imp 23494 89
* 13860 2823
s 23496
= 7 23497
imp 23498 89
all 23499
imp 23500 89
* 1 23497
+ 23502 5
= 2554 23503
imp 23504 89
all 23505
imp 23506 89
imp 23507 89
imp 23501 23508
imp 23509 89
imp 2901 927
imp 22573 23511
all 23512
imp 23513 89
imp 1597 23514
imp 23515 89
imp 23516 89
imp 22544 23517
imp 23518 89
imp 23510 23519
imp 13969 23520
imp 14083 23521
= 4433 2823
imp 23523 89
all 23524
imp 23525 89
= 184 13979
imp 23527 89
all 23528
imp 23529 89
+ 13984 17
= 3214 23531
imp 23532 89
all 23533
imp 23534 89
imp 23535 89
imp 23530 23536
imp 23537 89
* 15189 2554
s 23539
= 7 23540
imp 23541 89
all 23542
imp 23543 89
* 1 23540
+ 23545 5
= 3214 23546
imp 23547 89
all 23548
imp 23549 89
imp 23550 89
imp 23544 23551
imp 23552 89
imp 22675 1695
all 23554
imp 23555 89
imp 927 23556
imp 23557 89
imp 23558 89
imp 22573 23559
imp 23560 89
imp 23553 23561
imp 23538 23562
imp 23526 23563
all 23564
spec 6884 673 4982
spec 23565 142 23566
spec 23522 255 23567
mp 10030 23568 4982
mp 23429 23569 4982
mp 23495 23570 4982
mp 22553 23480 23571
mp 22531 23572 4982
mp 22507 23573 4982
mp 22491 23574 4982
imp 123 722
imp 1329 23576
all 23577
spec 140 5 4982
spec 23578 1 23579
spec 138 680 23580
imp 22508 206
= 8 4432
imp 23583 89
all 23584
imp 23585 89
= 15194 6561
imp 23587 89
all 23588
imp 23589 89
imp 23590 89
imp 23586 23591
imp 23592 89
imp 23593 89
imp 22438 23594
imp 23595 89
imp 23596 89
all 23597
imp 23598 89
imp 15136 23599
imp 10316 23600
imp 23601 89
imp 23582 23602
imp 23603 89
imp 23604 89
imp 22424 23605
imp 23606 89
imp 23607 136
imp 22606 23608
imp 22685 1233
imp 22754 22688
imp 23611 89
imp 23612 89
all 23613
imp 23614 89
imp 23615 22697
imp 23616 89
imp 23617 89
imp 23610 23618
imp 23619 89
imp 23620 89
imp 22740 23621
imp 23622 89
imp 23623 89
all 23624
imp 23625 89
imp 22583 206
= 371 4432
imp 23628 89
all 23629
imp 23630 89
= 8 4397
imp 23632 89
all 23633
imp 23634 89
s 4397
+ 23636 1
= 23637 6668
imp 23638 89
all 23639
imp 23640 89
imp 23641 89
imp 23635 23642
imp 23643 89
imp 23644 89
imp 15372 23645
imp 23646 89
imp 23647 89
all 23648
imp 23649 89
imp 23631 23650
imp 13720 23651
imp 23652 89
imp 23627 23653
imp 23654 89
imp 23655 89
imp 15357 23656
imp 23657 89
imp 23658 123
imp 23626 23659
all 23660
imp 14703 2359
imp 23662 89
imp 23663 89
all 23664
imp 23665 89
imp 1387 14044
imp 14038 23667
imp 23668 89
imp 23666 23669
imp 23670 89
imp 23671 89
imp 1351 23672
imp 23673 89
imp 23674 89
imp 14689 23675
imp 23676 89
imp 23677 89
all 23678
imp 23679 89
= 254 8720
imp 23681 89
all 23682
imp 23683 89
imp 23684 89
imp 544 23685
imp 23686 89
imp 23687 89
imp 15425 23688
imp 23689 89
imp 23690 89
all 23691
imp 23692 89
imp 654 23693
imp 13828 23694
imp 23695 89
imp 3095 23696
imp 23697 89
imp 23698 89
imp 15410 23699
imp 23700 89
imp 23701 123
imp 23680 23702
all 23703
all 23704
spec 3463 2823 4982
spec 23705 876 23706
spec 23661 5 23707
spec 23609 1 23708
mp 22531 23709 4982
mp 22421 23710 4982
mp 123 23581 23711
imp 10142 3208
imp 5122 3208
= 184 2554
imp 23715 89
all 23716
imp 23717 89
imp 23718 10159
all 23719
all 23720
* 5132 5
s 23722
= 752 23723
imp 23724 89
all 23725
imp 23726 89
* 1 23723
+ 23728 127
= 17 23729
imp 23730 89
all 23731
imp 23732 89
imp 23733 89
imp 23727 23734
imp 23735 89
imp 23736 89
imp 23721 23737
imp 23738 89
imp 23739 89
imp 393 23740
imp 23741 89
imp 23742 89
all 23743
imp 23744 89
imp 23745 89
all 23746
imp 23747 89
= 5133 3215
imp 23749 89
all 23750
imp 23751 89
imp 23752 89
imp 5131 23753
imp 23754 89
imp 23755 89
imp 23748 23756
imp 23757 89
imp 23758 89
all 23759
imp 23760 89
imp 5127 23761
imp 10182 23762
imp 23763 89
imp 23714 23764
imp 23765 89
imp 23766 89
imp 23713 23767
imp 23768 89
imp 22508 1415
imp 10307 23594
imp 23771 89
imp 23772 89
all 23773
imp 23774 89
imp 15136 23775
imp 10316 23776
imp 23777 89
imp 23770 23778
imp 23779 89
imp 23780 89
imp 10277 23781
imp 23782 89
imp 7278 206
imp 22438 15277
imp 23785 89
imp 23786 89
all 23787
imp 23788 89
imp 7283 23789
imp 10316 23790
imp 23791 89
imp 23784 23792
imp 23793 89
imp 23794 89
imp 22424 23795
imp 23796 89
imp 23797 123
imp 23783 23798
imp 14083 23799
imp 22583 1415
imp 13711 23645
imp 23802 89
imp 23803 89
all 23804
imp 23805 89
imp 23631 23806
imp 13720 23807
imp 23808 89
imp 23801 23809
imp 23810 89
imp 23811 89
imp 13680 23812
imp 23813 89
imp 15385 123
imp 23814 23815
imp 23526 23816
all 23817
= 4728 127
imp 23819 89
all 23820
imp 23821 89
imp 22685 1415
= 371 4397
imp 23824 89
all 23825
imp 23826 89
= 8 5132
imp 23828 89
all 23829
imp 23830 89
s 5132
+ 23832 1
= 23833 8720
imp 23834 89
all 23835
imp 23836 89
imp 23837 89
imp 23831 23838
imp 23839 89
imp 23840 89
imp 13819 23841
imp 23842 89
imp 23843 89
all 23844
imp 23845 89
imp 23827 23846
imp 13828 23847
imp 23848 89
imp 23823 23849
imp 23850 89
imp 23851 89
imp 13788 23852
imp 23853 89
imp 23854 23702
imp 23822 23855
all 23856
all 23857
= 3396 10144
imp 23859 89
all 23860
imp 23861 89
imp 23862 89
imp 3395 23863
imp 23864 89
imp 23865 89
imp 14029 23866
imp 23867 89
imp 23868 89
all 23869
imp 23870 89
imp 540 23871
imp 14038 23872
imp 23873 89
imp 2357 23874
imp 23875 89
imp 23876 89
imp 13998 23877
imp 23878 89
imp 15490 123
imp 23879 23880
imp 147 23881
all 23882
all 23883
all 23884
spec 3565 2823 4982
spec 23885 876 23886
spec 23858 810 23887
spec 23818 1 23888
spec 23800 680 23889
mp 10030 23890 4982
mp 22421 23891 4982
mp 23769 23892 4982
mp 5818 23712 23893
mp 21150 23575 23894
mp 23412 4982 4982
intro 23896
intro 23897
mp 23414 23473 23898
intro 23899
dne 23900
spec 23411 17 23901
mp 22507 23902 4982
mp 22472 23895 23903
mp 22468 4982 23904
intro 23905
gen 23906
mp 22423 22464 23907
intro 23908
dne 23909
mp 22380 4982 23910
intro 23911
gen 23912
mp 22371 22376 23913
intro 23914
dne 23915
mp 22345 4982 23916
intro 23917
gen 23918
mp 22336 22341 23919
intro 23920
dne 23921
intro 23922
gen 23923
mp 22286 22334 23924
intro 23925
mp 22289 4982 23926
intro 23927
gen 23928
mp 12530 12547 23929
intro 23930
dne 23931
intro 23932
intro 23933
gen 23934
intro 23935
gen 23936
mp 22270 22284 23937
spec 22265 17 23938
spec 22257 5 23939
mp 11149 23940 11189
mp 351 23941 4982
intro 23942
intro 23943
intro 23944
intro 23945
intro 23946
gen 23947
gen 23948
gen 23949
gen 23950
gen 23951
gen 23952
mp 3715 22250 23953
intro 23954
imp 1348 89
imp 1279 89
all 23957
spec 17011 5 17012
= 3396 845
imp 23960 89
all 23961
imp 23962 89
imp 23963 89
imp 3395 23964
imp 23965 89
imp 23966 89
imp 1586 23967
imp 23968 89
imp 23969 89
all 23970
imp 23971 89
imp 540 23972
imp 1552 23973
imp 23974 89
imp 2357 23975
imp 23976 89
imp 23977 89
imp 1571 23978
imp 23979 89
= 5976 1012
imp 23981 89
all 23982
imp 23983 89
imp 23984 89
imp 7157 23985
imp 23986 89
imp 23987 89
imp 2892 23988
imp 23989 89
imp 23990 89
all 23991
imp 23992 89
imp 3382 23993
imp 2511 23994
imp 23995 89
imp 2425 23996
imp 23997 89
imp 23998 89
imp 2878 23999
imp 24000 89
imp 3395 147
imp 2439 24002
imp 24001 24003
imp 2511 24004
= 6088 1100
imp 24006 89
all 24007
imp 24008 89
imp 24009 89
imp 7237 24010
imp 24011 89
imp 24012 89
imp 2584 24013
imp 24014 89
imp 24015 89
all 24016
imp 24017 89
imp 7233 24018
imp 2595 24019
imp 24020 89
imp 2822 24021
imp 24022 89
imp 24023 89
imp 2551 24024
imp 24025 89
imp 7157 22099
imp 7877 24027
imp 24026 24028
imp 2595 24029
all 24030
= 5819 1250
imp 24032 89
all 24033
imp 24034 89
imp 24035 89
imp 5818 24036
imp 24037 89
imp 24038 89
imp 3342 24039
imp 24040 89
imp 24041 89
all 24042
imp 24043 89
imp 5814 24044
imp 3272 24045
imp 24046 89
imp 5541 24047
imp 24048 89
imp 24049 89
imp 3328 24050
imp 24051 89
imp 7237 555
imp 9767 24053
imp 24052 24054
imp 3272 24055
all 24056
all 24057
imp 8538 6648
imp 24059 89
imp 24060 89
all 24061
imp 24062 89
imp 540 24063
imp 6599 24064
imp 24065 89
imp 1351 24066
imp 24067 89
imp 24068 89
imp 8523 24069
imp 24070 89
imp 9818 3436
imp 24071 24072
imp 6599 24073
all 24074
all 24075
all 24076
spec 3443 255 4982
spec 24077 127 24078
spec 24058 5 24079
spec 24031 17 24080
spec 24005 1 24081
imp 1507 89
imp 13608 89
= 7 680
imp 24085 89
all 24086
imp 24087 89
imp 24084 24088
spec 251 255 4982
spec 24089 51 24090
mp 24083 24091 4982
mp 1552 24082 24092
mp 23980 24093 4982
mp 1279 24094 4982
imp 13086 123
imp 22345 24096
spec 140 1 4982
spec 139 142 24098
spec 24097 127 24099
imp 2439 7157
imp 11153 24101
imp 15852 24102
imp 7233 24103
imp 2550 1509
imp 3213 2570
all 24106
all 24107
imp 24108 3250
imp 24109 89
imp 24110 89
imp 393 24111
imp 24112 89
imp 24113 89
all 24114
imp 24115 89
imp 24116 89
all 24117
imp 24118 89
imp 24119 15866
imp 24120 89
imp 24121 89
all 24122
imp 24123 89
imp 5814 24124
imp 2595 24125
imp 24126 89
imp 21823 24127
imp 24128 89
imp 24129 89
imp 24105 24130
imp 24131 89
imp 7877 7237
imp 12135 24133
imp 24132 24134
imp 5814 24135
all 24136
= 4433 1250
imp 24138 89
all 24139
imp 24140 89
imp 24141 89
imp 4431 24142
imp 24143 89
imp 24144 89
imp 3342 24145
imp 24146 89
imp 24147 89
all 24148
imp 24149 89
imp 4396 24150
imp 3272 24151
imp 24152 89
imp 5625 24153
imp 24154 89
imp 24155 89
imp 3328 24156
imp 24157 89
imp 9767 5818
imp 555 24159
imp 24158 24160
imp 4396 24161
all 24162
all 24163
imp 9818 544
imp 555 24165
imp 24071 24166
imp 540 24167
all 24168
all 24169
all 24170
spec 3483 255 4982
spec 24171 142 24172
spec 24164 17 24173
spec 24137 17 24174
spec 24104 1 24175
mp 3382 24176 21922
mp 15826 24177 4982
mp 11149 24178 11189
mp 1279 24179 4982
mp 3395 24100 24180
mp 8229 24181 4982
mp 544 24095 24182
mp 132 4982 24183
intro 24184
gen 24185
mp 23958 23959 24186
intro 24187
dne 24188
mp 123 4982 24189
intro 24190
imp 3659 15813
imp 24192 89
imp 24193 89
all 24194
imp 24195 89
imp 3382 24196
imp 1552 24197
imp 24198 89
imp 7153 24199
imp 24200 89
imp 24201 89
imp 3645 24202
imp 24203 89
imp 24204 206
imp 1507 24205
imp 2820 206
= 752 1012
imp 24208 89
all 24209
imp 24210 89
imp 24211 89
imp 476 24212
imp 24213 89
imp 24214 89
imp 7877 24215
imp 24216 89
imp 24217 89
all 24218
imp 24219 89
imp 437 24220
imp 2511 24221
imp 24222 89
imp 1784 24223
imp 24224 89
imp 24225 89
imp 24207 24226
imp 24227 89
imp 24228 206
imp 2820 24229
all 24230
spec 3478 142 4982
spec 24231 127 24232
spec 24206 5 24233
mp 1348 24234 4982
mp 3522 24235 4982
subst 2025 5 0 24236 6752
subst 219 0 5 24237 9506
mp 123 4982 24238
intro 24239
mp 23956 24191 24240
intro 24241
dne 24242
mp 123 4982 24243
intro 24244
imp 1279 16090
imp 24246 89
imp 24247 89
all 24248
imp 24249 89
imp 1945 24250
imp 1248 24251
imp 24252 89
imp 1469 24253
imp 24254 89
imp 24255 89
imp 2316 24256
imp 24257 89
= 371 845
imp 24259 89
all 24260
imp 24261 89
imp 24262 89
imp 1948 24263
imp 24264 89
imp 24265 89
imp 3659 24266
imp 24267 89
imp 24268 89
all 24269
imp 24270 89
imp 1945 24271
imp 1552 24272
imp 24273 89
imp 3130 24274
imp 24275 89
imp 24276 89
imp 3645 24277
imp 24278 89
imp 24279 206
spec 3508 142 4982
spec 24280 5 24281
= 184 845
imp 24283 89
all 24284
imp 24285 89
imp 24286 89
imp 219 24287
imp 24288 89
imp 24289 89
imp 2439 24290
imp 24291 89
imp 24292 89
all 24293
imp 24294 89
imp 441 24295
imp 1552 24296
imp 24297 89
imp 16145 24298
imp 24299 89
imp 24300 89
imp 2424 24301
imp 24302 89
subst 24303 127 0 4982 4982
mp 24258 24282 24304
subst 2025 5 0 24305 6752
subst 219 0 5 24306 9506
mp 123 4982 24307
intro 24308
mp 1387 24245 24309
intro 24310
dne 24311
intro 24312
intro 24313
intro 24314
gen 24315
gen 24316
gen 24317
gen 24318
gen 24319
mp 3566 23955 24320
intro 24321
mp 3503 4982 4982
intro 24323
intro 24324
mp 3505 4982 24325
intro 24326
dne 24327
mp 3130 4982 4982
intro 24329
intro 24330
mp 3502 24328 24331
intro 24332
dne 24333
mp 1468 24334 9527
intro 24335
gen 24336
gen 24337
mp 3509 24322 24338
intro 24339
imp 1279 3395
imp 11044 24341
imp 15984 24342
imp 3382 24343
imp 1552 24344
imp 3659 7157
imp 12135 24346
imp 16003 24347
imp 7233 24348
imp 2511 24349
all 24350
imp 555 24133
imp 15879 24352
imp 5814 24353
imp 2595 24354
all 24355
all 24356
imp 9767 544
imp 555 24358
imp 15903 24359
imp 540 24360
imp 3272 24361
all 24362
all 24363
all 24364
spec 3473 142 4982
spec 24365 127 24366
spec 24357 17 24367
spec 24351 5 24368
spec 24345 1 24369
imp 13086 89
= 7 673
imp 24372 89
all 24373
imp 24374 89
imp 24371 24375
spec 251 142 4982
spec 24376 51 24377
mp 23956 24378 4982
mp 1248 24370 24379
mp 540 24380 4982
mp 3417 24381 4982
mp 555 24382 4982
mp 1129 24383 4982
mp 544 4982 24384
intro 24385
imp 397 1265
all 24387
all 24388
imp 24389 968
imp 24390 89
imp 24391 89
imp 393 24392
imp 24393 89
imp 24394 89
all 24395
imp 24396 89
imp 24397 89
all 24398
imp 24399 89
imp 24400 980
spec 982 142 4982
spec 24401 1 24402
imp 672 1265
all 24404
all 24405
imp 24406 18918
imp 24407 89
imp 24408 89
imp 393 24409
imp 24410 89
imp 24411 89
all 24412
imp 24413 89
imp 24414 89
all 24415
imp 24416 89
spec 1980 5 4982
spec 24206 17 24233
mp 1348 24419 4982
mp 3417 24420 4982
subst 136 17 0 24421 4982
mp 22120 24418 24422
subst 24417 5 0 24423 4982
mp 16994 24403 24424
subst 3823 1 51 24425 5798
subst 3395 51 1 24426 4982
mp 544 4982 24427
intro 24428
mp 23956 24386 24429
intro 24430
dne 24431
intro 24432
intro 24433
intro 24434
intro 24435
gen 24436
gen 24437
gen 24438
gen 24439
gen 24440
mp 3484 24340 24441
intro 24442
mp 1783 4982 4982
intro 24444
intro 24445
mp 1819 4982 24446
intro 24447
dne 24448
mp 1466 24449 4982
intro 24450
intro 24451
gen 24452
gen 24453
gen 24454
mp 3479 24443 24455
intro 24456
imp 24204 24196
imp 3382 24458
imp 1552 24459
imp 24228 24220
imp 437 24461
imp 2511 24462
all 24463
spec 1825 142 4982
spec 24464 127 24465
spec 24460 17 24466
mp 1248 24467 4982
mp 540 24468 4982
mp 3417 24469 4982
spec 138 142 23580
imp 1268 1082
imp 24472 89
imp 24473 89
imp 393 24474
imp 24475 89
imp 24476 89
all 24477
imp 24478 89
imp 24479 89
all 24480
imp 24481 89
imp 2428 4213
imp 24483 89
imp 24484 89
imp 393 24485
imp 24486 89
imp 24487 89
all 24488
imp 24489 89
imp 24490 89
all 24491
imp 24492 89
imp 1541 136
imp 24493 24494
imp 11054 24495
imp 5814 24496
= 1344 673
imp 24498 89
all 24499
imp 24500 89
imp 2842 17101
imp 24502 89
imp 24503 89
imp 393 24504
imp 24505 89
imp 24506 89
all 24507
imp 24508 89
imp 24509 89
all 24510
imp 24511 89
imp 8206 123
imp 24512 24513
imp 24501 24514
imp 4396 24515
all 24516
imp 24108 16782
imp 24518 89
imp 24519 89
imp 393 24520
imp 24521 89
imp 24522 89
all 24523
imp 24524 89
imp 24525 89
all 24526
imp 24527 89
imp 2668 123
imp 24528 24529
imp 11174 24530
imp 4723 24531
all 24532
all 24533
imp 3331 1199
imp 24535 89
imp 24536 89
imp 393 24537
imp 24538 89
imp 24539 89
all 24540
imp 24541 89
imp 24542 89
all 24543
imp 24544 89
imp 6459 123
imp 24545 24546
imp 147 24547
imp 5127 24548
all 24549
all 24550
all 24551
spec 3390 255 4982
spec 24552 17 24553
spec 24534 127 24554
spec 24517 5 24555
spec 24497 1 24556
spec 10940 255 10941
mp 10938 24558 10943
mp 1552 24559 4982
mp 7233 24557 24560
mp 11044 24561 4982
mp 24482 24562 4982
mp 1378 24563 4982
mp 123 24471 24564
mp 3395 24565 4982
intro 24566
mp 3400 4982 4982
intro 24568
intro 24569
mp 3402 4982 24570
intro 24571
dne 24572
mp 3400 24567 24573
intro 24574
mp 3395 4982 4982
intro 24576
intro 24577
mp 3402 4982 24578
intro 24579
dne 24580
mp 3395 24575 24581
intro 24582
mp 3403 4982 4982
intro 24584
intro 24585
mp 3405 4982 24586
intro 24587
dne 24588
mp 3403 24583 24589
intro 24590
mp 1378 4982 4982
intro 24592
intro 24593
mp 3405 4982 24594
intro 24595
dne 24596
mp 1378 24591 24597
intro 24598
mp 3406 24599 4982
mp 12135 4982 24600
intro 24601
gen 24602
mp 3408 24470 24603
intro 24604
dne 24605
intro 24606
intro 24607
intro 24608
intro 24609
intro 24610
gen 24611
gen 24612
gen 24613
gen 24614
gen 24615
mp 3474 24457 24616
intro 24617
imp 7157 8229
imp 1541 24619
imp 15852 24620
imp 2511 24621
imp 7237 12135
imp 7877 24623
imp 24132 24624
imp 2595 24625
all 24626
imp 5818 555
imp 9767 24628
imp 24158 24629
imp 3272 24630
all 24631
all 24632
spec 24077 142 24078
spec 24633 17 24634
spec 24627 127 24635
spec 24622 1 24636
mp 1552 24637 24092
mp 15826 24638 4982
mp 1378 24639 4982
spec 1629 142 11388
spec 546 5 4982
= 1379 255
imp 24643 89
imp 1541 24644
imp 24645 89
imp 24646 89
all 24647
imp 24648 89
imp 18490 89
imp 1553 24650
imp 1552 24651
imp 24652 89
imp 24649 24653
imp 24654 89
imp 24655 89
imp 1510 24656
imp 24657 89
imp 24658 89
imp 1508 24659
imp 24660 89
= 1058 673
imp 24662 89
imp 8206 24663
imp 24664 89
imp 24665 89
all 24666
imp 24667 89
= 2861 127
imp 24669 89
all 24670
imp 24671 89
imp 24672 89
imp 2524 24673
imp 2511 24674
imp 24675 89
imp 24668 24676
imp 24677 89
imp 24678 89
imp 15990 24679
imp 24680 89
imp 24681 89
imp 8192 24682
imp 24683 89
imp 1541 24643
imp 24684 24685
imp 2552 2523
= 1379 680
imp 24688 89
imp 17815 24689
imp 24690 89
imp 24691 89
all 24692
imp 24693 89
= 2597 17
imp 24695 89
all 24696
imp 24697 89
imp 24698 89
imp 2596 24699
imp 2595 24700
imp 24701 89
imp 24694 24702
imp 24703 89
imp 24704 89
imp 24687 24705
imp 24706 89
imp 24707 89
imp 17804 24708
imp 24709 89
imp 8206 2633
imp 24710 24711
all 24712
= 1379 777
imp 24714 89
imp 3342 24715
imp 24716 89
imp 24717 89
all 24718
imp 24719 89
= 3274 17
imp 24721 89
all 24722
imp 24723 89
imp 24724 89
imp 3273 24725
imp 3272 24726
imp 24727 89
imp 24720 24728
imp 24729 89
imp 24730 89
imp 5625 24731
imp 24732 89
imp 24733 89
imp 3328 24734
imp 24735 89
imp 2668 2585
imp 24736 24737
all 24738
all 24739
imp 8538 1381
imp 24741 89
imp 24742 89
all 24743
imp 24744 89
= 6600 17
imp 24746 89
all 24747
imp 24748 89
imp 24749 89
imp 1387 24750
imp 6599 24751
imp 24752 89
imp 24745 24753
imp 24754 89
imp 24755 89
imp 1351 24756
imp 24757 89
imp 24758 89
imp 8523 24759
imp 24760 89
imp 6459 1280
imp 24761 24762
all 24763
all 24764
all 24765
spec 1409 255 4982
spec 24766 142 24767
spec 24740 127 24768
spec 24713 5 24769
spec 24686 1 24770
mp 24661 24771 4982
mp 1378 24772 4982
mp 2358 24642 24773
intro 24774
mp 548 24641 24775
mp 1553 24776 4982
mp 3395 24640 24777
mp 147 4982 24778
intro 24779
gen 24780
mp 17008 17013 24781
intro 24782
dne 24783
mp 132 4982 24784
intro 24785
imp 1378 1471
imp 24787 89
imp 24788 89
all 24789
imp 24790 89
imp 24791 18128
imp 24792 89
imp 24793 89
imp 18103 24794
imp 24795 89
imp 24796 89
imp 1349 24797
imp 24798 89
imp 1468 1350
imp 1541 1471
imp 24801 89
imp 24802 89
all 24803
imp 24804 89
imp 1481 1598
imp 1552 24806
imp 24807 89
imp 24805 24808
imp 24809 89
imp 24810 89
imp 24800 24811
imp 24812 89
imp 24813 89
imp 1508 24814
imp 24815 89
imp 24816 1350
imp 17890 1415
all 24818
spec 1496 142 4982
spec 24819 17 24820
spec 24817 1 24821
= 1379 5
imp 24823 89
imp 1541 24824
imp 24825 89
imp 24826 89
all 24827
imp 24828 89
imp 207 24650
imp 1552 24830
imp 24831 89
imp 24829 24832
imp 24833 89
imp 24834 89
imp 16267 24835
imp 24836 89
imp 24837 89
imp 1508 24838
imp 24839 89
subst 24840 127 0 4982 4982
mp 24799 24822 24841
subst 2006 17 0 24842 7614
subst 476 0 17 24843 18373
mp 132 4982 24844
intro 24845
mp 1387 24786 24846
intro 24847
dne 24848
mp 132 4982 24849
intro 24850
imp 1541 1588
imp 24852 89
imp 24853 89
all 24854
imp 24855 89
imp 24856 1601
imp 24857 89
imp 24858 89
imp 1510 24859
imp 24860 89
imp 24861 89
imp 1508 24862
imp 24863 89
imp 24864 1508
imp 4257 3036
all 24866
imp 16412 2654
all 24868
all 24869
spec 1501 142 4982
spec 24870 127 24871
spec 24867 17 24872
spec 24865 1 24873
mp 2403 24874 4982
mp 1348 24875 4982
subst 2006 17 0 24876 7614
subst 476 0 17 24877 18373
mp 132 4982 24878
intro 24879
mp 23956 24851 24880
intro 24881
dne 24882
mp 132 4982 24883
intro 24884
gen 24885
mp 2405 4982 24886
intro 24887
dne 24888
intro 24889
intro 24890
gen 24891
gen 24892
gen 24893
gen 24894
mp 3464 24618 24895
intro 24896
imp 3421 89
imp 3425 89
imp 24899 544
spec 1829 17 4982
spec 24900 5 24901
spec 7807 127 7810
imp 1279 441
imp 3659 441
all 24905
spec 1864 142 4982
spec 10940 142 10941
mp 10938 24908 10943
mp 1248 24909 4982
mp 3382 24907 24910
spec 24906 5 24911
spec 24904 1 24912
mp 1129 24913 4982
mp 441 24903 24914
mp 544 24915 4982
mp 540 16012 24916
mp 3417 24917 4982
mp 3421 24918 4982
mp 1129 24919 4982
mp 3425 15805 24920
mp 544 24921 4982
mp 10674 10675 24922
intro 24923
mp 24898 24902 24924
intro 24925
intro 24926
intro 24927
intro 24928
gen 24929
gen 24930
gen 24931
gen 24932
gen 24933
mp 3444 24897 24934
intro 24935
+ 937 1
= 24937 17
imp 24938 89
all 24939
imp 24940 89
= 5976 17199
imp 24942 89
all 24943
imp 24944 89
+ 17199 1
= 24946 5
imp 24947 89
all 24948
imp 24949 89
imp 24950 10709
imp 24945 24951
= 6088 17
imp 24953 89
all 24954
imp 24955 89
imp 123 15883
imp 24956 24957
all 24958
spec 140 253 4982
spec 24959 19248 24960
spec 24952 5 24961
mp 3400 24962 4982
imp 17928 1265
all 24964
all 24965
= 18327 17933
imp 24967 89
all 24968
imp 24969 89
+ 17938 17202
= 17 24971
imp 24972 89
all 24973
imp 24974 89
imp 24975 89
imp 24970 24976
imp 24977 89
imp 24978 89
imp 24966 24979
imp 24980 89
imp 24981 89
imp 393 24982
imp 24983 89
imp 24984 89
all 24985
imp 24986 89
imp 24987 89
all 24988
imp 24989 89
= 3396 142
imp 24991 89
all 24992
imp 24993 89
s 17242
+ 24995 1
= 24996 17603
imp 24997 89
all 24998
imp 24999 89
+ 17608 17242
= 17 25001
imp 25002 89
all 25003
imp 25004 89
imp 25005 89
imp 25000 25006
imp 25007 89
imp 25008 89
imp 17601 25009
imp 25010 89
imp 25011 89
imp 393 25012
imp 25013 89
imp 25014 89
all 25015
imp 25016 89
imp 25017 89
all 25018
imp 25019 89
imp 2439 24950
imp 25020 25021
imp 24994 25022
imp 5814 25023
= 5976 255
imp 25025 89
all 25026
imp 25027 89
= 254 17637
imp 25029 89
all 25030
imp 25031 89
+ 17642 142
= 17 25033
imp 25034 89
all 25035
imp 25036 89
imp 25037 89
imp 25032 25038
imp 25039 89
imp 25040 89
imp 17635 25041
imp 25042 89
imp 25043 89
imp 393 25044
imp 25045 89
imp 25046 89
all 25047
imp 25048 89
imp 25049 89
all 25050
imp 25051 89
imp 2853 123
imp 25052 25053
imp 25028 25054
imp 4396 25055
all 25056
= 6088 127
imp 25058 89
all 25059
imp 25060 89
= 254 17674
imp 25062 89
all 25063
imp 25064 89
+ 17679 142
= 17 25066
imp 25067 89
all 25068
imp 25069 89
imp 25070 89
imp 25065 25071
imp 25072 89
imp 25073 89
imp 17672 25074
imp 25075 89
imp 25076 89
imp 393 25077
imp 25078 89
imp 25079 89
all 25080
imp 25081 89
imp 25082 89
all 25083
imp 25084 89
imp 25085 24529
imp 25061 25086
imp 4723 25087
all 25088
all 25089
spec 24552 276 24553
spec 25090 17 25091
spec 25057 19248 25092
spec 25024 5 25093
mp 7233 25094 24560
mp 1719 25095 4982
* 127 810
s 25097
+ 25098 1
= 25099 17603
imp 25100 89
all 25101
imp 25102 89
+ 17608 25097
= 17 25104
imp 25105 89
all 25106
imp 25107 89
imp 25108 89
imp 25103 25109
imp 25110 89
imp 25111 89
imp 17601 25112
imp 25113 89
imp 25114 89
imp 393 25115
imp 25116 89
imp 25117 89
all 25118
imp 25119 89
imp 25120 89
all 25121
imp 25122 89
imp 1541 25123
imp 880 2839
all 25125
all 25126
* 127 1249
s 25128
+ 25129 1
= 25130 889
imp 25131 89
all 25132
imp 25133 89
+ 894 25128
= 17 25135
imp 25136 89
all 25137
imp 25138 89
imp 25139 89
imp 25134 25140
imp 25141 89
imp 25142 89
imp 25127 25143
imp 25144 89
imp 25145 89
imp 393 25146
imp 25147 89
imp 25148 89
all 25149
imp 25150 89
imp 25151 89
all 25152
imp 25153 89
imp 7877 25154
all 25155
spec 917 255 4982
spec 25156 127 25157
spec 25124 1 25158
mp 1378 25159 4982
mp 24990 25096 25160
mp 24482 25161 4982
mp 24941 24963 25162
intro 25163
mp 3400 25164 24573
intro 25165
mp 3395 25166 24581
intro 25167
mp 3403 25168 24589
intro 25169
mp 1378 25170 24597
intro 25171
mp 3406 25172 4982
mp 10795 4982 25173
intro 25174
gen 25175
mp 3408 24470 25176
intro 25177
dne 25178
intro 25179
intro 25180
intro 25181
intro 25182
intro 25183
gen 25184
gen 25185
gen 25186
gen 25187
gen 25188
mp 3435 24936 25189
intro 25190
imp 207 136
imp 931 25192
spec 1630 5 4982
spec 25193 1 25194
imp 1295 18696
imp 25196 89
imp 25197 89
imp 393 25198
imp 25199 89
imp 25200 89
all 25201
imp 25202 89
imp 25203 89
all 25204
imp 25205 89
imp 1378 931
imp 25206 25207
imp 8229 25208
= 1503 255
imp 25210 89
all 25211
imp 25212 89
imp 1541 927
imp 16793 25214
imp 25213 25215
all 25216
= 2816 127
imp 25218 89
all 25219
imp 25220 89
imp 8142 14267
imp 25222 89
imp 25223 89
imp 393 25224
imp 25225 89
imp 25226 89
all 25227
imp 25228 89
imp 25229 89
all 25230
imp 25231 89
imp 3050 927
imp 25232 25233
imp 25221 25234
all 25235
all 25236
imp 2621 1199
imp 25238 89
imp 25239 89
imp 393 25240
imp 25241 89
imp 25242 89
all 25243
imp 25244 89
imp 25245 89
all 25246
imp 25247 89
imp 2668 927
imp 25248 25249
imp 147 25250
all 25251
all 25252
all 25253
spec 1231 142 4982
spec 25254 127 25255
spec 25237 17 25256
spec 25217 5 25257
spec 25209 1 25258
mp 147 25259 4982
mp 1210 25260 4982
mp 1224 25261 4982
mp 927 25195 25262
imp 1378 441
mp 3382 24907 4982
spec 24906 17 25265
spec 25264 1 25266
mp 1224 25267 4982
mp 441 16343 25268
mp 7481 25269 9644
intro 25270
mp 207 25263 25271
intro 25272
intro 25273
intro 25274
intro 25275
gen 25276
gen 25277
gen 25278
gen 25279
gen 25280
mp 3391 25191 25281
intro 25282
imp 2515 480
imp 3177 25284
all 25285
imp 25286 89
imp 2536 25287
imp 25288 89
imp 25289 89
imp 2515 25290
imp 25291 89
imp 25292 89
all 25293
imp 6491 2044
all 25295
imp 25296 89
imp 480 25297
imp 25298 89
imp 25299 89
imp 3177 25300
imp 25301 89
imp 25302 89
all 25303
imp 25304 89
spec 2308 673 4982
spec 25305 255 25306
imp 12904 89
all 25308
imp 12960 89
all 25310
imp 25311 89
spec 1736 777 4982
spec 25312 1 25313
imp 9104 1415
imp 8827 9108
imp 25316 89
imp 25317 89
all 25318
imp 25319 89
imp 9114 8764
imp 8758 25321
imp 25322 89
imp 25320 25323
imp 25324 89
imp 25325 89
imp 25315 25326
imp 25327 89
imp 25328 89
imp 8813 25329
imp 25330 89
imp 25331 89
all 25332
imp 25333 89
imp 25334 89
all 25335
spec 22339 8989 22340
= 2816 673
imp 25338 89
all 25339
imp 25340 89
imp 25341 89
+ 255 142
+ 255 673
= 25343 25344
+ 1 680
= 17023 25346
= 255 680
imp 25347 25348
= 17036 13
= 673 5
imp 25350 25351
all 25352
spec 46 142 4982
spec 25353 673 25354
spec 25349 255 25355
+ 673 255
= 25357 1
+ 5 142
+ 17 255
= 25360 1
= 2816 25346
spec 15 673 4982
spec 25362 255 25363
imp 8718 2552
imp 5122 2552
imp 8265 8735
all 25367
all 25368
imp 25369 8284
imp 25370 89
imp 25371 89
imp 393 25372
imp 25373 89
imp 25374 89
all 25375
imp 25376 89
imp 25377 89
all 25378
imp 25379 89
imp 25380 8079
imp 25381 89
imp 25382 89
all 25383
imp 25384 89
imp 8085 8764
imp 8758 25386
imp 25387 89
imp 25385 25388
imp 25389 89
imp 25390 89
imp 25366 25391
imp 25392 89
imp 25393 89
imp 25365 25394
imp 25395 89
imp 25396 89
all 25397
imp 25398 89
imp 8718 3208
imp 7278 3208
imp 23718 8735
all 25402
all 25403
imp 25404 23737
imp 25405 89
imp 25406 89
imp 393 25407
imp 25408 89
imp 25409 89
all 25410
imp 25411 89
imp 25412 89
all 25413
imp 25414 89
imp 25415 8171
imp 25416 89
imp 25417 89
all 25418
imp 25419 89
imp 25420 17361
imp 25421 89
imp 25422 89
imp 25401 25423
imp 25424 89
imp 25425 89
imp 25400 25426
imp 25427 89
imp 25428 89
all 25429
imp 25430 89
= 9106 0
imp 25432 1233
* 2823 1511
= 64 25434
imp 25435 89
imp 17423 25436
imp 25437 89
imp 25438 89
all 25439
imp 25440 89
imp 25432 89
imp 25442 10188
imp 10182 25443
imp 25444 89
imp 25441 25445
imp 25446 89
imp 25447 89
imp 25433 25448
imp 25449 89
imp 25450 89
imp 17409 25451
imp 25452 89
imp 25453 89
all 25454
imp 25455 89
imp 10142 4718
imp 5890 4718
imp 15239 10159
all 25459
all 25460
imp 25461 15258
imp 25462 89
imp 25463 89
imp 393 25464
imp 25465 89
imp 25466 89
all 25467
imp 25468 89
imp 25469 89
all 25470
imp 25471 89
imp 25472 8297
imp 25473 89
imp 25474 89
all 25475
imp 25476 89
imp 8303 10188
imp 10182 25478
imp 25479 89
imp 25477 25480
imp 25481 89
imp 25482 89
imp 25458 25483
imp 25484 89
imp 25485 89
imp 25457 25486
imp 25487 89
imp 25488 89
all 25489
imp 25490 89
imp 10173 8171
imp 25492 89
imp 25493 89
all 25494
imp 25495 89
imp 8177 10188
imp 10182 25497
imp 25498 89
imp 25496 25499
imp 25500 89
imp 25501 89
imp 7279 25502
imp 25503 89
imp 25504 89
imp 10143 25505
imp 25506 89
imp 25507 89
all 25508
imp 25509 89
= 5 2816
imp 25510 25511
imp 25491 25512
imp 25456 25513
= 25434 0
imp 25515 1350
* 2554 2823
= 64 25517
imp 25518 89
imp 17466 25519
imp 25520 89
imp 25521 89
all 25522
imp 25523 89
imp 25515 89
imp 25525 10322
imp 10316 25526
imp 25527 89
imp 25524 25528
imp 25529 89
imp 25530 89
imp 25516 25531
imp 25532 89
imp 25533 89
imp 17452 25534
imp 25535 89
imp 25536 89
all 25537
imp 25538 89
imp 17500 8394
imp 25540 89
imp 25541 89
all 25542
imp 25543 89
imp 8400 10322
imp 10316 25545
imp 25546 89
imp 25544 25547
imp 25548 89
imp 25549 89
imp 8524 25550
imp 25551 89
imp 25552 89
imp 17486 25553
imp 25554 89
imp 25555 89
all 25556
imp 25557 89
imp 10307 8297
imp 25559 89
imp 25560 89
all 25561
imp 25562 89
imp 8303 10322
imp 10316 25564
imp 25565 89
imp 25563 25566
imp 25567 89
imp 25568 89
imp 5891 25569
imp 25570 89
imp 25571 89
imp 10277 25572
imp 25573 89
imp 25574 89
all 25575
imp 25576 89
imp 25577 3067
imp 25558 25578
imp 25539 25579
all 25580
= 25517 0
imp 25582 1350
* 3214 2554
= 64 25584
imp 25585 89
imp 14549 25586
imp 25587 89
imp 25588 89
all 25589
imp 25590 89
imp 25582 89
imp 25592 13726
imp 13720 25593
imp 25594 89
imp 25591 25595
imp 25596 89
imp 25597 89
imp 25583 25598
imp 25599 89
imp 25600 89
imp 14532 25601
imp 25602 89
imp 25603 89
all 25604
imp 25605 89
imp 6138 1233
imp 13899 8502
imp 25608 89
imp 25609 89
all 25610
imp 25611 89
imp 8508 13726
imp 13720 25613
imp 25614 89
imp 25612 25615
imp 25616 89
imp 25617 89
imp 25607 25618
imp 25619 89
imp 25620 89
imp 13885 25621
imp 25622 89
imp 25623 89
all 25624
imp 25625 89
imp 13711 8394
imp 25627 89
imp 25628 89
all 25629
imp 25630 89
imp 8400 13726
imp 13720 25632
imp 25633 89
imp 25631 25634
imp 25635 89
imp 25636 89
imp 5997 25637
imp 25638 89
imp 25639 89
imp 13680 25640
imp 25641 89
imp 25642 89
all 25643
imp 25644 89
imp 25645 3067
imp 25626 25646
imp 25606 25647
all 25648
all 25649
* 3214 142
= 25651 0
imp 25652 1350
* 5416 255
= 64 25654
imp 25655 89
imp 14628 25656
imp 25657 89
imp 25658 89
all 25659
imp 25660 89
imp 25652 89
imp 25662 13834
imp 13828 25663
imp 25664 89
imp 25661 25665
imp 25666 89
imp 25667 89
imp 25653 25668
imp 25669 89
imp 25670 89
imp 14613 25671
imp 25672 89
imp 25673 89
all 25674
imp 25675 89
imp 6300 1233
imp 22754 8621
imp 25678 89
imp 25679 89
all 25680
imp 25681 89
imp 8627 13834
imp 13828 25683
imp 25684 89
imp 25682 25685
imp 25686 89
imp 25687 89
imp 25677 25688
imp 25689 89
imp 25690 89
imp 22740 25691
imp 25692 89
imp 25693 89
all 25694
imp 25695 89
imp 13819 1588
imp 25697 89
imp 25698 89
all 25699
imp 25700 89
imp 1553 13834
imp 13828 25702
imp 25703 89
imp 25701 25704
imp 25705 89
imp 25706 89
imp 1572 25707
imp 25708 89
imp 25709 89
imp 13788 25710
imp 25711 89
imp 25712 89
all 25713
imp 25714 89
imp 25715 3067
imp 25696 25716
imp 25676 25717
all 25718
all 25719
all 25720
imp 207 25721
imp 8177 25722
imp 10235 25723
imp 22840 2997
imp 25725 89
imp 25726 89
all 25727
imp 25728 89
imp 2966 14044
imp 14038 25730
imp 25731 89
imp 25729 25732
imp 25733 89
imp 25734 89
imp 2995 25735
imp 25736 89
imp 25737 89
imp 22826 25738
imp 25739 89
imp 25740 89
all 25741
imp 25742 89
imp 14703 2634
imp 25744 89
imp 25745 89
all 25746
imp 25747 89
imp 2524 14044
imp 14038 25749
imp 25750 89
imp 25748 25751
imp 25752 89
imp 25753 89
imp 2618 25754
imp 25755 89
imp 25756 89
imp 14689 25757
imp 25758 89
imp 25759 89
all 25760
imp 25761 89
imp 14029 1588
imp 25763 89
imp 25764 89
all 25765
imp 25766 89
imp 1553 14044
imp 14038 25768
imp 25769 89
imp 25767 25770
imp 25771 89
imp 25772 89
imp 1572 25773
imp 25774 89
imp 25775 89
imp 13998 25776
imp 25777 89
imp 25778 89
all 25779
imp 25780 89
imp 25781 3067
imp 25762 25782
imp 25743 25783
all 25784
all 25785
all 25786
imp 207 25787
imp 1702 25788
imp 22560 25789
all 25790
spec 3078 1249 4982
spec 25791 810 25792
spec 25724 777 25793
mp 8713 25794 4982
mp 8085 25795 4982
mp 5677 25796 4982
spec 25650 1 25797
spec 25581 673 25798
spec 25514 255 25799
mp 25334 25800 4982
mp 25431 25801 4982
mp 25399 25802 4982
imp 8718 2523
imp 4718 2523
imp 8139 8735
all 25806
all 25807
imp 25808 8158
imp 25809 89
imp 25810 89
imp 393 25811
imp 25812 89
imp 25813 89
all 25814
imp 25815 89
imp 25816 89
all 25817
imp 25818 89
imp 25819 5671
imp 25820 89
imp 25821 89
all 25822
imp 25823 89
imp 5677 8764
imp 8758 25825
imp 25826 89
imp 25824 25827
imp 25828 89
imp 25829 89
imp 25805 25830
imp 25831 89
imp 25832 89
imp 25804 25833
imp 25834 89
imp 25835 89
all 25836
imp 25837 89
imp 17226 1415
imp 8827 17244
imp 25840 89
imp 25841 89
all 25842
imp 25843 89
imp 17250 8764
imp 8758 25845
imp 25846 89
imp 25844 25847
imp 25848 89
imp 25849 89
imp 25839 25850
imp 25851 89
imp 25852 89
imp 8813 25853
imp 25854 89
imp 25855 89
all 25856
imp 25857 89
imp 17270 1233
imp 17423 17288
imp 25860 89
imp 25861 89
all 25862
imp 25863 89
imp 17294 10188
imp 10182 25865
imp 25866 89
imp 25864 25867
imp 25868 89
imp 25869 89
imp 25859 25870
imp 25871 89
imp 25872 89
imp 17409 25873
imp 25874 89
imp 25875 89
all 25876
imp 25877 89
imp 17389 1588
imp 25879 89
imp 25880 89
all 25881
imp 25882 89
imp 25883 13523
imp 25884 89
imp 25885 89
imp 1510 25886
imp 25887 89
imp 25888 89
imp 17378 25889
imp 25890 89
imp 25891 89
all 25892
imp 25893 89
imp 10173 8079
imp 25895 89
imp 25896 89
all 25897
imp 25898 89
imp 8085 10188
imp 10182 25900
imp 25901 89
imp 25899 25902
imp 25903 89
imp 25904 89
imp 5123 25905
imp 25906 89
imp 25907 89
imp 10143 25908
imp 25909 89
imp 25910 89
all 25911
imp 25912 89
= 5 25
imp 25913 25914
imp 25894 25915
imp 25878 25916
imp 17466 17333
imp 25918 89
imp 25919 89
all 25920
imp 25921 89
imp 17339 10322
imp 10316 25923
imp 25924 89
imp 25922 25925
imp 25926 89
imp 25927 89
imp 17330 25928
imp 25929 89
imp 25930 89
imp 17452 25931
imp 25932 89
imp 25933 89
all 25934
imp 25935 89
imp 10307 8171
imp 25937 89
imp 25938 89
all 25939
imp 25940 89
imp 8177 10322
imp 10316 25942
imp 25943 89
imp 25941 25944
imp 25945 89
imp 25946 89
imp 7279 25947
imp 25948 89
imp 25949 89
imp 10277 25950
imp 25951 89
imp 25952 89
all 25953
imp 25954 89
imp 25955 3067
imp 17516 25956
imp 25936 25957
all 25958
= 17331 0
imp 25960 1350
* 680 2823
= 64 25962
imp 25963 89
imp 14549 25964
imp 25965 89
imp 25966 89
all 25967
imp 25968 89
imp 25960 89
imp 25970 13726
imp 13720 25971
imp 25972 89
imp 25969 25973
imp 25974 89
imp 25975 89
imp 25961 25976
imp 25977 89
imp 25978 89
imp 14532 25979
imp 25980 89
imp 25981 89
all 25982
imp 25983 89
imp 13711 8297
imp 25985 89
imp 25986 89
all 25987
imp 25988 89
imp 8303 13726
imp 13720 25990
imp 25991 89
imp 25989 25992
imp 25993 89
imp 25994 89
imp 5891 25995
imp 25996 89
imp 25997 89
imp 13680 25998
imp 25999 89
imp 26000 89
all 26001
imp 26002 89
imp 26003 3067
imp 13918 26004
imp 25984 26005
all 26006
all 26007
* 680 142
= 26009 0
imp 26010 1350
* 777 255
= 64 26012
imp 26013 89
imp 14628 26014
imp 26015 89
imp 26016 89
all 26017
imp 26018 89
imp 26010 89
imp 26020 13834
imp 13828 26021
imp 26022 89
imp 26019 26023
imp 26024 89
imp 26025 89
imp 26011 26026
imp 26027 89
imp 26028 89
imp 14613 26029
imp 26030 89
imp 26031 89
all 26032
imp 26033 89
imp 22754 3263
imp 26035 89
imp 26036 89
all 26037
imp 26038 89
imp 26039 13926
imp 26040 89
imp 26041 89
imp 5625 26042
imp 26043 89
imp 26044 89
imp 22740 26045
imp 26046 89
imp 26047 89
all 26048
imp 26049 89
imp 26050 25716
imp 26034 26051
all 26052
all 26053
all 26054
imp 207 26055
imp 1387 26056
imp 10235 26057
spec 25791 17 25792
spec 26058 680 26059
mp 8713 26060 4982
mp 1234 26061 4982
mp 3273 26062 4982
spec 26008 1 26063
spec 25959 5 26064
spec 25917 142 26065
imp 17423 9263
imp 26067 89
imp 26068 89
all 26069
imp 26070 89
imp 1702 10188
imp 10182 26072
imp 26073 89
imp 26071 26074
imp 26075 89
imp 26076 89
imp 12413 26077
imp 26078 89
imp 26079 89
imp 17409 26080
imp 26081 89
imp 26082 89
all 26083
imp 26084 89
= 1 17202
= 6600 777
imp 26087 89
all 26088
imp 26089 89
imp 6604 3278
imp 6711 26091
all 26092
imp 26093 89
imp 7804 26094
imp 26095 89
imp 26096 89
imp 26090 26097
imp 26098 89
= 450 1249
imp 26100 89
all 26101
imp 26102 89
= 450 810
imp 26104 89
all 26105
imp 26106 89
imp 6491 658
imp 6633 26108
all 26109
imp 26110 89
imp 26107 26111
imp 26112 89
imp 26113 89
imp 26103 26114
imp 26115 89
= 1428 1511
imp 26117 89
all 26118
imp 26119 89
= 1428 1249
imp 26121 89
all 26122
imp 26123 89
imp 6633 548
imp 8250 26125
all 26126
imp 26127 89
imp 26124 26128
imp 26129 89
imp 26130 89
imp 26120 26131
imp 26132 89
imp 6711 927
imp 8763 26134
all 26135
imp 26136 89
imp 6604 26137
imp 26138 89
imp 26139 89
imp 6711 26140
imp 26141 89
= 450 9059
imp 26142 26143
imp 26133 26144
= 70 2823
imp 26146 89
all 26147
imp 26148 89
= 70 1511
imp 26150 89
all 26151
imp 26152 89
imp 8250 592
imp 8382 26154
all 26155
imp 26156 89
imp 26153 26157
imp 26158 89
imp 26159 89
imp 26149 26160
imp 26161 89
imp 8763 927
imp 10187 26163
all 26164
imp 26165 89
imp 6711 26166
imp 26167 89
imp 26168 89
imp 8763 26169
imp 26170 89
= 59 9106
imp 26171 26172
imp 26162 26173
all 26174
= 70 2554
imp 26176 89
all 26177
imp 26178 89
imp 8475 2494
all 26180
imp 26181 89
imp 2493 26182
imp 26183 89
imp 26184 89
imp 26179 26185
imp 26186 89
imp 10321 3080
all 26188
imp 26189 89
imp 931 26190
imp 26191 89
imp 26192 89
imp 10187 26193
imp 26194 89
* 2823 17
= 59 26196
imp 26195 26197
imp 26187 26198
all 26199
all 26200
spec 3172 810 4982
spec 26201 777 26202
spec 26175 17 26203
spec 26145 680 26204
mp 26116 26205 4982
mp 26099 26206 4982
refl 17199
law 26208
subst 26086 17199 9014 26207 26209
subst 26085 9014 17199 26210 4982
mp 25858 26066 26211
mp 16658 26212 4982
mp 25838 26213 4982
subst 3823 1 25359 26214 5798
subst 25361 1 25357 25803 26215
subst 25361 25357 25344 25364 26216
= 25357 17023
= 1503 680
imp 26219 89
all 26220
imp 26221 89
imp 6633 658
imp 6491 26223
all 26224
imp 26225 89
imp 26103 26226
imp 26227 89
imp 26228 89
imp 26107 26229
imp 26230 89
imp 8250 548
imp 6633 26232
all 26233
imp 26234 89
imp 26120 26235
imp 26236 89
imp 26237 89
imp 26124 26238
imp 26239 89
imp 23748 8171
imp 26241 89
imp 26242 89
all 26243
imp 26244 89
imp 26245 25499
imp 26246 89
imp 26247 89
imp 25401 26248
imp 26249 89
imp 26250 89
imp 23713 26251
imp 26252 89
imp 26253 89
all 26254
imp 26255 89
= 2816 777
imp 26257 89
all 26258
imp 26259 89
imp 26260 3567
imp 13534 26261
imp 25491 26262
imp 26256 26263
imp 26240 26264
imp 1387 26265
imp 8177 26266
imp 8085 26267
imp 10235 26268
= 1283 1511
imp 26270 89
all 26271
imp 26272 89
= 1283 2823
imp 26274 89
all 26275
imp 26276 89
imp 8382 2416
imp 8250 26278
all 26279
imp 26280 89
imp 26277 26281
imp 26282 89
imp 26283 89
imp 26273 26284
imp 26285 89
imp 15269 8297
imp 26287 89
imp 26288 89
all 26289
imp 26290 89
imp 26291 25566
imp 26292 89
imp 26293 89
imp 25458 26294
imp 26295 89
imp 26296 89
imp 15234 26297
imp 26298 89
imp 26299 89
all 26300
imp 26301 89
= 2546 17
imp 26303 89
all 26304
imp 26305 89
imp 26306 2516
imp 13672 26307
imp 25558 26308
imp 26302 26309
imp 26286 26310
imp 1553 26311
imp 8303 26312
imp 8177 26313
imp 22560 26314
all 26315
= 1554 2823
imp 26317 89
all 26318
imp 26319 89
= 1554 2554
imp 26321 89
all 26322
imp 26323 89
imp 8475 2536
imp 8382 26325
all 26326
imp 26327 89
imp 26324 26328
imp 26329 89
imp 26330 89
imp 26320 26331
imp 26332 89
imp 14549 8394
imp 26334 89
imp 26335 89
all 26336
imp 26337 89
imp 26338 25634
imp 26339 89
imp 26340 89
imp 8392 26341
imp 26342 89
imp 26343 89
imp 14532 26344
imp 26345 89
imp 26346 89
all 26347
imp 26348 89
imp 23410 2688
imp 25626 26350
imp 26349 26351
imp 26333 26352
imp 2524 26353
imp 8400 26354
imp 8303 26355
imp 14299 26356
all 26357
all 26358
imp 8595 548
imp 8475 26360
all 26361
imp 26362 89
imp 8591 26363
imp 26364 89
imp 26365 89
imp 8467 26366
imp 26367 89
imp 14628 8502
imp 26369 89
imp 26370 89
all 26371
imp 26372 89
imp 8508 13834
imp 13828 26374
imp 26375 89
imp 26373 26376
imp 26377 89
imp 26378 89
imp 8486 26379
imp 26380 89
imp 26381 89
imp 14613 26382
imp 26383 89
imp 26384 89
all 26385
imp 26386 89
imp 25715 2688
imp 25696 26388
imp 26387 26389
imp 26368 26390
imp 1387 26391
imp 8508 26392
imp 8400 26393
imp 14310 26394
all 26395
all 26396
all 26397
imp 22840 8621
imp 26399 89
imp 26400 89
all 26401
imp 26402 89
imp 8627 14044
imp 14038 26404
imp 26405 89
imp 26403 26406
imp 26407 89
imp 26408 89
imp 8605 26409
imp 26410 89
imp 26411 89
imp 22826 26412
imp 26413 89
imp 26414 89
all 26415
imp 26416 89
imp 25781 2688
imp 25762 26418
imp 26417 26419
imp 8603 26420
imp 1387 26421
imp 1553 26422
imp 8508 26423
imp 14441 26424
all 26425
all 26426
all 26427
all 26428
imp 14763 2586
imp 26430 89
imp 26431 89
all 26432
imp 26433 89
imp 2596 14409
imp 14403 26435
imp 26436 89
imp 26434 26437
imp 26438 89
imp 26439 89
imp 2553 26440
imp 26441 89
imp 26442 89
imp 14747 26443
imp 26444 89
imp 26445 89
all 26446
imp 26447 89
imp 14801 2634
imp 26449 89
imp 26450 89
all 26451
imp 26452 89
imp 2524 14409
imp 14403 26454
imp 26455 89
imp 26453 26456
imp 26457 89
imp 26458 89
imp 2618 26459
imp 26460 89
imp 26461 89
imp 14787 26462
imp 26463 89
imp 26464 89
all 26465
imp 26466 89
imp 14394 1588
imp 26468 89
imp 26469 89
all 26470
imp 26471 89
imp 1553 14409
imp 14403 26473
imp 26474 89
imp 26472 26475
imp 26476 89
imp 26477 89
imp 1572 26478
imp 26479 89
imp 26480 89
imp 14363 26481
imp 26482 89
imp 26483 89
all 26484
imp 26485 89
imp 26486 2688
imp 26467 26487
imp 26448 26488
imp 2545 26489
imp 1387 26490
imp 1553 26491
imp 2524 26492
imp 22896 26493
all 26494
all 26495
all 26496
all 26497
all 26498
spec 2702 1249 4982
spec 26499 777 26500
spec 26429 810 26501
spec 26398 17 26502
spec 26359 255 26503
spec 26316 673 26504
spec 26269 5 26505
mp 8713 26506 4982
mp 5677 26507 4982
mp 8085 26508 4982
mp 1234 26509 4982
imp 6633 480
imp 8250 26511
all 26512
imp 26513 89
imp 6491 26514
imp 26515 89
imp 26516 89
imp 6633 26517
imp 26518 89
imp 8250 480
imp 6633 26520
all 26521
imp 26522 89
imp 6633 26523
imp 26524 89
imp 26525 89
imp 6491 26526
imp 26527 89
imp 26519 26528
imp 8382 2044
all 26530
imp 26531 89
imp 480 26532
imp 26533 89
imp 26534 89
imp 8250 26535
imp 26536 89
imp 8382 480
imp 592 26538
all 26539
imp 26540 89
imp 8250 26541
imp 26542 89
imp 26543 89
imp 480 26544
imp 26545 89
imp 26537 26546
all 26547
spec 2064 810 4982
spec 26548 777 26549
spec 26529 17 26550
mp 26116 26551 4982
mp 26231 26510 26552
mp 25399 26553 4982
mp 25431 26554 4982
mp 16658 26555 4982
= 5976 680
imp 26557 89
all 26558
imp 26559 89
imp 15883 13608
imp 20178 26561
imp 123 9923
imp 26306 26563
all 26564
spec 140 255 4982
spec 26565 256 26566
spec 26562 673 26567
spec 117 255 4982
mp 13598 26568 26569
spec 9925 255 9926
mp 25342 26571 4982
mp 26560 26570 26572
mp 26222 26556 26573
subst 2025 5 255 26574 6752
refl 25343
law 26576
subst 26218 255 5 26575 26577
subst 25358 25359 25344 26217 26578
mp 25345 25356 26579
refl 142
law 26581
subst 2417 142 673 26580 26582
subst 3395 673 142 26583 4982
mp 8229 4982 26584
intro 26585
= 1141 25357
= 17023 17036
= 255 673
imp 26588 26589
spec 25353 255 25354
spec 26590 673 26591
= 18944 1
= 18944 17023
= 2546 680
imp 26595 89
all 26596
imp 26597 89
imp 26598 2516
imp 13534 26599
imp 26256 26600
imp 25491 26601
imp 26133 26602
imp 1387 26603
imp 8085 26604
imp 8177 26605
imp 10235 26606
imp 8250 2416
imp 8382 26608
all 26609
imp 26610 89
imp 26273 26611
imp 26612 89
imp 26613 89
imp 26277 26614
imp 26615 89
imp 10276 5122
imp 5996 5122
= 184 5416
imp 26619 89
all 26620
imp 26621 89
imp 26622 10293
all 26623
all 26624
* 5900 5
s 26626
= 752 26627
imp 26628 89
all 26629
imp 26630 89
* 1 26627
+ 26632 127
= 17 26633
imp 26634 89
all 26635
imp 26636 89
imp 26637 89
imp 26631 26638
imp 26639 89
imp 26640 89
imp 26625 26641
imp 26642 89
imp 26643 89
imp 393 26644
imp 26645 89
imp 26646 89
all 26647
imp 26648 89
imp 26649 89
all 26650
imp 26651 89
imp 26652 8394
imp 26653 89
imp 26654 89
all 26655
imp 26656 89
imp 26657 25547
imp 26658 89
imp 26659 89
imp 26618 26660
imp 26661 89
imp 26662 89
imp 26617 26663
imp 26664 89
imp 26665 89
all 26666
imp 26667 89
imp 17500 8297
imp 26669 89
imp 26670 89
all 26671
imp 26672 89
imp 26673 25566
imp 26674 89
imp 26675 89
imp 8415 26676
imp 26677 89
imp 26678 89
imp 17486 26679
imp 26680 89
imp 26681 89
all 26682
imp 26683 89
imp 23463 3178
imp 13672 26685
imp 26684 26686
imp 26668 26687
imp 26616 26688
imp 1553 26689
imp 8177 26690
imp 8303 26691
imp 22560 26692
all 26693
imp 8382 2536
imp 8475 26695
all 26696
imp 26697 89
imp 26320 26698
imp 26699 89
imp 26700 89
imp 26324 26701
imp 26702 89
imp 14549 8502
imp 26704 89
imp 26705 89
all 26706
imp 26707 89
imp 26708 25615
imp 26709 89
imp 26710 89
imp 8486 26711
imp 26712 89
imp 26713 89
imp 14532 26714
imp 26715 89
imp 26716 89
all 26717
imp 26718 89
imp 13899 8394
imp 26720 89
imp 26721 89
all 26722
imp 26723 89
imp 26724 25634
imp 26725 89
imp 26726 89
imp 8524 26727
imp 26728 89
imp 26729 89
imp 13885 26730
imp 26731 89
imp 26732 89
all 26733
imp 26734 89
imp 26735 26350
imp 26719 26736
imp 26703 26737
imp 2524 26738
imp 8303 26739
imp 8400 26740
imp 14299 26741
all 26742
all 26743
imp 8475 548
imp 8595 26745
all 26746
imp 26747 89
imp 8467 26748
imp 26749 89
imp 26750 89
imp 8591 26751
imp 26752 89
imp 14628 8621
imp 26754 89
imp 26755 89
all 26756
imp 26757 89
imp 26758 25685
imp 26759 89
imp 26760 89
imp 8605 26761
imp 26762 89
imp 26763 89
imp 14613 26764
imp 26765 89
imp 26766 89
all 26767
imp 26768 89
imp 22754 8502
imp 26770 89
imp 26771 89
all 26772
imp 26773 89
imp 26774 26376
imp 26775 89
imp 26776 89
imp 25607 26777
imp 26778 89
imp 26779 89
imp 22740 26780
imp 26781 89
imp 26782 89
all 26783
imp 26784 89
imp 26785 26388
imp 26769 26786
imp 26753 26787
imp 1387 26788
imp 8400 26789
imp 8508 26790
imp 14310 26791
all 26792
all 26793
all 26794
= 1428 5416
imp 26796 89
all 26797
imp 26798 89
imp 14303 2537
all 26800
imp 26801 89
imp 2532 26802
imp 26803 89
imp 26804 89
imp 26799 26805
imp 26806 89
= 5416 0
imp 26808 1350
= 64 5468
imp 26810 89
imp 22840 26811
imp 26812 89
imp 26813 89
all 26814
imp 26815 89
imp 26808 89
imp 26817 14044
imp 14038 26818
imp 26819 89
imp 26816 26820
imp 26821 89
imp 26822 89
imp 26809 26823
imp 26824 89
imp 26825 89
imp 22826 26826
imp 26827 89
imp 26828 89
all 26829
imp 26830 89
imp 26831 26419
imp 26807 26832
imp 1387 26833
imp 1553 26834
imp 8627 26835
imp 14441 26836
all 26837
all 26838
all 26839
all 26840
spec 26499 810 26500
spec 26841 777 26842
spec 26795 17 26843
spec 26744 673 26844
spec 26694 255 26845
spec 26607 5 26846
mp 8713 26847 4982
mp 8085 26848 4982
mp 5677 26849 4982
mp 1234 26850 4982
mp 26116 26851 4982
mp 25431 26852 4982
mp 25399 26853 4982
mp 16658 26854 4982
mp 25341 26855 4982
subst 2025 5 673 26856 6752
refl 1141
law 26858
subst 26594 673 5 26857 26859
subst 26593 25359 25357 26216 26860
mp 26587 26592 26861
subst 2417 142 255 26862 26582
subst 3395 255 142 26863 4982
mp 8229 4982 26864
intro 26865
mp 25342 26586 26866
intro 26867
dne 26868
mp 8229 4982 26869
intro 26870
gen 26871
mp 25336 25337 26872
intro 26873
dne 26874
mp 147 4982 26875
intro 26876
gen 26877
mp 25309 25314 26878
intro 26879
dne 26880
intro 26881
= 48 777
imp 26883 89
all 26884
imp 26885 89
spec 1636 680 4982
imp 3177 480
imp 6491 26888
all 26889
imp 26890 89
imp 2515 26891
imp 26892 89
imp 26893 89
imp 3177 26894
imp 26895 89
imp 26896 3177
imp 6633 2044
all 26898
imp 26899 89
imp 480 26900
imp 26901 89
imp 26902 89
imp 6491 26903
imp 26904 89
imp 26905 6491
all 26906
spec 2312 680 4982
spec 26907 673 26908
spec 26897 1 26909
mp 25292 26910 4982
subst 3177 1 0 4982 26911
mp 26886 26887 26912
mp 3208 4982 26913
intro 26914
mp 207 26882 26915
mp 132 4982 26916
intro 26917
gen 26918
mp 25294 25307 26919
intro 26920
dne 26921
intro 26922
= 2958 0
= 0 2958
= 371 8986
imp 26926 89
all 26927
imp 26928 89
spec 7483 2958 7484
* 777 5
= 371 26931
imp 26932 89
all 26933
imp 26934 89
imp 441 26935
imp 4396 26936
spec 448 673 4982
spec 26937 255 26938
mp 5814 26939 17566
= 0 255
imp 26941 89
= 2 673
imp 26943 89
all 26944
imp 26945 89
spec 9522 255 9523
spec 112 255 4982
mp 26946 26947 26948
subst 206 0 255 4982 9527
mp 2523 4982 26950
intro 26951
mp 26942 26949 26952
mp 7233 26940 26953
mp 26929 26930 26954
subst 9283 2958 0 4982 9285
mp 26925 26955 26956
intro 26957
= 48 8986
imp 26959 89
all 26960
imp 26961 89
spec 1636 2958 4982
= 59 8989
imp 26964 89
all 26965
imp 26966 89
= 1554 8986
imp 26968 89
all 26969
imp 26970 89
= 2861 8986
imp 26972 89
all 26973
imp 26974 89
= 2597 673
imp 26976 89
all 26977
imp 26978 89
imp 2601 2901
imp 3278 26980
all 26981
imp 26982 89
imp 7766 26983
imp 26984 89
imp 26985 89
imp 26979 26986
imp 26987 89
imp 26988 3194
imp 3278 931
imp 6604 26990
all 26991
imp 26992 89
imp 24698 26993
imp 26994 89
imp 26995 89
imp 24724 26996
imp 26997 89
imp 2601 927
imp 3278 26999
imp 26998 27000
all 27001
imp 6711 1686
all 27003
imp 27004 89
imp 454 27005
imp 27006 89
imp 27007 89
imp 24749 27008
imp 27009 89
imp 6604 1695
imp 27010 27011
all 27012
all 27013
spec 1700 673 4982
spec 27014 255 27015
spec 27002 142 27016
spec 26989 2958 27017
mp 3201 27018 4982
= 2958 2958
spec 26973 255 4982
mp 27020 27021 9285
intro 27022
mp 26975 27019 27023
= 17041 2958
spec 26969 673 4982
* 1 680
= 2861 27027
spec 66 673 4982
spec 27028 255 27029
subst 9283 2958 17041 27030 9285
mp 27025 27026 27031
intro 27032
mp 26971 27024 27033
subst 26967 142 0 4982 27034
mp 26962 26963 27035
mp 26924 26958 27036
intro 27037
mp 1553 26923 27038
intro 27039
intro 27040
intro 27041
intro 27042
intro 27043
intro 27044
intro 27045
intro 27046
intro 27047
gen 27048
gen 27049
gen 27050
gen 27051
gen 27052
gen 27053
gen 27054
gen 27055
mp 3378 25283 27056
intro 27057
= 3096 2917
imp 27059 89
imp 2186 27060
imp 27061 89
imp 27062 89
all 27063
imp 27064 89
imp 654 27065
imp 27066 89
imp 3095 27067
imp 27068 89
imp 27069 89
all 27070
= 1992 2958
imp 27072 89
imp 599 27073
imp 27074 89
imp 27075 89
all 27076
imp 27077 89
imp 437 27078
imp 27079 89
imp 1784 27080
imp 27081 89
imp 27082 89
all 27083
imp 27084 89
spec 2211 529 4982
spec 27085 5 27086
= 69 2217
= 450 2917
imp 27089 89
all 27090
imp 27091 89
= 1428 2958
imp 27093 89
all 27094
imp 27095 89
= 2227 2958
imp 27097 89
imp 2226 27098
imp 27099 89
imp 27100 89
all 27101
imp 27102 89
imp 540 27103
imp 27104 89
imp 7008 27105
imp 27106 89
imp 27107 27089
imp 27096 27108
+ 2092 1
= 27110 17
imp 27111 89
imp 24375 27112
imp 27113 89
imp 27114 89
all 27115
imp 27116 89
imp 3382 27117
imp 27118 89
imp 7153 27119
imp 27120 89
imp 27121 1429
imp 1391 27122
all 27123
spec 3128 17 4982
spec 27124 2217 27125
spec 27109 1 27126
* 673 5
= 1428 27128
imp 27129 89
all 27130
imp 27131 89
imp 2528 27132
all 19387
spec 461 17 4982
spec 27134 142 27135
spec 27133 127 27136
mp 2721 4982 4982
intro 27138
intro 27139
mp 2733 4982 27140
intro 27141
dne 27142
mp 2721 27137 27143
mp 27092 27127 27144
mp 27069 27145 4982
= 529 450
imp 1287 927
imp 1597 27148
all 27149
imp 27150 89
imp 1432 27151
imp 27152 89
imp 27153 89
imp 1287 27154
imp 27155 89
imp 1287 931
imp 1597 27157
all 27158
imp 27159 89
imp 1685 27160
imp 27161 89
imp 27162 89
imp 1391 27163
imp 27164 89
= 1283 127
imp 27166 89
all 27167
imp 27168 89
imp 1597 1432
imp 2901 27170
all 27171
imp 27172 89
imp 27169 27173
imp 27174 89
imp 27175 89
imp 1558 27176
imp 27177 89
imp 1597 927
imp 2901 27179
all 27180
imp 27181 89
imp 1287 27182
imp 27183 89
imp 27184 89
imp 1597 27185
imp 27186 89
imp 27187 2232
imp 27178 27188
imp 2901 931
imp 2601 27190
all 27191
imp 27192 89
imp 18490 27193
imp 27194 89
imp 27195 89
imp 2865 27196
imp 27197 89
imp 2601 23511
all 27199
imp 27200 89
imp 1597 27201
imp 27202 89
imp 27203 89
imp 2901 27204
imp 27205 89
imp 27206 119
imp 27198 27207
all 27208
imp 3278 1686
all 27210
imp 27211 89
imp 454 27212
imp 27213 89
imp 27214 89
imp 24698 27215
imp 27216 89
imp 3278 3080
all 27218
imp 27219 89
imp 931 27220
imp 27221 89
imp 27222 89
imp 2601 27223
imp 27224 89
imp 27225 119
imp 27217 27226
all 27227
all 27228
spec 3093 142 4982
spec 27229 127 27230
spec 27209 5 27231
spec 27189 1 27232
mp 27165 27233 4982
imp 27107 27187
imp 2545 27235
= 70 680
imp 27237 89
all 27238
imp 27239 89
= 70 673
imp 27241 89
all 27242
imp 27243 89
imp 2536 592
imp 2515 27245
all 27246
imp 27247 89
imp 27244 27248
imp 27249 89
imp 27250 89
imp 27240 27251
imp 27252 89
= 1992 8986
imp 27254 89
imp 599 27255
imp 27256 89
imp 27257 89
all 27258
imp 27259 89
imp 437 27260
imp 27261 89
imp 1784 27262
imp 27263 89
imp 27264 27206
imp 27253 27265
all 27266
= 70 777
imp 27268 89
all 27269
imp 27270 89
imp 3177 2494
all 27272
imp 27273 89
imp 2493 27274
imp 27275 89
imp 27276 89
imp 27271 27277
imp 27278 89
* 777 127
= 1992 27280
imp 27281 89
imp 599 27282
imp 27283 89
imp 27284 89
all 27285
imp 27286 89
imp 437 27287
imp 27288 89
imp 1784 27289
imp 27290 89
imp 27291 27225
imp 27279 27292
all 27293
all 27294
spec 3166 142 4982
spec 27295 127 27296
spec 27267 17 27297
spec 27236 1 27298
mp 2734 27299 4982
mp 27069 27300 4982
mp 27156 27234 27301
refl 69
law 27303
subst 27147 5 1 27302 27304
subst 11091 70 2217 27146 27305
mp 27088 4982 27306
intro 27307
gen 27308
mp 27071 27087 27309
intro 27310
dne 27311
intro 27312
intro 27313
gen 27314
gen 27315
gen 27316
gen 27317
mp 3173 27058 27318
intro 27319
mp 2499 4982 4982
intro 27321
intro 27322
mp 2501 4982 27323
intro 27324
dne 27325
mp 2493 4982 4982
intro 27327
intro 27328
mp 2498 27326 27329
intro 27330
dne 27331
spec 1389 1 4982
= 127 208
imp 27334 89
all 27335
spec 213 17 4982
mp 1234 27337 4982
= 2092 17
* 2092 208
= 27340 235
* 11175 208
* 127 208
= 27342 27343
= 11175 127
imp 27344 27345
* 680 127
* 27347 208
= 27348 236
= 27347 5
imp 27349 27350
all 27351
spec 244 2092 4982
spec 27352 17 27353
spec 27346 1 27354
* 11175 1
= 27356 450
* 11175 142
= 27358 1
* 255 163
* 673 161
= 27361 1
= 2958 1
= 1428 19220
spec 66 127 4982
spec 27364 17 27365
= 1 2217
= 11010 2958
imp 27368 89
imp 2226 27369
imp 27370 89
imp 27371 89
all 27372
imp 27373 89
imp 540 27374
imp 27375 89
imp 1351 27376
imp 27377 89
= 1283 8986
imp 27379 89
all 27380
imp 27381 89
= 27110 8986
imp 27383 89
imp 24375 27384
imp 27385 89
imp 27386 89
all 27387
imp 27388 89
imp 3382 27389
imp 27390 89
imp 7153 27391
imp 27392 89
imp 27393 27093
imp 27382 27394
+ 27128 1
= 27396 17
imp 27397 89
imp 24088 27398
imp 27399 89
imp 27400 89
all 27401
imp 27402 89
imp 7233 27403
imp 27404 89
imp 7229 27405
imp 27406 89
imp 27407 1284
imp 18490 27408
all 27409
spec 3128 127 4982
spec 27410 2917 27411
spec 27395 17 27412
= 1283 680
imp 27414 89
all 27415
imp 27416 89
* 680 5
= 1283 27418
imp 27419 89
all 27420
imp 27421 89
imp 27417 27422
spec 19393 255 19394
spec 27423 142 27424
mp 2528 4982 4982
intro 27426
intro 27427
mp 2544 4982 27428
intro 27429
dne 27430
mp 2528 27425 27431
mp 27096 27413 27432
mp 27378 27433 4982
refl 529
law 27435
subst 27367 529 2917 27434 27436
subst 27363 529 2745 27366 27437
= 27361 1554
refl 27360
law 27440
subst 27439 163 142 4982 27441
subst 27362 2917 2745 27438 27442
* 5 884
= 1 27361
* 255 1758
* 673 2740
= 27447 1
* 5 1138
* 17 14533
= 27450 70
= 1554 17056
spec 66 255 4982
spec 27452 127 27453
refl 27449
law 27455
subst 27451 1138 884 27454 27456
* 398 127
* 17 673
* 27459 1
* 17 1554
= 27460 27461
* 163 1
* 127 59
= 27463 27464
all 27465
spec 86 5 4982
spec 27466 255 27467
spec 27462 127 27468
* 2092 127
= 27358 19220
spec 27452 5 27453
refl 27470
law 27473
subst 27471 2092 398 27472 27474
= 1 27358
* 673 70
= 27356 27477
* 27418 1
* 680 59
= 27479 27480
all 27481
spec 86 255 4982
spec 27482 5 27483
spec 27478 127 27484
subst 27476 27470 27446 27485 27474
subst 27448 27470 27458 27475 27486
subst 27448 27458 27449 27469 27487
subst 27448 27449 27444 27457 27488
spec 27364 5 27365
subst 27439 163 1758 27490 27441
subst 27362 27446 27444 27489 27491
subst 27445 27360 27444 27492 27441
* 27459 142
= 27494 1
subst 27495 27449 27444 27457 27469
subst 27359 27458 27444 27496 27475
subst 27359 27444 27360 27493 27497
subst 27359 27360 2745 27443 27498
subst 27357 127 208 4982 27499
mp 27341 27355 27500
mp 27339 4982 27501
intro 27502
gen 27503
mp 27336 27338 27504
intro 27505
dne 27506
mp 1429 27333 27507
intro 27508
mp 1391 4982 27509
intro 27510
gen 27511
mp 2492 27332 27512
intro 27513
dne 27514
mp 1432 4982 27515
mp 2489 4982 4982
intro 27517
intro 27518
mp 2501 4982 27519
intro 27520
dne 27521
spec 1683 1 4982
= 2124 17
* 2124 208
= 27525 235
* 11066 208
= 27527 27343
= 11066 127
imp 27528 27529
* 673 127
* 27531 208
= 27532 236
= 27531 5
imp 27533 27534
all 27535
spec 244 2124 4982
spec 27536 17 27537
spec 27530 1 27538
* 11066 1
= 27540 450
* 11066 142
= 27542 1
* 163 142
* 161 255
= 27545 1
= 27545 19248
refl 27544
law 27548
subst 27547 163 255 4982 27549
subst 27546 2917 2745 27438 27550
* 5 9416
= 1 27545
* 1758 142
* 2740 1
* 17 1428
= 27555 27556
spec 27466 127 27467
spec 27557 142 27558
subst 27547 163 1758 27490 27549
subst 27546 27554 27552 27559 27560
subst 27553 27544 27552 27561 27549
* 1799 127
* 2735 142
= 27564 1
* 5 2217
* 17 2917
= 27567 70
spec 19249 127 19250
refl 27566
law 27570
subst 27568 2217 9416 27569 27571
* 2735 1
* 17 1283
= 27573 27574
spec 27466 142 27467
spec 27575 127 27576
subst 27565 27566 27552 27572 27577
= 27542 19220
spec 19249 5 19250
* 2124 127
refl 27581
law 27582
subst 27579 2124 1799 27580 27583
subst 27543 27563 27552 27578 27584
subst 27543 27552 27544 27562 27585
subst 27543 27544 2745 27551 27586
subst 27541 127 208 4982 27587
mp 27526 27539 27588
mp 27524 4982 27589
intro 27590
gen 27591
mp 27336 27338 27592
intro 27593
dne 27594
mp 928 27523 27595
intro 27596
mp 1685 4982 27597
intro 27598
gen 27599
mp 2488 27522 27600
intro 27601
dne 27602
mp 931 4982 27603
= 1283 1799
imp 27605 89
all 27606
= 1283 398
imp 27608 89
all 27609
imp 27610 89
= 1283 937
imp 27612 89
all 27613
imp 27614 89
imp 2536 2416
imp 2515 27616
all 27617
imp 27618 89
imp 22539 27619
imp 27620 89
imp 27621 89
imp 27417 27622
imp 27623 89
= 59 17199
imp 27625 89
all 27626
imp 27627 89
= 59 27459
imp 27629 89
all 27630
imp 27631 89
imp 27632 2739
imp 27628 27633
imp 27624 27634
= 1554 777
imp 27636 89
all 27637
imp 27638 89
imp 2515 2536
imp 3177 27640
all 27641
imp 27642 89
imp 22568 27643
imp 27644 89
imp 27645 89
imp 27639 27646
imp 27647 89
* 17 777
= 59 27649
imp 27650 89
all 27651
imp 27652 89
imp 27628 27632
imp 27653 27654
imp 27648 27655
all 27656
= 450 777
imp 27658 89
all 27659
imp 27660 89
imp 3177 658
imp 6491 27662
all 27663
imp 27664 89
imp 27661 27665
imp 27666 89
imp 27667 89
imp 26107 27668
imp 27669 89
* 17 810
= 59 27671
imp 27672 89
all 27673
imp 27674 89
imp 27653 2749
imp 27675 27676
imp 27670 27677
all 27678
all 27679
imp 6633 2726
all 27681
imp 27682 89
imp 2725 27683
imp 27684 89
imp 27685 89
imp 26103 27686
imp 27687 89
* 17 1249
= 59 27689
imp 27690 89
all 27691
imp 27692 89
imp 27693 2750
imp 27688 27694
all 27695
all 27696
all 27697
spec 2756 255 4982
spec 27698 142 27699
spec 27680 127 27700
spec 27657 1 27701
spec 27635 142 27702
mp 2545 27703 4982
spec 27452 1 27453
= 1 27128
refl 1283
law 27707
subst 27706 1283 5 4982 27708
subst 2232 1283 19248 27705 27709
subst 1597 5 19248 27710 4982
mp 27615 27704 27711
spec 27609 1 4982
mp 27364 27713 19251
intro 27714
mp 27611 27712 27715
= 255 208
imp 27717 89
all 27718
spec 213 142 4982
mp 1553 27720 4982
= 2124 127
= 27525 27343
* 142 208
= 27527 27724
= 11066 142
imp 27725 27726
spec 27536 127 27537
spec 27727 1 27728
= 27540 1428
* 11066 673
= 27731 1
* 2917 5
* 2958 17
= 27734 1
* 8986 5
* 8989 17
= 27737 1
* 680 27128
* 680 17
* 777 27740
= 27741 1
* 680 2735
* 127 673
* 777 27744
= 27745 1
* 27740 255
* 27280 673
= 27748 17056
refl 27747
law 27750
subst 27749 27740 127 4982 27751
* 255 680
* 17 27753
= 1 27748
= 27748 1
* 17199 255
* 17202 673
= 27758 1
* 17 14550
* 127 14590
= 27761 450
* 1 777
= 2597 27763
spec 66 680 4982
spec 27764 255 27765
refl 27760
law 27767
subst 27762 14550 27753 27766 27768
* 17202 1
* 127 2597
= 27770 27771
* 2124 1
* 142 59
= 27773 27774
all 27775
spec 86 17 4982
spec 27776 680 27777
spec 27772 255 27778
subst 27759 27760 27754 27769 27779
spec 27764 17 27765
subst 27749 27740 17199 27781 27751
subst 27756 27757 27754 27780 27782
subst 27755 27747 27754 27783 27751
* 27280 1
* 777 450
= 27785 27786
* 810 5
* 27788 1
* 810 59
= 27789 27790
all 27791
spec 86 680 4982
spec 27792 17 27793
spec 27787 255 27794
subst 27755 27747 27743 27795 27751
subst 27746 27747 27757 27782 27796
subst 27746 27757 27760 27779 27797
subst 27746 27760 27754 27769 27798
subst 27746 27754 27747 27784 27799
subst 27746 27747 884 27752 27800
= 27741 2597
refl 27739
law 27803
subst 27802 27128 2735 4982 27804
subst 27742 27743 884 27801 27805
* 5 17154
= 1 27741
* 680 937
* 777 17199
= 27810 1
* 5 8986
* 17 8989
= 27813 70
spec 27764 673 27765
refl 27812
law 27816
subst 27814 8986 17154 27815 27817
* 845 673
* 27649 1
* 17 2597
= 27820 27821
spec 27466 680 27467
spec 27822 673 27823
* 27418 673
* 777 17
* 27826 680
= 27827 27027
spec 27764 5 27765
refl 27825
law 27830
subst 27828 27418 845 27829 27831
= 1 27827
* 27826 1
* 777 70
= 27834 27835
spec 27792 5 27793
spec 27836 673 27837
subst 27833 27825 27809 27838 27831
subst 27811 27825 27819 27832 27839
subst 27811 27819 27812 27824 27840
subst 27811 27812 27807 27818 27841
spec 27028 5 27029
subst 27802 27128 937 27843 27804
subst 27742 27809 27807 27842 27844
subst 27808 27739 27807 27845 27804
* 17154 5
* 680 777
* 27848 17
= 27849 1
* 673 845
* 680 27649
= 27852 1
* 937 680
* 17199 1
* 17 2861
= 27855 27856
spec 27466 673 27467
spec 27857 680 27858
* 27128 680
* 27740 777
= 27861 27763
refl 27860
law 27863
subst 27862 27128 937 27843 27864
= 1 27861
* 27740 1
* 680 70
= 27867 27868
* 26931 1
* 777 59
= 27870 27871
all 27872
spec 86 673 4982
spec 27873 5 27874
spec 27869 680 27875
subst 27866 27860 27851 27876 27864
subst 27853 27860 27854 27865 27877
subst 27853 27854 27807 27859 27878
* 673 27418
* 680 27826
= 27881 2861
refl 27880
law 27883
subst 27882 27418 845 27829 27884
* 27848 1
* 680 2597
= 27886 27887
spec 27873 680 27874
spec 27888 5 27889
subst 27850 27880 27851 27885 27890
subst 27850 27851 27807 27879 27891
= 27737 1379
refl 27736
law 27894
subst 27893 8986 17154 27815 27895
subst 27738 27847 27807 27892 27896
subst 27738 27807 27739 27846 27897
subst 27738 27739 884 27806 27898
= 27734 1379
+ 2958 1
= 27901 8989
imp 27902 89
imp 24088 27903
imp 27904 89
imp 27905 89
all 27906
imp 27907 89
imp 7233 27908
imp 27909 89
imp 15990 27910
imp 27911 89
= 1554 8989
imp 27913 89
all 27914
imp 27915 89
= 2861 9014
imp 27917 89
all 27918
imp 27919 89
+ 27418 1
= 27921 9014
imp 27922 89
imp 9895 27923
imp 27924 89
imp 27925 89
all 27926
imp 27927 89
imp 5814 27928
imp 27929 89
imp 5810 27930
imp 27931 89
imp 27932 27913
imp 27920 27933
imp 3208 206
= 7 810
imp 27936 89
all 27937
imp 27938 89
+ 26931 1
= 27940 17
imp 27941 89
imp 27939 27942
imp 27943 89
imp 27944 89
all 27945
imp 27946 89
imp 4396 27947
imp 27948 89
imp 27935 27949
imp 27950 89
imp 27951 2898
imp 24698 27952
all 27953
spec 3128 255 4982
spec 27954 8986 27955
spec 27934 142 27956
= 2861 27788
imp 27958 89
all 27959
imp 27960 89
imp 8103 27961
= 2597 69
imp 27963 89
all 27964
imp 27965 89
imp 24698 27966
all 27967
spec 461 255 4982
spec 27968 680 27969
spec 27962 673 27970
mp 27639 4982 4982
intro 27972
intro 27973
mp 27647 4982 27974
intro 27975
dne 27976
mp 27639 27971 27977
mp 27916 27957 27978
mp 27912 27979 4982
refl 27733
law 27981
subst 27900 2917 8986 27980 27982
subst 27735 27736 884 27899 27983
* 5 17026
= 1 27734
* 17026 5
* 17041 17
= 27988 1
* 142 398
* 255 27459
= 27991 1
* 1799 255
spec 27575 255 27576
* 2124 255
= 27731 17056
refl 27995
law 27997
subst 27996 2124 1799 27580 27998
= 1 27731
* 255 70
= 27540 28001
* 27128 1
* 673 59
= 28003 28004
all 28005
spec 86 142 4982
spec 28006 5 28007
spec 28002 255 28008
subst 28000 27995 27990 28009 27998
subst 27992 27995 27993 27999 28010
subst 27992 27993 27985 27994 28011
* 142 2092
* 255 11175
= 28014 1283
refl 28013
law 28016
subst 28015 2092 398 27472 28017
* 17041 1
* 255 1554
= 28019 28020
spec 28006 255 28007
spec 28021 5 28022
subst 27989 28013 27990 28018 28023
subst 27989 27990 27985 28012 28024
spec 27452 142 27453
subst 27900 2917 17026 28026 27982
subst 27735 27987 27985 28025 28027
subst 27986 27733 27985 28028 27982
subst 27732 27993 27985 27994 27999
subst 27732 27985 27733 28029 28030
subst 27732 27733 884 27984 28031
subst 27730 255 208 4982 28032
mp 27723 27729 28033
mp 27722 4982 28034
intro 28035
gen 28036
mp 27719 27721 28037
intro 28038
dne 28039
mp 451 19706 28040
intro 28041
mp 2150 4982 28042
intro 28043
gen 28044
mp 27607 27716 28045
intro 28046
dne 28047
mp 454 4982 28048
intro 28049
gen 28050
mp 1286 4982 28051
intro 28052
dne 28053
intro 28054
intro 28055
gen 28056
mp 3082 27604 28057
intro 28058
mp 3085 27516 28059
intro 28060
mp 3088 4982 28061
intro 28062
= 3136 2217
imp 28064 89
imp 3134 28065
imp 28066 89
imp 28067 89
all 28068
imp 28069 89
imp 1945 28070
imp 28071 89
imp 3130 28072
imp 28073 89
= 3136 2917
imp 28075 89
imp 3134 28076
imp 28077 89
imp 28078 89
all 28079
imp 28080 89
imp 1945 28081
imp 28082 89
imp 3130 28083
imp 28084 89
imp 28085 206
spec 3149 529 4982
spec 28086 1 28087
+ 1949 1
= 28089 2917
imp 28090 89
imp 249 28091
imp 28092 89
imp 28093 89
all 28094
imp 28095 89
imp 441 28096
imp 28097 89
imp 1866 28098
imp 28099 89
subst 28100 5 0 4982 4982
mp 28074 28088 28101
subst 3823 1 0 28102 5798
= 450 0
imp 28104 89
all 28105
imp 28106 89
imp 1432 1635
imp 1287 28108
all 28109
imp 28110 89
imp 28107 28111
imp 28112 89
= 1428 0
imp 28114 89
all 28115
imp 28116 89
spec 102 127 4982
mp 28117 4982 28118
spec 102 17 4982
mp 28107 4982 28120
imp 2528 27170
all 18486
spec 935 17 4982
spec 28123 142 28124
spec 28122 1 28125
mp 2721 28126 27143
mp 1287 28127 4982
subst 480 17 0 4982 28128
intro 28129
intro 28130
gen 28131
mp 28110 28121 28132
intro 28133
mp 28113 28119 28134
intro 28135
subst 27156 0 1 28103 28136
mp 3088 4982 28137
intro 28138
mp 1702 28063 28139
intro 28140
dne 28141
intro 28142
intro 28143
gen 28144
gen 28145
gen 28146
gen 28147
mp 3167 27320 28148
intro 28149
mp 3146 4982 24331
intro 28151
dne 28152
mp 1468 28153 9527
intro 28154
gen 28155
gen 28156
mp 3150 28150 28157
intro 28158
= 163 17
= 161 1
= 161 1428
= 2227 127
imp 28163 89
imp 2226 28164
imp 28165 89
imp 28166 89
all 28167
imp 28168 89
imp 540 28169
imp 28170 89
imp 7008 28171
imp 28172 89
= 162 127
imp 28174 89
imp 2226 28175
imp 28176 89
imp 28177 89
all 28178
imp 28179 89
imp 540 28180
imp 28181 89
imp 2357 28182
imp 28183 89
+ 1138 1
= 28185 142
imp 28186 89
imp 24375 28187
imp 28188 89
imp 28189 89
all 28190
imp 28191 89
imp 3382 28192
imp 28193 89
imp 2425 28194
imp 28195 89
= 27110 142
imp 28197 89
imp 24375 28198
imp 28199 89
imp 28200 89
all 28201
imp 28202 89
imp 3382 28203
imp 28204 89
imp 7153 28205
imp 28206 89
imp 28207 2232
imp 28196 28208
= 11176 255
imp 28210 89
imp 24088 28211
imp 28212 89
imp 28213 89
all 28214
imp 28215 89
imp 7233 28216
imp 28217 89
imp 4244 28218
imp 28219 89
= 27396 255
imp 28221 89
imp 24088 28222
imp 28223 89
imp 28224 89
all 28225
imp 28226 89
imp 7233 28227
imp 28228 89
imp 7229 28229
imp 28230 89
imp 28231 119
imp 28220 28232
all 28233
= 2187 673
imp 28235 89
imp 2186 28236
imp 28237 89
imp 28238 89
all 28239
imp 28240 89
imp 654 28241
imp 28242 89
imp 1417 28243
imp 28244 89
= 3096 673
imp 28246 89
imp 2186 28247
imp 28248 89
imp 28249 89
all 28250
imp 28251 89
imp 654 28252
imp 28253 89
imp 3095 28254
imp 28255 89
imp 28256 119
imp 28245 28257
all 28258
all 28259
spec 3112 17 4982
spec 28260 127 28261
spec 28234 5 28262
spec 28209 1 28263
mp 28184 28264 4982
+ 450 0
= 28266 17
imp 28267 89
imp 540 28268
imp 28269 89
= 11067 142
imp 28271 89
imp 24375 28272
imp 28273 89
imp 28274 89
all 28275
imp 28276 89
imp 3382 28277
imp 28278 89
imp 1572 28279
imp 28280 89
imp 28166 28281
imp 28200 28220
all 28283
= 1992 255
imp 28285 89
imp 599 28286
imp 28287 89
imp 28288 28245
all 28289
all 28290
spec 2202 17 4982
spec 28291 127 28292
spec 28284 1 28293
spec 28282 0 28294
imp 15103 89
spec 9522 127 9523
spec 112 127 4982
mp 12213 28297 28298
subst 206 0 127 4982 9527
mp 1350 4982 28300
intro 28301
mp 28296 28299 28302
mp 540 4982 28303
+ 2124 0
= 28305 1
spec 27364 1 27365
subst 16767 450 1058 28307 16460
+ 1058 0
add0 1058
law 28310
= 28305 8027
refl 28266
law 28313
subst 28312 450 1058 28307 28314
subst 28306 28309 1058 28311 28315
subst 28306 1058 450 28308 28316
subst 28306 450 17 4982 28317
mp 28267 28304 28318
intro 28319
mp 28270 28295 28320
mp 28173 28265 28321
refl 163
law 28323
subst 28162 5 1 28322 28324
subst 28161 450 17 4982 28325
mp 28160 4982 28326
intro 28327
= 16911 1
= 3135 1
= 3135 64
refl 48
law 28332
subst 28331 0 127 15144 28333
subst 28330 450 17 4982 28334
= 1 3135
spec 49 1 4982
subst 28336 48 0 28337 28333
spec 49 5 4982
subst 28329 0 48 28338 28339
subst 28329 48 17 28335 28340
= 161 1379
subst 28342 127 0 4982 28324
subst 28161 3135 17 28341 28343
mp 28160 4982 28344
intro 28345
mp 1387 28328 28346
intro 28347
dne 28348
mp 28160 4982 28349
intro 28350
gen 28351
mp 453 4982 28352
intro 28353
dne 28354
intro 28355
intro 28356
gen 28357
gen 28358
gen 28359
mp 3129 28159 28360
intro 28361
mp 2195 4982 4982
intro 28363
intro 28364
mp 2197 4982 28365
intro 28366
dne 28367
mp 654 28368 16051
= 162 255
imp 28370 89
imp 2226 28371
imp 28372 89
imp 28373 89
all 28374
imp 28375 89
imp 540 28376
imp 28377 89
imp 2357 28378
mp 28377 4982 4982
intro 28380
intro 28381
mp 28379 4982 28382
intro 28383
dne 28384
mp 540 28385 28303
imp 19569 202
+ 2217 5
= 28388 255
imp 28389 89
imp 672 28390
imp 28391 89
+ 2917 17
= 28393 673
imp 28394 89
imp 3592 28395
imp 28396 89
= 28185 673
imp 28398 89
imp 24375 28399
imp 28400 89
= 142 127
imp 28402 2233
imp 28403 89
imp 28401 28404
imp 28397 28405
+ 2958 127
= 28407 680
imp 28408 89
imp 4519 28409
imp 28410 89
= 27396 680
imp 28412 89
imp 24088 28413
imp 28414 89
= 255 5
imp 5869 89
imp 28416 28417
imp 28418 89
imp 28415 28419
imp 28411 28420
all 28421
+ 8986 17
= 28423 777
imp 28424 89
imp 5091 28425
imp 28426 89
= 27921 777
imp 28428 89
imp 9895 28429
imp 28430 89
imp 25351 2233
imp 28432 89
imp 28431 28433
imp 28427 28434
all 28435
all 28436
+ 27280 17
= 28438 810
imp 28439 89
imp 7277 28440
imp 28441 89
= 27940 810
imp 28443 89
imp 27939 28444
imp 28445 89
imp 28446 2235
imp 28442 28447
all 28448
all 28449
all 28450
= 2218 1249
imp 28452 89
imp 2216 28453
imp 28454 89
= 2227 1249
imp 28456 89
imp 2226 28457
imp 28458 89
imp 28459 2235
imp 28455 28460
all 28461
all 28462
all 28463
all 28464
spec 2242 255 4982
spec 28465 142 28466
spec 28451 127 28467
spec 28437 5 28468
spec 28422 17 28469
spec 28406 1 28470
mp 28392 28471 4982
mp 28373 28472 4982
mp 19569 4982 4982
intro 28474
intro 28475
mp 28387 28473 28476
intro 28477
dne 28478
intro 28479
mp 28370 4982 4982
intro 28481
intro 28482
mp 28372 4982 28483
intro 28484
dne 28485
mp 28370 28480 28486
intro 28487
mp 2226 4982 4982
intro 28489
intro 28490
mp 28372 4982 28491
intro 28492
dne 28493
mp 2226 28488 28494
intro 28495
mp 28373 28496 4982
mp 19569 4982 28497
intro 28498
gen 28499
mp 28375 28386 28500
intro 28501
dne 28502
intro 28503
mp 2188 4982 4982
intro 28505
intro 28506
mp 2190 4982 28507
intro 28508
dne 28509
mp 2188 28504 28510
intro 28511
mp 2186 4982 4982
intro 28513
intro 28514
mp 2190 4982 28515
intro 28516
dne 28517
mp 2186 28512 28518
intro 28519
mp 2191 28520 4982
mp 37 4982 28521
intro 28522
gen 28523
mp 2193 28369 28524
intro 28525
dne 28526
mp 119 4982 28527
intro 28528
mp 3095 4982 4982
intro 28530
intro 28531
mp 3106 4982 28532
intro 28533
dne 28534
mp 1233 28535 4982
subst 3823 1 0 28536 5798
mp 1417 4982 4982
intro 28538
intro 28539
mp 2197 4982 28540
intro 28541
dne 28542
mp 1233 28543 4982
subst 2232 0 1 28537 28544
mp 119 4982 28545
intro 28546
mp 1234 28529 28547
intro 28548
dne 28549
intro 28550
intro 28551
gen 28552
gen 28553
gen 28554
gen 28555
mp 3113 28362 28556
intro 28557
mp 1691 4982 4982
intro 28559
intro 28560
mp 1693 4982 28561
intro 28562
dne 28563
mp 1688 4982 4982
intro 28565
intro 28566
mp 1690 28564 28567
intro 28568
dne 28569
spec 1687 1 28570
mp 1432 4982 4982
intro 28572
intro 28573
mp 3087 4982 28574
intro 28575
dne 28576
mp 1432 28571 28577
mp 3085 4982 4982
intro 28579
intro 28580
mp 3087 4982 28581
intro 28582
dne 28583
mp 3084 28584 22225
intro 28585
dne 28586
mp 931 28578 28587
mp 927 5540 28588
mp 3082 4982 4982
intro 28590
intro 28591
mp 3084 28584 28592
intro 28593
dne 28594
spec 3081 5 28595
mp 1685 4982 4982
intro 28597
intro 28598
mp 1693 4982 28599
intro 28600
dne 28601
mp 1685 28596 28602
mp 454 4982 4982
intro 28604
intro 28605
mp 1690 28564 28606
intro 28607
dne 28608
mp 454 28603 28609
mp 480 28589 28610
intro 28611
intro 28612
gen 28613
gen 28614
gen 28615
gen 28616
mp 3094 28558 28617
intro 28618
= 127 18
= 142 2914
imp 3206 2523
imp 8987 2523
imp 8139 3230
all 28624
all 28625
imp 28626 8158
imp 28627 89
imp 28628 89
imp 393 28629
imp 28630 89
imp 28631 89
all 28632
imp 28633 89
imp 28634 89
all 28635
imp 28636 89
imp 28637 8991
imp 28638 89
imp 28639 89
all 28640
imp 28641 89
imp 8997 3279
imp 3272 28643
imp 28644 89
imp 28642 28645
imp 28646 89
imp 28647 89
imp 28623 28648
imp 28649 89
imp 28650 89
imp 28622 28651
imp 28652 89
imp 28653 89
all 28654
imp 28655 89
imp 9012 1415
imp 6590 9016
imp 28658 89
imp 28659 89
all 28660
imp 28661 89
imp 9022 6605
imp 6599 28663
imp 28664 89
imp 28662 28665
imp 28666 89
imp 28667 89
imp 28657 28668
imp 28669 89
imp 28670 89
imp 6560 28671
imp 28672 89
imp 28673 89
all 28674
imp 28675 89
+ 142 127
= 1 28677
imp 28676 28678
imp 2550 2915
imp 26924 2915
imp 2924 2570
all 28682
all 28683
imp 28684 2945
imp 28685 89
imp 28686 89
imp 393 28687
imp 28688 89
imp 28689 89
all 28690
imp 28691 89
imp 28692 89
all 28693
imp 28694 89
= 2957 8986
imp 28696 89
imp 28695 28697
imp 28698 89
imp 28699 89
all 28700
imp 28701 89
imp 26924 89
imp 27966 89
imp 28703 28704
imp 2595 28705
imp 28706 89
imp 28702 28707
imp 28708 89
imp 28709 89
imp 28681 28710
imp 28711 89
imp 28712 89
imp 28680 28713
imp 28714 89
= 28677 0
imp 3206 28716
imp 8987 28716
+ 1249 810
= 184 28719
imp 28720 89
all 28721
imp 28722 89
imp 28723 3230
all 28724
all 28725
+ 777 680
s 28727
* 28728 5
s 28729
= 752 28730
imp 28731 89
all 28732
imp 28733 89
* 1 28730
+ 28735 127
= 17 28736
imp 28737 89
all 28738
imp 28739 89
imp 28740 89
imp 28734 28741
imp 28742 89
imp 28743 89
imp 28726 28744
imp 28745 89
imp 28746 89
imp 393 28747
imp 28748 89
imp 28749 89
all 28750
imp 28751 89
imp 28752 89
all 28753
imp 28754 89
imp 28755 8991
imp 28756 89
imp 28757 89
all 28758
imp 28759 89
imp 28760 28645
imp 28761 89
imp 28762 89
imp 28718 28763
imp 28764 89
imp 28765 89
imp 28717 28766
imp 28767 89
imp 9057 1415
imp 6697 9061
imp 28770 89
imp 28771 89
all 28772
imp 28773 89
imp 9067 6712
imp 6706 28775
imp 28776 89
imp 28774 28777
imp 28778 89
imp 28779 89
imp 28769 28780
imp 28781 89
imp 28782 89
imp 6667 28783
imp 28784 89
imp 28785 89
all 28786
imp 28787 89
= 1 25343
imp 28788 28789
all 28790
imp 28768 28791
imp 25334 2025
all 28793
imp 28673 28794
all 28795
imp 13534 2025
all 28797
imp 12901 28798
all 28799
all 28800
spec 2712 680 4982
spec 28801 2958 28802
spec 28796 2914 28803
spec 28792 59 28804
imp 2584 24689
imp 28806 89
imp 28807 89
all 28808
imp 28809 89
imp 28810 24702
imp 28811 89
imp 28812 89
imp 2553 28813
imp 28814 89
imp 28815 89
imp 2551 28816
imp 28817 89
= 1058 777
imp 28819 89
imp 3261 28820
imp 28821 89
imp 28822 89
all 28823
imp 28824 89
= 3274 127
imp 28826 89
all 28827
imp 28828 89
imp 28829 89
imp 3273 28830
imp 3272 28831
imp 28832 89
imp 28825 28833
imp 28834 89
imp 28835 89
imp 3209 28836
imp 28837 89
imp 28838 89
imp 3207 28839
imp 28840 89
* 1 163
= 28842 8989
imp 28843 89
imp 28755 28844
imp 28845 89
imp 28846 89
all 28847
imp 28848 89
= 3274 163
imp 28850 89
all 28851
imp 28852 89
imp 28853 89
imp 8997 28854
imp 3272 28855
imp 28856 89
imp 28849 28857
imp 28858 89
imp 28859 89
imp 28718 28860
imp 28861 89
imp 28862 89
imp 28717 28863
imp 28864 89
imp 3324 28865
imp 28841 28866
imp 2596 28867
imp 3273 28868
imp 6498 28869
imp 6559 2523
imp 8139 6576
all 28872
all 28873
imp 28874 8158
imp 28875 89
imp 28876 89
imp 393 28877
imp 28878 89
imp 28879 89
all 28880
imp 28881 89
imp 28882 89
all 28883
imp 28884 89
= 1379 810
imp 28886 89
imp 28885 28887
imp 28888 89
imp 28889 89
all 28890
imp 28891 89
imp 5677 24750
imp 6599 28893
imp 28894 89
imp 28892 28895
imp 28896 89
imp 28897 89
imp 25805 28898
imp 28899 89
imp 28900 89
imp 28871 28901
imp 28902 89
imp 17241 3263
imp 28904 89
imp 28905 89
all 28906
imp 28907 89
imp 3273 6605
imp 6599 28909
imp 28910 89
imp 28908 28911
imp 28912 89
imp 28913 89
imp 3209 28914
imp 28915 89
imp 28916 89
imp 17225 28917
imp 28918 89
= 25343 0
imp 6559 28920
imp 9012 28920
+ 1511 1249
= 184 28923
imp 28924 89
all 28925
imp 28926 89
imp 28927 6576
all 28928
all 28929
s 2920
* 28931 5
s 28932
= 752 28933
imp 28934 89
all 28935
imp 28936 89
* 1 28933
+ 28938 127
= 17 28939
imp 28940 89
all 28941
imp 28942 89
imp 28943 89
imp 28937 28944
imp 28945 89
imp 28946 89
imp 28930 28947
imp 28948 89
imp 28949 89
imp 393 28950
imp 28951 89
imp 28952 89
all 28953
imp 28954 89
imp 28955 89
all 28956
imp 28957 89
= 2957 9014
imp 28959 89
imp 28958 28960
imp 28961 89
imp 28962 89
all 28963
imp 28964 89
= 6600 69
imp 28966 89
all 28967
imp 28968 89
imp 28969 89
imp 9022 28970
imp 6599 28971
imp 28972 89
imp 28965 28973
imp 28974 89
imp 28975 89
imp 28922 28976
imp 28977 89
imp 28978 89
imp 28921 28979
imp 28980 89
imp 28919 28981
imp 28903 28982
imp 3273 28983
imp 5677 28984
imp 6640 28985
all 28986
imp 6666 2552
imp 8265 6683
all 28989
all 28990
imp 28991 8284
imp 28992 89
imp 28993 89
imp 393 28994
imp 28995 89
imp 28996 89
all 28997
imp 28998 89
imp 28999 89
all 29000
imp 29001 89
= 1379 1249
imp 29003 89
imp 29002 29004
imp 29005 89
imp 29006 89
all 29007
imp 29008 89
= 6707 17
imp 29010 89
all 29011
imp 29012 89
imp 29013 89
imp 8085 29014
imp 6706 29015
imp 29016 89
imp 29009 29017
imp 29018 89
imp 29019 89
imp 25366 29020
imp 29021 89
imp 29022 89
imp 28988 29023
imp 29024 89
imp 8656 5671
imp 29026 89
imp 29027 89
all 29028
imp 29029 89
imp 5677 6712
imp 6706 29031
imp 29032 89
imp 29030 29033
imp 29034 89
imp 29035 89
imp 5669 29036
imp 29037 89
imp 29038 89
imp 8642 29039
imp 29040 89
+ 673 17
= 29042 0
imp 6666 29043
imp 9057 29043
+ 2823 777
= 184 29046
imp 29047 89
all 29048
imp 29049 89
imp 29050 6683
all 29051
all 29052
s 18607
* 29054 5
s 29055
= 752 29056
imp 29057 89
all 29058
imp 29059 89
* 1 29056
+ 29061 127
= 17 29062
imp 29063 89
all 29064
imp 29065 89
imp 29066 89
imp 29060 29067
imp 29068 89
imp 29069 89
imp 29053 29070
imp 29071 89
imp 29072 89
imp 393 29073
imp 29074 89
imp 29075 89
all 29076
imp 29077 89
imp 29078 89
all 29079
imp 29080 89
= 2957 9059
imp 29082 89
imp 29081 29083
imp 29084 89
imp 29085 89
all 29086
imp 29087 89
= 6707 69
imp 29089 89
all 29090
imp 29091 89
imp 29092 89
imp 9067 29093
imp 6706 29094
imp 29095 89
imp 29088 29096
imp 29097 89
imp 29098 89
imp 29045 29099
imp 29100 89
imp 29101 89
imp 29044 29102
imp 29103 89
imp 29041 29104
imp 29025 29105
imp 5677 29106
imp 8085 29107
imp 8713 29108
all 29109
all 29110
= 1379 1511
imp 29112 89
imp 8749 29113
imp 29114 89
imp 29115 89
all 29116
imp 29117 89
= 8759 17
imp 29119 89
all 29120
imp 29121 89
imp 29122 89
imp 8177 29123
imp 8758 29124
imp 29125 89
imp 29118 29126
imp 29127 89
imp 29128 89
imp 23072 29129
imp 29130 89
imp 29131 89
imp 8719 29132
imp 29133 89
imp 8793 8079
imp 29135 89
imp 29136 89
all 29137
imp 29138 89
imp 29139 25388
imp 29140 89
imp 29141 89
imp 9082 29142
imp 29143 89
imp 29144 89
imp 8779 29145
imp 29146 89
imp 8718 2915
imp 9104 2915
imp 2924 8735
all 29150
all 29151
imp 29152 2945
imp 29153 89
imp 29154 89
imp 393 29155
imp 29156 89
imp 29157 89
all 29158
imp 29159 89
imp 29160 89
all 29161
imp 29162 89
= 2957 9106
imp 29164 89
imp 29163 29165
imp 29166 89
imp 29167 89
all 29168
imp 29169 89
= 8759 69
imp 29171 89
all 29172
imp 29173 89
imp 29174 89
imp 9114 29175
imp 8758 29176
imp 29177 89
imp 29170 29178
imp 29179 89
imp 29180 89
imp 29149 29181
imp 29182 89
imp 29183 89
imp 29148 29184
imp 29185 89
imp 29147 29186
imp 29134 29187
imp 8085 29188
imp 8177 29189
imp 10235 29190
all 29191
all 29192
all 29193
imp 5890 1350
= 1379 2823
imp 29196 89
imp 17389 29197
imp 29198 89
imp 29199 89
all 29200
imp 29201 89
= 10183 17
imp 29203 89
all 29204
imp 29205 89
imp 29206 89
imp 8303 29207
imp 10182 29208
imp 29209 89
imp 29202 29210
imp 29211 89
imp 29212 89
imp 29195 29213
imp 29214 89
imp 29215 89
imp 17378 29216
imp 29217 89
imp 17423 1588
imp 29219 89
imp 29220 89
all 29221
imp 29222 89
imp 29223 13523
imp 29224 89
imp 29225 89
imp 2425 29226
imp 29227 89
imp 29228 89
imp 17409 29229
imp 29230 89
imp 10142 2915
imp 9170 2915
imp 2924 10159
all 29234
all 29235
imp 29236 2945
imp 29237 89
imp 29238 89
imp 393 29239
imp 29240 89
imp 29241 89
all 29242
imp 29243 89
imp 29244 89
all 29245
imp 29246 89
= 2957 9172
imp 29248 89
imp 29247 29249
imp 29250 89
imp 29251 89
all 29252
imp 29253 89
= 10183 69
imp 29255 89
all 29256
imp 29257 89
imp 29258 89
imp 9180 29259
imp 10182 29260
imp 29261 89
imp 29254 29262
imp 29263 89
imp 29264 89
imp 29233 29265
imp 29266 89
imp 29267 89
imp 29232 29268
imp 29269 89
imp 29231 29270
imp 29218 29271
imp 1553 29272
imp 8303 29273
imp 22560 29274
all 29275
all 29276
all 29277
all 29278
imp 17466 2855
imp 29280 89
imp 29281 89
all 29282
imp 29283 89
= 10317 17
imp 29285 89
all 29286
imp 29287 89
imp 29288 89
imp 2524 29289
imp 10316 29290
imp 29291 89
imp 29284 29292
imp 29293 89
imp 29294 89
imp 2822 29295
imp 29296 89
imp 29297 89
imp 17452 29298
imp 29299 89
imp 17500 1588
imp 29301 89
imp 29302 89
all 29303
imp 29304 89
imp 29305 17524
imp 29306 89
imp 29307 89
imp 2425 29308
imp 29309 89
imp 29310 89
imp 17486 29311
imp 29312 89
imp 10276 2915
imp 2924 10293
all 29315
all 29316
imp 29317 2945
imp 29318 89
imp 29319 89
imp 393 29320
imp 29321 89
imp 29322 89
all 29323
imp 29324 89
imp 29325 89
all 29326
imp 29327 89
imp 29328 2960
imp 29329 89
imp 29330 89
all 29331
imp 29332 89
= 10317 69
imp 29334 89
all 29335
imp 29336 89
imp 29337 89
imp 2966 29338
imp 10316 29339
imp 29340 89
imp 29333 29341
imp 29342 89
imp 29343 89
imp 2919 29344
imp 29345 89
imp 29346 89
imp 29314 29347
imp 29348 89
imp 29313 29349
imp 29300 29350
imp 1553 29351
imp 2524 29352
imp 14299 29353
all 29354
all 29355
all 29356
all 29357
all 29358
spec 2993 680 4982
spec 29359 673 29360
spec 29279 255 29361
spec 29194 127 29362
spec 29111 17 29363
spec 28987 5 29364
spec 28870 1 29365
mp 3184 29366 4982
mp 2596 29367 4982
mp 2524 29368 4982
mp 28818 29369 4982
mp 2650 29370 4982
mp 28715 28805 29371
spec 28679 142 29372
mp 28656 29373 4982
mp 28621 4982 29374
intro 29375
gen 29376
mp 2652 4982 29377
intro 29378
dne 29379
mp 28620 4982 29380
intro 29381
gen 29382
mp 3034 4982 29383
intro 29384
dne 29385
intro 29386
intro 29387
intro 29388
gen 29389
gen 29390
gen 29391
intro 29392
intro 29393
intro 29394
gen 29395
gen 29396
gen 29397
mp 3079 28619 29398
intro 29399
imp 2550 28716
imp 26924 28716
imp 28723 2570
all 29403
all 29404
imp 29405 28744
imp 29406 89
imp 29407 89
imp 393 29408
imp 29409 89
imp 29410 89
all 29411
imp 29412 89
imp 29413 89
all 29414
imp 29415 89
* 1 529
= 29417 8986
imp 29418 89
imp 29416 29419
imp 29420 89
imp 29421 89
all 29422
imp 29423 89
= 2597 529
imp 29425 89
all 29426
imp 29427 89
imp 29428 89
imp 28703 29429
imp 2595 29430
imp 29431 89
imp 29424 29432
imp 29433 89
imp 29434 89
imp 29402 29435
imp 29436 89
imp 29437 89
imp 29401 29438
imp 29439 89
imp 2584 2855
imp 29441 89
imp 29442 89
all 29443
imp 29444 89
imp 2524 24699
imp 2595 29446
imp 29447 89
imp 29445 29448
imp 29449 89
imp 29450 89
imp 2822 29451
imp 29452 89
imp 29453 89
imp 2551 29454
imp 29455 89
imp 3206 28920
imp 8987 28920
imp 28927 3230
all 29459
all 29460
imp 29461 28947
imp 29462 89
imp 29463 89
imp 393 29464
imp 29465 89
imp 29466 89
all 29467
imp 29468 89
imp 29469 89
all 29470
imp 29471 89
* 1 2217
= 29473 8989
imp 29474 89
imp 29472 29475
imp 29476 89
imp 29477 89
all 29478
imp 29479 89
= 3274 2217
imp 29481 89
all 29482
imp 29483 89
imp 29484 89
imp 8997 29485
imp 3272 29486
imp 29487 89
imp 29480 29488
imp 29489 89
imp 29490 89
imp 29458 29491
imp 29492 89
imp 29493 89
imp 29457 29494
imp 29495 89
imp 14105 1896
imp 6599 29497
spec 10615 777 10616
spec 29498 51 29499
mp 3272 4982 4982
intro 29501
intro 29502
mp 6497 4982 29503
intro 29504
dne 29505
mp 3272 29500 29506
mp 3206 29507 4982
mp 7006 10612 29508
intro 29509
dne 29510
intro 29511
mp 29457 4982 29512
= 0 8986
= 371 8989
imp 29515 89
all 29516
imp 29517 89
spec 7483 8986 7484
= 371 27788
imp 29520 89
all 29521
imp 29522 89
imp 441 29523
imp 4723 29524
spec 448 680 4982
spec 29525 673 29526
= 0 680
imp 29528 89
= 2 777
imp 29530 89
all 29531
imp 29532 89
spec 9522 680 9523
spec 112 680 4982
mp 29533 29534 29535
subst 206 0 680 4982 9527
mp 3208 4982 29537
intro 29538
mp 29529 29536 29539
mp 4396 29527 29540
mp 5814 29541 17566
mp 29518 29519 29542
= 1 8989
refl 8986
law 29545
subst 29544 8986 0 4982 29546
mp 29514 29543 29547
intro 29548
mp 8987 29549 4982
intro 29550
dne 29551
intro 29552
mp 29458 4982 29553
s 2217
+ 29555 1
= 29556 28730
imp 29557 89
all 29558
imp 29559 89
+ 28735 2217
= 17 29561
imp 29562 89
all 29563
imp 29564 89
imp 29565 89
imp 29560 29566
imp 29567 89
imp 29568 89
imp 29405 29569
imp 29570 89
imp 29571 89
imp 393 29572
imp 29573 89
imp 29574 89
all 29575
imp 29576 89
imp 29577 89
all 29578
imp 29579 89
* 59 529
= 29581 8986
imp 29582 89
imp 29580 29583
imp 29584 89
spec 29478 59 4982
= 1140 28933
imp 29587 89
all 29588
imp 29589 89
+ 28938 1138
= 17 29591
imp 29592 89
all 29593
imp 29594 89
imp 29595 89
imp 29590 29596
imp 29597 89
imp 29598 89
imp 29461 29599
imp 29600 89
imp 29601 89
imp 393 29602
imp 29603 89
imp 29604 89
all 29605
imp 29606 89
imp 29607 89
all 29608
imp 29609 89
imp 3261 29610
imp 18712 6576
all 29612
all 29613
s 27531
+ 29615 1
= 29616 18719
imp 29617 89
all 29618
imp 29619 89
+ 18724 27531
= 17 29621
imp 29622 89
all 29623
imp 29624 89
imp 29625 89
imp 29620 29626
imp 29627 89
imp 29628 89
imp 29614 29629
imp 29630 89
imp 29631 89
imp 393 29632
imp 29633 89
imp 29634 89
all 29635
imp 29636 89
imp 29637 89
all 29638
imp 29639 89
imp 9870 29640
all 29641
+ 2554 673
= 184 29643
imp 29644 89
all 29645
imp 29646 89
imp 29647 6683
all 29648
all 29649
+ 1511 142
s 29651
* 29652 5
s 29653
= 1140 29654
imp 29655 89
all 29656
imp 29657 89
* 1 29654
+ 29659 1138
= 17 29660
imp 29661 89
all 29662
imp 29663 89
imp 29664 89
imp 29658 29665
imp 29666 89
imp 29667 89
imp 29650 29668
imp 29669 89
imp 29670 89
imp 393 29671
imp 29672 89
imp 29673 89
all 29674
imp 29675 89
imp 29676 89
all 29677
imp 29678 89
imp 10110 29679
all 29680
all 29681
imp 28637 29682
imp 1134 8735
all 29684
all 29685
imp 29686 1158
imp 29687 89
imp 29688 89
imp 393 29689
imp 29690 89
imp 29691 89
all 29692
imp 29693 89
imp 29694 89
all 29695
imp 29696 89
imp 10250 29697
all 29698
all 29699
imp 9870 29700
all 29701
spec 1175 777 4982
spec 29702 255 29703
spec 29683 5 29704
mp 24528 29705 4982
spec 29642 142 29706
spec 29611 1 29707
mp 2584 29708 4982
mp 29580 4982 29709
* 69 2217
= 29711 1
* 1758 1379
* 2740 1758
= 29714 1
* 680 1379
* 777 1758
= 29717 2597
refl 29716
law 29719
subst 29718 1379 673 4982 29720
* 1 1758
= 29714 29722
refl 29713
law 29724
subst 29723 1758 680 4982 29725
subst 29715 29716 8986 29721 29726
* 5 2745
* 1 29728
= 1 29714
* 1 2745
* 5 29731
* 17 27552
= 29733 1
* 64 2745
* 1949 1
* 5 70
= 29736 29737
spec 86 1 4982
spec 85 5 29739
spec 29738 2745 29740
* 59 2745
* 69 9416
* 1 9416
= 29743 29744
refl 29742
law 29746
subst 29745 59 64 10929 29747
= 1 29743
spec 27466 1 27467
spec 84 2745 29750
subst 29749 29742 29732 29751 29747
subst 29734 29742 29735 29748 29752
subst 29734 29735 29729 29741 29753
* 127 1379
* 5 29755
* 142 1758
* 17 29757
= 29758 70
= 29757 1
= 27566 59
refl 29417
law 29762
subst 29761 529 2745 27366 29763
* 1058 17
* 1799 1
* 5 1428
= 29766 29767
spec 85 127 29739
spec 29768 17 29769
* 450 17
= 27581 1058
refl 29771
law 29773
subst 29772 450 1058 28307 29774
= 1 27581
* 2092 1
* 255 59
= 29777 29778
all 29779
spec 86 127 4982
spec 29780 1 29781
spec 27775 17 29782
subst 29776 29771 29755 29783 29774
subst 29760 29771 29765 29775 29784
subst 29760 29765 29417 29770 29785
subst 29760 29417 29731 29764 29786
refl 29756
law 29788
subst 29759 29755 29731 29787 29789
spec 27557 1379 27558
subst 29715 29756 29732 29790 29791
subst 29715 29732 29729 29754 29792
subst 29730 29713 29729 29793 29725
* 64 529
* 1949 2217
= 29796 29736
refl 29795
law 29798
subst 29797 529 2745 27366 29799
= 29711 29473
refl 29581
law 29802
subst 29801 59 64 10929 29803
subst 29712 29795 29735 29800 29804
subst 29712 29735 29729 29741 29805
subst 29712 29729 29713 29794 29806
subst 29712 29713 8986 29727 29807
mp 29582 29710 29808
intro 29809
mp 29585 29586 29810
intro 29811
mp 29480 4982 29812
= 3274 142
imp 29814 89
all 29815
imp 29816 89
imp 29817 89
imp 23018 89
= 6600 2092
imp 29820 89
all 29821
imp 29822 89
imp 29823 89
imp 6605 29824
imp 29819 29825
imp 6640 29826
imp 6712 29093
imp 29014 29828
imp 8713 29829
all 29830
spec 2814 777 4982
spec 29831 127 29832
spec 29827 17 29833
mp 6498 29834 4982
= 19220 777
imp 29836 89
imp 28637 29837
imp 29838 89
imp 29839 89
all 29840
imp 29841 89
imp 3273 29818
imp 3272 29843
imp 29844 89
imp 29842 29845
imp 29846 89
imp 29847 89
imp 22638 29848
imp 29849 89
imp 29850 89
imp 28622 29851
imp 29852 89
imp 6559 2552
imp 4718 2552
imp 8265 6576
all 29856
all 29857
imp 29858 8284
imp 29859 89
imp 29860 89
imp 393 29861
imp 29862 89
imp 29863 89
all 29864
imp 29865 89
imp 29866 89
all 29867
imp 29868 89
imp 29869 5671
imp 29870 89
imp 29871 89
all 29872
imp 29873 89
imp 29874 16572
imp 29875 89
imp 29876 89
imp 29855 29877
imp 29878 89
imp 29879 89
imp 29854 29880
imp 29881 89
imp 29882 16571
imp 16632 16623
all 29884
imp 12957 12948
all 29886
all 29887
spec 1454 777 4982
spec 29888 680 29889
spec 29885 255 29890
spec 29883 127 29891
mp 29853 29892 4982
mp 3272 29893 29506
mp 3273 29894 4982
mp 29818 29835 29895
= 1058 680
imp 29897 89
imp 3261 29898
imp 29899 89
imp 29900 89
all 29901
imp 29902 89
imp 2596 28830
imp 3272 29904
imp 29905 89
imp 29903 29906
imp 29907 89
imp 29908 89
imp 21823 29909
imp 29910 89
imp 29911 89
imp 3207 29912
imp 29913 89
imp 28885 3263
imp 29915 89
imp 29916 89
all 29917
imp 29918 89
imp 29919 28911
imp 29920 89
imp 29921 89
imp 22638 29922
imp 29923 89
imp 29924 89
imp 28871 29925
imp 29926 89
imp 29927 28910
imp 6697 5671
imp 29929 89
imp 29930 89
all 29931
imp 29932 89
imp 29933 29033
imp 29934 89
imp 29935 89
imp 4719 29936
imp 29937 89
imp 29938 89
imp 6667 29939
imp 29940 89
imp 29941 29032
all 29942
spec 29888 673 29889
spec 29943 142 29944
spec 29928 17 29945
mp 29914 29946 4982
mp 3272 29947 29506
mp 2596 29948 4982
mp 28830 29896 29949
intro 29950
intro 29951
mp 29487 29813 29952
intro 29953
mp 29490 29554 29954
intro 29955
mp 29493 29513 29956
intro 29957
intro 29958
mp 2854 4982 4982
intro 29960
intro 29961
mp 29441 4982 29962
intro 29963
dne 29964
mp 2854 29959 29965
intro 29966
mp 2584 4982 4982
intro 29968
intro 29969
mp 29441 4982 29970
intro 29971
dne 29972
mp 2584 29967 29973
intro 29974
mp 29442 29975 4982
mp 29496 4982 29976
intro 29977
gen 29978
mp 29444 4982 29979
intro 29980
dne 29981
intro 29982
mp 29447 4982 4982
intro 29984
intro 29985
mp 29449 4982 29986
intro 29987
dne 29988
mp 29447 29983 29989
intro 29990
mp 29445 4982 4982
intro 29992
intro 29993
mp 29449 4982 29994
intro 29995
dne 29996
mp 29445 29991 29997
intro 29998
mp 29450 4982 4982
intro 30000
intro 30001
mp 29452 4982 30002
intro 30003
dne 30004
mp 29450 29999 30005
intro 30006
mp 2822 4982 4982
intro 30008
intro 30009
mp 29452 4982 30010
intro 30011
dne 30012
mp 2822 30007 30013
intro 30014
mp 29453 4982 4982
intro 30016
intro 30017
mp 29455 4982 30018
intro 30019
dne 30020
mp 29453 30015 30021
intro 30022
mp 2551 4982 4982
intro 30024
intro 30025
mp 29455 4982 30026
intro 30027
dne 30028
mp 2551 30023 30029
intro 30030
mp 29456 30031 4982
intro 30032
mp 2856 4982 29962
intro 30034
dne 30035
mp 2854 30033 30036
intro 30037
mp 2853 4982 4982
intro 30039
intro 30040
mp 2856 4982 30041
intro 30042
dne 30043
mp 2853 30038 30044
intro 30045
mp 2857 30046 4982
mp 29440 4982 30047
intro 30048
gen 30049
mp 2859 4982 30050
intro 30051
dne 30052
intro 30053
mp 2868 4982 4982
intro 30055
intro 30056
mp 2870 4982 30057
intro 30058
dne 30059
mp 2868 30054 30060
intro 30061
mp 2860 4982 4982
intro 30063
intro 30064
mp 2870 4982 30065
intro 30066
dne 30067
mp 2860 30062 30068
intro 30069
mp 2871 4982 4982
intro 30071
intro 30072
mp 2873 4982 30073
intro 30074
dne 30075
mp 2871 30070 30076
intro 30077
mp 2873 4982 30010
intro 30079
dne 30080
mp 2822 30078 30081
intro 30082
mp 2874 4982 4982
intro 30084
intro 30085
mp 2876 4982 30086
intro 30087
dne 30088
mp 2874 30083 30089
intro 30090
mp 2821 4982 4982
intro 30092
intro 30093
mp 2876 4982 30094
intro 30095
dne 30096
mp 2821 30091 30097
intro 30098
mp 2877 30099 4982
intro 30100
intro 30101
intro 30102
intro 30103
intro 30104
gen 30105
gen 30106
gen 30107
gen 30108
gen 30109
gen 30110
gen 30111
mp 2994 29400 30112
intro 30113
imp 458 931
imp 931 458
imp 30116 89
imp 30115 30117
imp 658 2780
all 30119
imp 548 980
imp 480 30121
all 30122
= 59 161
imp 30124 89
all 30125
imp 30126 89
imp 30127 480
imp 480 30127
imp 30129 89
imp 30128 30130
imp 30131 89
imp 30123 30132
all 30133
spec 2806 5 4982
spec 30134 1 30135
spec 2804 17 30136
mp 5579 4982 4982
intro 30138
intro 30139
mp 5581 4982 30140
intro 30141
dne 30142
spec 5578 1 30143
mp 658 30144 4982
mp 2348 30145 4982
subst 658 1 127 30146 4982
mp 2150 4982 30147
intro 30148
dne 30149
intro 30150
intro 30151
gen 30152
mp 30120 30137 30153
mp 30115 4982 4982
intro 30155
intro 30156
mp 30118 30154 30157
intro 30158
dne 30159
mp 458 30160 4982
mp 931 4982 30161
intro 30162
intro 30163
intro 30164
intro 30165
gen 30166
gen 30167
gen 30168
mp 2815 30114 30169
intro 30170
imp 2749 480
imp 480 2749
imp 30173 89
imp 30172 30174
= 59 9416
imp 30176 89
all 30177
imp 30178 89
imp 30179 592
imp 592 30179
imp 30181 89
imp 30180 30182
imp 30183 89
imp 30123 30184
imp 30127 658
imp 658 30127
imp 30187 89
imp 30186 30188
imp 30189 89
imp 2782 30190
all 30191
spec 2794 5 4982
spec 30192 17 30193
spec 30185 1 30194
mp 2798 30195 4982
mp 30172 4982 4982
intro 30197
intro 30198
mp 30175 30196 30199
intro 30200
dne 30201
spec 19257 5 19258
subst 927 69 1949 30203 4982
mp 2749 30202 30204
intro 30205
mp 2799 4982 30206
= 1 529
subst 30208 69 1949 30203 27304
= 70 163
imp 30210 89
all 30211
imp 30212 89
imp 2493 30213
spec 461 1 4982
spec 460 5 30215
spec 30214 17 30216
mp 480 30217 4982
subst 927 1949 69 30209 30218
intro 30219
mp 2800 30207 30220
intro 30221
intro 30222
gen 30223
gen 30224
gen 30225
mp 2807 30171 30226
intro 30227
spec 53 17 4982
= 59 163
imp 30230 89
all 30231
imp 30232 89
imp 592 1645
imp 480 30234
all 30235
imp 30236 89
imp 2767 30237
imp 30238 89
imp 30239 89
imp 97 30240
imp 30241 89
= 55 127
imp 30243 89
all 30244
imp 30245 89
imp 658 1645
imp 592 30247
all 30248
imp 30249 89
imp 30246 30250
imp 30251 89
imp 30252 89
imp 2767 30253
imp 30254 89
= 59 2217
imp 30256 89
all 30257
imp 30258 89
* 142 51
= 59 30260
imp 30261 89
all 30262
imp 30263 89
imp 30259 30264
imp 30127 30265
imp 30255 30266
= 55 142
imp 30268 89
all 30269
imp 30270 89
imp 548 1645
imp 658 30272
all 30273
imp 30274 89
imp 30271 30275
imp 30276 89
imp 30277 89
imp 30246 30278
imp 30279 89
= 59 7698
imp 30281 89
all 30282
imp 30283 89
imp 2744 30284
imp 2749 30285
imp 30280 30286
all 30287
imp 2416 658
imp 548 30289
all 30290
imp 30291 89
imp 2721 30292
imp 30293 89
imp 30294 89
imp 2725 30295
imp 30296 89
imp 2739 2749
imp 2744 30298
imp 30297 30299
all 30300
all 30301
spec 2756 1 4982
spec 2755 5 30303
spec 30302 51 30304
spec 30288 17 30305
spec 30267 1 30306
spec 2778 1 4982
spec 2777 5 30308
mp 2782 30309 4982
mp 30242 30307 30310
= 1379 70
spec 30231 17 4982
subst 13646 70 1379 19259 13648
mp 30312 30313 30314
intro 30315
mp 30233 30311 30316
mp 2786 30317 4982
subst 927 7698 17 30229 30318
intro 30319
mp 2787 4982 30320
= 70 2124
imp 30322 89
all 30323
imp 30324 89
imp 2489 30325
spec 460 17 30215
spec 30326 5 30327
mp 592 30328 4982
intro 30329
mp 2788 30321 30330
intro 30331
intro 30332
gen 30333
gen 30334
gen 30335
mp 2795 30228 30336
intro 30337
mp 2767 4982 19763
spec 97 1 4982
mp 97 4982 30340
spec 2759 1 4982
spec 2758 51 30342
spec 30119 1 4982
mp 592 30344 4982
mp 480 30345 4982
mp 980 30343 30346
intro 30347
intro 30348
gen 30349
mp 2770 30341 30350
intro 30351
mp 2773 30339 30352
intro 30353
intro 30354
gen 30355
gen 30356
mp 2779 30338 30357
intro 30358
gen 16758
gen 30360
mp 2760 30359 30361
intro 30362
= 59 27744
imp 30364 89
all 30365
imp 30366 89
= 59 884
imp 30368 89
all 30369
imp 30370 89
* 142 680
= 59 30372
imp 30373 89
all 30374
imp 30375 89
= 59 18154
imp 30377 89
all 30378
imp 30379 89
imp 30380 480
imp 30376 30381
all 30382
imp 30383 89
imp 30371 30384
imp 30385 89
imp 30386 89
imp 30367 30387
imp 30388 89
imp 30389 89
all 30390
* 255 777
= 59 30392
imp 30393 89
all 30394
imp 30395 89
imp 30396 2044
all 30397
imp 30398 89
imp 480 30399
imp 30400 89
imp 30401 89
imp 30376 30402
imp 30403 89
imp 30404 89
all 30405
imp 30406 89
spec 2308 1799 4982
spec 30407 1758 30408
= 70 9416
imp 30410 89
all 30411
imp 30412 89
= 450 884
imp 30414 89
all 30415
imp 30416 89
= 450 27744
imp 30418 89
all 30419
imp 30420 89
mp 30386 4982 4982
intro 30422
intro 30423
mp 30388 4982 30424
intro 30425
dne 30426
mp 30383 4982 4982
intro 30428
intro 30429
mp 30385 30427 30430
intro 30431
dne 30432
spec 30382 17 30433
= 2735 2735
spec 30419 255 4982
refl 2735
law 30437
mp 30435 30436 30438
intro 30439
mp 30421 30434 30440
= 2740 2740
spec 30415 142 4982
refl 2740
law 30444
mp 30442 30443 30445
intro 30446
mp 30417 30441 30447
= 450 17026
imp 30449 89
all 30450
imp 30451 89
= 70 17026
imp 30453 89
all 30454
imp 30455 89
imp 2150 19793
spec 28123 5 28124
spec 30457 9416 30458
= 450 18154
imp 30460 89
all 30461
imp 30462 89
= 450 30372
imp 30464 89
all 30465
imp 30466 89
= 59 27753
imp 30468 89
all 30469
imp 30470 89
imp 30471 592
imp 30396 30472
= 70 18154
imp 30474 89
all 30475
imp 30476 89
all 30473
imp 30478 89
imp 30477 30479
= 70 30372
imp 30481 89
all 30482
imp 30483 89
imp 30480 89
imp 30485 89
imp 30484 30486
mp 30485 4982 4982
intro 30488
intro 30489
mp 30487 4982 30490
intro 30491
dne 30492
mp 30478 4982 4982
intro 30494
intro 30495
mp 30480 30493 30496
intro 30497
dne 30498
spec 30473 17 30499
mp 30467 30500 4982
mp 30463 30501 4982
mp 454 30459 30502
= 59 17041
imp 30504 89
all 30505
imp 30506 89
= 27540 2092
imp 30508 89
all 30509
imp 30510 89
imp 927 30511
= 27356 27128
imp 30513 89
all 30514
imp 30515 89
imp 927 30516
all 30517
spec 2716 127 4982
spec 30518 1 30519
spec 30512 142 30520
mp 27621 4982 4982
intro 30522
intro 30523
mp 27623 4982 30524
intro 30525
dne 30526
mp 27618 4982 4982
intro 30528
intro 30529
mp 27620 30527 30530
intro 30531
dne 30532
spec 27617 1 30533
= 27773 30372
imp 30535 89
all 30536
imp 30537 89
imp 30511 927
imp 1553 30539
imp 30516 927
imp 2524 30541
all 30542
spec 1243 127 4982
spec 30543 1 30544
spec 30540 673 30545
mp 1387 30546 4982
subst 16767 450 5 4982 16460
mp 30484 4982 4982
intro 30549
intro 30550
mp 30487 4982 30551
intro 30552
dne 30553
subst 30396 5 450 30548 30554
mp 30538 30547 30555
mp 2536 30534 30556
= 27773 18154
imp 30558 89
all 30559
imp 30560 89
spec 30540 255 30545
mp 1387 30562 4982
mp 30477 4982 4982
intro 30564
intro 30565
mp 30480 30493 30566
intro 30567
dne 30568
subst 30471 5 450 30548 30569
mp 30561 30563 30570
mp 2416 30557 30571
mp 548 30521 30572
subst 30507 450 5 4982 30573
mp 30456 30503 30574
mp 30452 4982 30575
intro 30576
gen 30577
mp 930 30448 30578
intro 30579
dne 30580
mp 30413 4982 30581
intro 30582
gen 30583
mp 30391 30409 30584
intro 30585
dne 30586
mp 2749 4982 30587
intro 30588
= 1058 0
subst 30590 0 5 11376 16920
refl 1949
law 30592
subst 4190 1949 0 30591 30593
spec 102 1 4982
subst 927 0 1949 30594 30595
mp 2749 4982 30596
intro 30597
mp 1702 30589 30598
intro 30599
dne 30600
intro 30601
intro 30602
intro 30603
gen 30604
gen 30605
gen 30606
gen 30607
gen 30608
mp 2757 30363 30609
intro 30610
* 2217 1
= 30612 161
imp 30613 89
all 30614
imp 30615 89
spec 30614 1 4982
* 2217 5
= 30618 1
* 127 70
* 142 163
= 30621 1428
refl 30620
law 30623
subst 30622 70 5 4982 30624
= 1 30621
= 30621 1
subst 30622 70 1379 19259 30624
subst 30627 29755 29731 29787 30628
subst 30626 30620 29731 30629 30624
* 2745 1
* 9416 5
= 30632 1
* 17 1058
* 127 1799
= 30635 1
* 1379 127
* 1758 1
* 5 450
= 30638 30639
spec 85 17 29739
spec 30640 127 30641
* 70 127
= 27544 19220
refl 30643
law 30645
subst 30644 70 1379 19259 30646
= 1 27544
spec 27776 1 27777
spec 27465 127 30649
subst 30648 30643 30634 30650 30646
subst 30636 30643 30637 30647 30651
subst 30636 30637 29731 30642 30652
* 17 450
* 127 2124
= 30655 450
refl 30654
law 30657
subst 30656 450 1058 28307 30658
* 9416 1
* 127 1428
= 30660 30661
spec 27776 127 27777
spec 30662 1 30663
subst 30633 30654 30634 30659 30664
subst 30633 30634 29731 30653 30665
= 30618 64
refl 1235
law 30668
subst 30667 529 2745 27366 30669
subst 30619 30631 29731 30666 30670
subst 30619 29731 30620 30630 30671
subst 30619 30620 163 30625 30672
mp 1236 30617 30673
intro 30674
mp 30616 4982 30675
intro 30676
gen 30677
mp 926 4982 30678
intro 30679
dne 30680
intro 30681
gen 30682
gen 30683
gen 30684
mp 2717 30611 30685
intro 30686
imp 2892 2855
imp 30688 89
imp 30689 89
all 30690
imp 30691 89
imp 30692 2869
imp 30693 89
imp 30694 89
imp 2618 30695
imp 30696 89
imp 30697 89
imp 2878 30698
imp 30699 89
imp 8206 2634
imp 30701 89
imp 30702 89
all 30703
imp 30704 89
imp 30705 3024
imp 30706 89
imp 30707 89
imp 15990 30708
imp 30709 89
imp 30710 89
imp 8192 30711
imp 30712 89
= 17 142
imp 30713 30714
imp 30700 30715
imp 2584 29898
imp 30717 89
imp 30718 89
all 30719
imp 30720 89
= 2597 127
imp 30722 89
all 30723
imp 30724 89
imp 30725 89
imp 2596 30726
imp 2595 30727
imp 30728 89
imp 30721 30729
imp 30730 89
imp 30731 89
imp 2553 30732
imp 30733 89
imp 30734 89
imp 2551 30735
imp 30736 89
imp 16438 1610
imp 30737 30738
all 30739
= 142 5
imp 16516 30741
imp 28841 30742
all 30743
all 30744
= 1058 810
imp 30746 89
imp 8500 30747
imp 30748 89
imp 30749 89
all 30750
imp 30751 89
= 6600 127
imp 30753 89
all 30754
imp 30755 89
imp 30756 89
imp 5677 30757
imp 6599 30758
imp 30759 89
imp 30752 30760
imp 30761 89
imp 30762 89
imp 8042 30763
imp 30764 89
imp 30765 89
imp 8485 30766
imp 30767 89
imp 16580 1610
imp 30768 30769
all 30770
all 30771
all 30772
imp 8619 1543
imp 30774 89
imp 30775 89
all 30776
imp 30777 89
= 6707 127
imp 30779 89
all 30780
imp 30781 89
imp 30782 89
imp 1553 30783
imp 6706 30784
imp 30785 89
imp 30778 30786
imp 30787 89
imp 30788 89
imp 1510 30789
imp 30790 89
imp 30791 89
imp 8604 30792
imp 30793 89
imp 8691 1610
imp 30794 30795
all 30796
all 30797
all 30798
all 30799
spec 1617 255 4982
spec 30800 142 30801
spec 30773 5 30802
spec 30745 1 30803
spec 30740 127 30804
spec 30716 17 30805
mp 1609 30806 4982
mp 1570 30807 4982
mp 7670 4982 30808
intro 30809
gen 30810
mp 2705 4982 30811
intro 30812
dne 30813
intro 30814
gen 30815
intro 30816
gen 30817
gen 30818
gen 30819
gen 30820
mp 2713 30687 30821
intro 30822
spec 228 17 21646
imp 27417 123
imp 16519 30825
imp 3361 30826
imp 2596 30827
imp 1553 30828
imp 3184 30829
imp 8538 2586
imp 30831 89
imp 30832 89
all 30833
imp 30834 89
imp 2596 6605
imp 6599 30836
imp 30837 89
imp 30835 30838
imp 30839 89
imp 30840 89
imp 5541 30841
imp 30842 89
imp 30843 89
imp 8523 30844
imp 30845 89
imp 30846 89
all 30847
imp 30848 89
imp 27639 123
imp 16583 30850
imp 30849 30851
imp 3273 30852
imp 2524 30853
imp 6498 30854
all 30855
imp 8656 3263
imp 30857 89
imp 30858 89
all 30859
imp 30860 89
imp 3273 6712
imp 6706 30862
imp 30863 89
imp 30861 30864
imp 30865 89
imp 30866 89
imp 5625 30867
imp 30868 89
imp 30869 89
imp 8642 30870
imp 30871 89
imp 30872 89
all 30873
imp 30874 89
imp 24672 123
imp 6726 30876
imp 30875 30877
imp 1234 30878
imp 2596 30879
imp 6640 30880
all 30881
all 30882
imp 8793 1588
imp 30884 89
imp 30885 89
all 30886
imp 30887 89
imp 30888 8835
imp 30889 89
imp 30890 89
imp 2425 30891
imp 30892 89
imp 30893 89
imp 8779 30894
imp 30895 89
imp 30896 89
all 30897
imp 30898 89
imp 10070 2475
imp 30899 30900
imp 1234 30901
imp 1387 30902
imp 8713 30903
all 30904
all 30905
all 30906
spec 2484 673 4982
spec 30907 127 30908
spec 30883 255 30909
spec 30856 1 30910
spec 30830 17 30911
mp 2522 30912 4982
mp 1387 30913 4982
mp 2524 30914 4982
mp 2687 30915 4982
mp 2616 30916 4982
imp 2536 480
imp 2515 30918
all 30919
imp 30920 89
imp 2416 30921
imp 30922 89
imp 30923 89
imp 2536 30924
imp 30925 89
imp 30926 2536
imp 3177 2044
all 30928
imp 30929 89
imp 480 30930
imp 30931 89
imp 30932 89
imp 2515 30933
imp 30934 89
imp 30935 2515
all 30936
spec 2312 255 4982
spec 30937 142 30938
spec 30927 127 30939
mp 2545 30940 4982
mp 2528 30917 30941
mp 476 30824 30942
imp 6459 2634
imp 30944 89
imp 30945 89
all 30946
imp 30947 89
imp 30948 3350
imp 30949 89
imp 30950 89
imp 4244 30951
imp 30952 89
imp 30953 89
imp 6445 30954
imp 30955 89
imp 30956 89
all 30957
imp 30958 89
imp 30959 722
imp 2892 548
all 30961
all 30960
imp 30962 30963
imp 30963 30962
imp 30965 89
imp 30964 30966
imp 9767 2416
all 30968
imp 6590 2586
imp 30970 89
imp 30971 89
all 30972
imp 30973 89
imp 30974 30838
imp 30975 89
imp 30976 89
imp 5645 30977
imp 30978 89
imp 30979 89
imp 6560 30980
imp 30981 89
imp 30982 89
all 30983
imp 30984 89
imp 30985 123
all 30986
imp 30969 30987
imp 30987 30969
imp 30989 89
imp 30988 30990
imp 30991 89
imp 1553 30992
imp 3184 30993
spec 21687 127 21688
spec 30994 17 30995
mp 2522 30996 4982
mp 1387 30997 4982
mp 30964 4982 4982
intro 30999
intro 31000
mp 30967 30998 31001
intro 31002
dne 31003
imp 27648 27617
= 70 810
imp 31006 89
all 31007
imp 31008 89
imp 3177 592
imp 6491 31010
all 31011
imp 31012 89
imp 27271 31013
imp 31014 89
imp 31015 89
imp 31009 31016
imp 31017 89
imp 31018 25285
all 31019
= 70 1249
imp 31021 89
all 31022
imp 31023 89
imp 6633 2494
all 31025
imp 31026 89
imp 2493 31027
imp 31028 89
imp 31029 89
imp 31024 31030
imp 31031 89
imp 31032 25295
all 31033
all 31034
spec 2506 673 4982
spec 31035 255 31036
spec 31020 142 31037
spec 31005 1 31038
mp 27624 31039 4982
imp 2584 2515
imp 16583 8894
all 31042
all 31041
imp 31044 31043
imp 31043 31044
imp 31046 89
imp 31045 31047
imp 9818 3177
all 31049
imp 16635 123
all 31051
imp 31050 31052
imp 31052 31050
imp 31054 89
imp 31053 31055
imp 31056 89
imp 3273 31057
imp 6498 31058
imp 9870 592
all 31060
imp 10070 123
all 31062
imp 31061 31063
imp 31063 31061
imp 31065 89
imp 31064 31066
imp 31067 89
imp 1702 31068
imp 6640 31069
all 31070
spec 2389 680 4982
spec 31071 673 31072
spec 31059 127 31073
mp 3184 31074 4982
mp 2596 31075 4982
mp 31046 4982 4982
intro 31077
intro 31078
mp 31048 31076 31079
intro 31080
dne 31081
imp 28885 5671
imp 31083 89
imp 31084 89
all 31085
imp 31086 89
imp 31087 16572
imp 31088 89
imp 31089 89
imp 25805 31090
imp 31091 89
imp 31092 89
imp 28871 31093
imp 31094 89
imp 31095 89
all 31096
imp 31097 89
imp 29002 8079
imp 31099 89
imp 31100 89
all 31101
imp 31102 89
imp 31103 16624
imp 31104 89
imp 31105 89
imp 25366 31106
imp 31107 89
imp 31108 89
imp 28988 31109
imp 31110 89
imp 31111 89
all 31112
imp 31113 89
imp 16635 15386
imp 31114 31115
imp 8793 8171
imp 31117 89
imp 31118 89
all 31119
imp 31120 89
imp 31121 17361
imp 31122 89
imp 31123 89
imp 8318 31124
imp 31125 89
imp 31126 89
imp 8779 31127
imp 31128 89
imp 31129 89
all 31130
imp 31131 89
imp 17372 119
imp 31132 31133
all 31134
imp 17423 2359
imp 31136 89
imp 31137 89
all 31138
imp 31139 89
imp 31140 10191
imp 31141 89
imp 31142 89
imp 1351 31143
imp 31144 89
imp 31145 89
imp 17409 31146
imp 31147 89
imp 31148 89
all 31149
imp 31150 89
imp 10202 119
imp 31151 31152
all 31153
all 31154
spec 2411 777 4982
spec 31155 680 31156
spec 31135 142 31157
spec 31116 1 31158
mp 31098 31159 4982
mp 16583 31160 4982
spec 107 142 4982
subst 13086 142 1 31161 31162
intro 31163
gen 31164
mp 31043 31082 31165
spec 31041 1 31166
mp 2892 31167 4982
mp 2536 31040 31168
imp 2584 2536
imp 6590 3263
imp 31171 89
imp 31172 89
all 31173
imp 31174 89
imp 31175 28911
imp 31176 89
imp 31177 89
imp 4388 31178
imp 31179 89
imp 31180 89
imp 6560 31181
imp 31182 89
imp 31183 89
all 31184
imp 31185 89
imp 31186 8894
all 31187
all 31170
imp 31189 31188
imp 31188 31189
imp 31191 89
imp 31190 31192
imp 9818 2515
all 31194
imp 29941 89
all 31196
imp 31197 89
imp 31198 123
all 31199
imp 31195 31200
imp 31200 31195
imp 31202 89
imp 31201 31203
imp 31204 89
imp 2596 31205
imp 6498 31206
spec 31071 255 31072
spec 31207 127 31208
mp 3184 31209 4982
mp 2524 31210 4982
mp 31191 4982 4982
intro 31212
intro 31213
mp 31193 31211 31214
intro 31215
dne 31216
imp 28919 89
all 31218
imp 31219 89
imp 17285 5671
imp 31221 89
imp 31222 89
all 31223
imp 31224 89
imp 31225 29033
imp 31226 89
imp 31227 89
imp 25805 31228
imp 31229 89
imp 31230 89
imp 17269 31231
imp 31232 89
imp 31233 89
all 31234
imp 31235 89
imp 31198 8034
imp 31236 31237
imp 29147 89
all 31239
imp 31240 89
imp 8827 8079
imp 31242 89
imp 31243 89
all 31244
imp 31245 89
imp 31246 25388
imp 31247 89
imp 31248 89
imp 5123 31249
imp 31250 89
imp 31251 89
imp 8813 31252
imp 31253 89
imp 31254 89
all 31255
imp 31256 89
imp 31257 119
imp 31241 31258
all 31259
spec 31155 673 31156
spec 31260 127 31261
spec 31238 1 31262
mp 31220 31263 4982
mp 31186 31264 4982
subst 13086 127 1 31265 4982
intro 31266
gen 31267
mp 31188 31217 31268
spec 31170 1 31269
mp 2892 31270 4982
mp 2416 31169 31271
intro 31272
gen 31273
mp 30962 31004 31274
spec 30960 1 31275
mp 2687 31276 4982
mp 136 30943 31277
intro 31278
intro 31279
intro 31280
intro 31281
intro 31282
intro 31283
intro 31284
intro 31285
intro 31286
gen 31287
gen 31288
gen 31289
gen 31290
gen 31291
gen 31292
gen 31293
mp 2703 30823 31294
intro 31295
mp 2496 4982 4982
intro 31297
intro 31298
mp 2498 27326 31299
intro 31300
dne 31301
spec 2495 1 31302
mp 658 31303 4982
mp 592 31304 4982
intro 31305
intro 31306
intro 31307
gen 31308
gen 31309
gen 31310
gen 31311
mp 2507 31296 31312
intro 31313
imp 3066 136
imp 1279 658
all 31316
all 31315
imp 31317 31318
imp 31318 31317
imp 31320 89
imp 31319 31321
imp 3659 548
all 31323
imp 16253 123
all 31325
imp 31324 31326
imp 31326 31324
imp 31328 89
imp 31327 31329
imp 31330 89
imp 1387 31331
imp 3573 31332
spec 7889 17 7890
spec 31333 5 31334
mp 2423 31335 4982
mp 1234 31336 4982
mp 31319 4982 4982
intro 31338
intro 31339
mp 31322 31337 31340
intro 31341
dne 31342
imp 27244 27179
spec 934 142 9564
spec 31344 127 31345
imp 2439 2416
imp 16441 722
all 31348
all 31347
imp 31350 31349
imp 31349 31350
imp 31352 89
imp 31351 31353
imp 7877 2536
all 31355
imp 16519 123
all 31357
imp 31356 31358
imp 31358 31356
imp 31360 89
imp 31359 31361
imp 31362 89
imp 2524 31363
imp 2522 31364
imp 9767 592
all 31366
imp 6619 123
all 31368
imp 31367 31369
imp 31369 31367
imp 31371 89
imp 31370 31372
imp 31373 89
imp 1702 31374
imp 3184 31375
all 31376
spec 2389 255 4982
spec 31377 142 31378
spec 31365 17 31379
mp 3573 31380 4982
mp 1553 31381 4982
mp 31352 4982 4982
intro 31383
intro 31384
mp 31354 31382 31385
intro 31386
dne 31387
imp 24119 2586
imp 31389 89
imp 31390 89
all 31391
imp 31392 89
imp 31393 2605
imp 31394 89
imp 31395 89
imp 21823 31396
imp 31397 89
imp 31398 89
imp 24105 31399
imp 31400 89
imp 31401 89
all 31402
imp 31403 89
imp 28637 3263
imp 31405 89
imp 31406 89
all 31407
imp 31408 89
imp 31409 3282
imp 31410 89
imp 31411 89
imp 22638 31412
imp 31413 89
imp 31414 89
imp 28622 31415
imp 31416 89
imp 31417 89
all 31418
imp 31419 89
imp 16519 8034
imp 31420 31421
imp 8538 5671
imp 31423 89
imp 31424 89
all 31425
imp 31426 89
imp 31427 16572
imp 31428 89
imp 31429 89
imp 5669 31430
imp 31431 89
imp 31432 89
imp 8523 31433
imp 31434 89
imp 31435 89
all 31436
imp 31437 89
imp 16583 119
imp 31438 31439
all 31440
imp 6726 119
imp 16616 31442
all 31443
all 31444
spec 2411 673 4982
spec 31445 255 31446
spec 31441 127 31447
spec 31422 1 31448
mp 31404 31449 4982
mp 16441 31450 4982
spec 107 127 4982
subst 8894 127 1 31451 31452
intro 31453
gen 31454
mp 31349 31388 31455
spec 31347 1 31456
mp 1279 31457 4982
mp 548 31346 31458
mp 7716 31459 4982
intro 31460
gen 31461
mp 31317 31343 31462
spec 31315 1 31463
mp 2474 31464 4982
intro 31465
intro 31466
intro 31467
intro 31468
intro 31469
intro 31470
gen 31471
gen 31472
gen 31473
gen 31474
gen 31475
mp 2485 31314 31476
intro 31477
imp 2853 2634
imp 31479 89
imp 31480 89
all 31481
imp 31482 89
imp 31483 3024
imp 31484 89
imp 31485 89
imp 2822 31486
imp 31487 89
imp 31488 89
imp 2821 31489
imp 31490 89
imp 31491 28402
imp 24684 31492
= 19220 680
imp 31494 89
imp 17815 31495
imp 31496 89
imp 31497 89
all 31498
imp 31499 89
= 2597 142
imp 31501 89
all 31502
imp 31503 89
imp 31504 89
imp 2596 31505
imp 2595 31506
imp 31507 89
imp 31500 31508
imp 31509 89
imp 31510 89
imp 24687 31511
imp 31512 89
imp 31513 89
imp 17804 31514
imp 31515 89
imp 16438 28416
imp 31516 31517
all 31518
imp 17182 28820
imp 31520 89
imp 31521 89
all 31522
imp 31523 89
imp 31524 28833
imp 31525 89
imp 31526 89
imp 17168 31527
imp 31528 89
imp 31529 89
imp 17167 31530
imp 31531 89
imp 16516 25351
imp 31532 31533
all 31534
all 31535
spec 30773 127 30802
spec 31536 5 31537
spec 31519 17 31538
spec 31493 1 31539
mp 24661 31540 4982
mp 2452 31541 4982
mp 19569 4982 31542
intro 31543
gen 31544
mp 2454 4982 31545
intro 31546
dne 31547
mp 37 4982 31548
intro 31549
gen 31550
mp 2405 4982 31551
intro 31552
dne 31553
intro 31554
intro 31555
gen 31556
gen 31557
gen 31558
gen 31559
mp 2412 31478 31560
intro 31561
imp 1224 480
all 31563
imp 4316 136
all 31565
imp 31564 31566
imp 31566 31564
imp 31568 89
imp 31567 31569
imp 31570 89
imp 207 31571
imp 1427 31572
imp 1279 480
all 31574
imp 4189 136
all 31576
imp 31575 31577
imp 31577 31575
imp 31579 89
imp 31578 31580
imp 31581 89
imp 207 31582
imp 1248 31583
all 31584
spec 2346 17 4982
spec 31585 1 31586
spec 31573 5 31587
mp 1480 31588 10895
mp 1702 31589 4982
intro 31590
intro 31591
gen 31592
gen 31593
gen 31594
mp 2390 31562 31595
intro 31596
imp 2439 2358
all 31598
imp 8077 548
all 31600
imp 31601 11065
imp 11065 31601
imp 31603 89
imp 31602 31604
imp 31605 89
imp 1598 31606
imp 31599 31607
imp 1387 31608
imp 1552 31609
imp 3050 1587
all 31611
imp 8169 2416
all 31613
imp 31614 8360
imp 8360 31614
imp 31616 89
imp 31615 31617
imp 31618 89
imp 2902 31619
imp 31612 31620
imp 1553 31621
imp 2511 31622
all 31623
imp 2668 1280
all 31625
imp 8295 658
all 31627
imp 31628 13604
imp 13604 31628
imp 31630 89
imp 31629 31631
imp 31632 89
imp 2602 31633
imp 31626 31634
imp 1234 31635
imp 2595 31636
all 31637
all 31638
all 24762
imp 3308 658
all 31641
imp 31642 1329
imp 1329 31642
imp 31644 89
imp 31643 31645
imp 31646 89
imp 3279 31647
imp 31640 31648
imp 1234 31649
imp 3272 31650
all 31651
all 31652
all 31653
spec 1342 142 4982
spec 31654 127 31655
spec 31639 17 31656
spec 31624 5 31657
spec 31610 1 31658
mp 1248 31659 4982
mp 1234 31660 4982
imp 2439 2359
imp 31662 89
imp 31663 89
all 31664
imp 31665 89
imp 31666 2463
imp 31667 89
imp 31668 89
imp 1351 31669
imp 31670 89
imp 31671 89
imp 2424 31672
imp 31673 89
imp 31674 31599
imp 3063 31612
all 31676
imp 16412 31626
all 31678
all 31679
spec 1449 142 4982
spec 31680 17 31681
spec 31677 5 31682
spec 31675 1 31683
mp 2332 31684 4982
mp 1282 31661 31685
imp 31674 2462
imp 3063 2904
all 31688
imp 16412 16403
all 31690
all 31691
spec 1454 142 4982
spec 31692 17 31693
spec 31689 5 31694
spec 31687 1 31695
mp 2332 31696 4982
mp 1248 31697 4982
mp 1234 31698 4982
mp 1288 31686 31699
mp 1330 4982 4982
intro 31701
intro 31702
mp 1333 31700 31703
intro 31704
dne 31705
mp 1325 31706 4982
mp 1329 4982 31707
intro 31708
gen 31709
mp 2334 4982 31710
intro 31711
dne 31712
intro 31713
gen 31714
intro 31715
mp 2338 4982 31716
spec 7787 1 7788
imp 4836 592
all 31719
mp 1331 4982 4982
intro 31721
intro 31722
mp 1333 31700 31723
intro 31724
dne 31725
imp 31674 89
all 31727
imp 31728 89
imp 3066 8894
spec 31730 5 4982
spec 31727 1 4982
mp 2332 31732 4982
intro 31733
mp 31729 31731 31734
mp 1329 31726 31735
mp 1325 4982 31736
intro 31737
gen 31738
mp 2334 4982 31739
intro 31740
dne 31741
mp 31720 4982 31742
intro 31743
gen 31744
mp 7759 31718 31745
intro 31746
dne 31747
intro 31748
mp 2339 31717 31749
intro 31750
intro 31751
intro 31752
gen 31753
gen 31754
gen 31755
mp 2347 31597 31756
intro 31757
mp 592 4982 4982
intro 31759
intro 31760
mp 2051 4982 31761
intro 31762
dne 31763
intro 31764
gen 31765
gen 31766
gen 31767
mp 2313 31758 31768
intro 31769
imp 11149 7651
imp 22099 2303
all 31772
spec 2306 5 4982
spec 31773 5 31774
spec 31771 1 31775
mp 11040 31776 11087
gen 31777
gen 31778
mp 2309 31770 31779
intro 31780
= 25 276
imp 31782 89
all 31783
imp 31784 89
imp 31785 2303
all 31786
all 31787
imp 2306 31788
all 31789
imp 22120 2303
all 31791
all 31792
ind 2306
imp 592 1982
all 31795
imp 31796 89
imp 92 31797
imp 31798 89
imp 31799 89
imp 480 31800
imp 31801 89
spec 2301 1 4982
imp 10958 89
all 31804
imp 31805 89
imp 592 592
imp 480 31807
all 31808
imp 31809 89
imp 31806 31810
imp 31811 89
imp 31812 89
imp 927 31813
imp 31814 89
mp 22120 24418 4982
subst 2025 5 0 31816 6752
spec 1990 1 4982
subst 31815 0 5 31817 31818
mp 31802 31803 31819
intro 31820
intro 31821
gen 31822
gen 31823
mp 31793 31794 31824
imp 1233 3823
= 2008 17
imp 31827 89
all 31828
imp 31829 89
imp 31830 89
imp 599 31831
imp 31832 89
imp 654 31833
imp 31834 89
imp 31826 31835
imp 31836 89
imp 31837 89
all 31838
spec 2042 1 4982
spec 2041 5 31840
imp 2294 89
all 31842
imp 31843 89
imp 2176 89
all 31845
imp 12135 2303
imp 22345 2303
all 31848
spec 31849 1 4982
spec 31847 17 31850
= 7 253
imp 31852 89
all 31853
imp 31854 89
spec 464 1 4982
spec 463 127 31856
= 128 253
imp 31858 89
all 31859
imp 31860 89
imp 722 201
imp 2274 31862
spec 9501 17 9502
spec 31863 276 31864
mp 31834 4982 4982
intro 31866
intro 31867
mp 31836 4982 31868
intro 31869
dne 31870
mp 654 31871 16051
mp 599 4982 4982
intro 31873
intro 31874
mp 31832 31872 31875
intro 31876
dne 31877
mp 599 31865 31878
mp 31861 31879 4982
mp 31855 31857 31880
mp 544 31851 31881
imp 7678 89
all 31883
imp 31884 89
spec 31883 1 4982
= 17 127
imp 1509 31887
+ 1283 127
= 31889 142
imp 31890 89
all 31891
imp 31892 89
imp 31893 89
imp 2216 31894
imp 31895 89
imp 3382 31896
imp 31897 89
imp 31888 31898
imp 31899 89
imp 2416 480
imp 658 31901
all 31902
imp 31903 89
imp 548 31904
imp 31905 89
imp 31906 89
imp 592 31907
imp 31908 89
imp 31909 7678
imp 31900 31910
= 5 142
imp 2523 31912
+ 1554 17
= 31914 255
imp 31915 89
all 31916
imp 31917 89
imp 31918 89
imp 770 31919
imp 31920 89
imp 7233 31921
imp 31922 89
imp 31913 31923
imp 31924 89
imp 592 30918
all 31926
imp 31927 89
imp 2416 31928
imp 31929 89
imp 31930 89
imp 480 31931
imp 31932 89
imp 2536 31901
all 31934
imp 31935 89
imp 548 31936
imp 31937 89
imp 31938 89
imp 2416 31939
imp 31940 89
imp 31933 31941
imp 31925 31942
all 31943
imp 2552 2269
+ 2861 17
= 31946 127
imp 31947 89
all 31948
imp 31949 89
imp 31950 89
imp 1011 31951
imp 31952 89
imp 5814 31953
imp 31954 89
imp 31945 31955
imp 31956 89
imp 592 25284
all 31958
imp 31959 89
imp 2536 31960
imp 31961 89
imp 31962 89
imp 480 31963
imp 31964 89
imp 2515 2053
all 31966
imp 31967 89
imp 592 31968
imp 31969 89
imp 31970 89
imp 2536 31971
imp 31972 89
imp 31965 31973
imp 31957 31974
all 31975
all 31976
spec 2299 127 4982
spec 31977 17 31978
spec 31944 5 31979
spec 31911 1 31980
mp 2286 31981 4982
mp 2176 31982 4982
mp 2294 31886 31983
intro 31984
mp 31885 4982 31985
intro 31986
gen 31987
mp 31846 31882 31988
intro 31989
dne 31990
mp 31844 4982 31991
intro 31992
gen 31993
mp 31839 31841 31994
intro 31995
dne 31996
mp 2303 4982 31997
intro 31998
subst 31815 0 5 11376 31818
mp 31802 31803 32000
intro 32001
mp 2303 4982 32002
intro 32003
mp 1702 31999 32004
intro 32005
dne 32006
intro 32007
gen 32008
gen 32009
intro 32010
gen 32011
mp 31790 31825 32012
mp 2307 31781 32013
intro 32014
imp 548 31901
all 32016
imp 32017 89
imp 548 32018
imp 32019 89
imp 32020 89
imp 658 32021
imp 32022 89
imp 32023 7678
imp 592 31901
all 32025
imp 32026 89
imp 548 32027
imp 32028 89
imp 32029 89
imp 480 32030
imp 32031 89
imp 7662 32032
all 32033
spec 2064 17 4982
spec 32034 127 32035
spec 32024 1 32036
+ 142 1283
= 2102 32038
imp 32039 89
all 32040
imp 32041 89
imp 32042 89
all 32043
imp 32044 89
+ 142 27128
+ 255 1554
= 32046 32047
imp 32048 89
all 32049
imp 32050 89
imp 32051 89
all 32052
imp 32053 89
imp 31909 32023
imp 32054 32055
+ 255 27418
+ 127 2861
= 32057 32058
imp 32059 89
all 32060
imp 32061 89
imp 32062 89
all 32063
imp 32064 89
imp 548 30918
all 32066
imp 32067 89
imp 2416 32068
imp 32069 89
imp 32070 89
imp 658 32071
imp 32072 89
imp 32073 31933
imp 32065 32074
all 32075
+ 142 26931
+ 127 2597
= 32077 32078
imp 32079 89
all 32080
imp 32081 89
imp 32082 89
all 32083
imp 32084 89
imp 658 25284
all 32086
imp 32087 89
imp 2536 32088
imp 32089 89
imp 32090 89
imp 592 32091
imp 32092 89
imp 32093 31965
imp 32085 32094
all 32095
all 32096
spec 2181 127 4982
spec 32097 5 32098
spec 32076 17 32099
spec 32056 1 32100
imp 1509 2006
+ 1283 5
= 32103 142
imp 32104 89
all 32105
imp 32106 89
imp 32107 89
imp 2226 32108
imp 32109 89
imp 3382 32110
imp 32111 89
imp 32102 32112
imp 32113 89
+ 17 27128
= 32115 32047
imp 32116 89
all 32117
imp 32118 89
imp 32119 89
all 32120
imp 32121 89
imp 32114 32122
imp 1415 5576
= 2027 255
imp 32125 89
all 32126
imp 32127 89
imp 32128 89
imp 249 32129
imp 32130 89
imp 437 32131
imp 32132 89
imp 32124 32133
imp 32134 89
+ 673 450
= 2080 32136
imp 32137 89
all 32138
imp 32139 89
imp 32140 89
all 32141
imp 32142 89
imp 32135 32143
all 32144
spec 2267 17 4982
spec 32145 127 32146
spec 32123 5 32147
mp 2286 32148 4982
mp 32045 32101 32149
mp 2176 32150 4982
mp 2168 32037 32151
intro 32152
intro 32153
gen 32154
gen 32155
gen 32156
gen 32157
mp 2300 32015 32158
intro 32159
imp 3107 89
all 32161
imp 28288 89
all 32163
imp 32164 89
imp 437 32165
imp 32166 89
imp 1784 32167
imp 32168 89
imp 32169 89
all 32170
imp 32171 89
spec 2211 17 4982
spec 32172 5 32173
+ 255 1428
= 2125 32175
imp 32176 89
all 32177
imp 32178 89
imp 32179 89
all 32180
imp 32181 89
spec 32180 1 4982
+ 5 70
* 17 0
+ 127 32185
= 32184 32186
spec 2259 0 4982
= 2080 1
+ 163 17
= 32190 1
+ 142 16422
= 1 32192
= 32192 1
add0 127
law 32195
= 32192 143
mul0 17
law 32198
refl 32186
law 32200
subst 32197 32185 0 32199 32201
subst 32194 17859 127 32196 32202
subst 32193 32186 127 32203 32201
imp 1233 7670
+ 450 17
= 32206 142
imp 32207 89
all 32208
imp 32209 89
imp 32210 89
imp 827 32211
imp 32212 89
imp 654 32213
imp 32214 89
imp 32205 32215
imp 32216 89
imp 28379 89
imp 1350 5576
+ 1428 5
= 32220 255
imp 32221 89
all 32222
imp 32223 89
imp 32224 89
imp 2186 32225
imp 32226 89
imp 540 32227
imp 32228 89
imp 32219 32229
imp 32230 89
imp 32231 3097
imp 32218 32232
= 11067 673
imp 32234 89
imp 24375 32235
imp 32236 89
imp 32237 89
all 32238
imp 32239 89
imp 3382 32240
imp 32241 89
imp 1572 32242
imp 32243 89
imp 1509 2417
= 32103 673
imp 32246 89
all 32247
imp 32248 89
imp 32249 89
imp 2226 32250
imp 32251 89
imp 3382 32252
imp 32253 89
imp 32245 32254
imp 32255 89
imp 32256 2228
imp 32244 32257
all 32258
= 2187 680
imp 32260 89
imp 2186 32261
imp 32262 89
imp 32263 89
all 32264
imp 32265 89
imp 654 32266
imp 32267 89
imp 1417 32268
imp 32269 89
imp 1233 3567
= 2008 680
imp 32272 89
all 32273
imp 32274 89
imp 32275 89
imp 599 32276
imp 32277 89
imp 654 32278
imp 32279 89
imp 32271 32280
imp 32281 89
= 1992 673
imp 32282 32283
imp 32270 32284
all 32285
all 32286
spec 2255 127 4982
spec 32287 17 32288
spec 32259 1 32289
spec 32233 5 32290
mp 3107 32291 4982
mp 32217 32292 4982
subst 32191 127 32186 32204 32293
+ 1379 5
= 1 32190
= 32190 42
refl 2027
law 32298
subst 32297 70 1379 19259 32299
subst 32296 2027 32295 32300 32299
+ 5 1379
spec 19193 1379 19194
= 2080 25
refl 32184
law 32305
subst 32304 70 1379 19259 32306
subst 32189 32302 32295 32303 32307
subst 32189 32295 2027 32301 32308
subst 32189 2027 32186 32294 32309
mp 32187 32188 32310
intro 32311
mp 2261 32183 32312
intro 32313
mp 32182 4982 32314
intro 32315
gen 32316
mp 32162 32174 32317
intro 32318
dne 32319
intro 32320
gen 32321
gen 32322
gen 32323
mp 2268 32160 32324
intro 32325
= 11010 255
imp 32327 89
imp 2226 32328
imp 32329 89
imp 32330 89
all 32331
imp 32332 89
imp 540 32333
imp 32334 89
imp 1351 32335
imp 32336 89
imp 32231 2191
imp 32337 32338
imp 540 32339
imp 32256 2231
imp 32244 32341
imp 3382 32342
all 32343
imp 32283 89
imp 599 32345
imp 32346 89
imp 32282 32347
imp 32270 32348
imp 654 32349
all 32350
all 32351
spec 2249 127 4982
spec 32352 17 32353
spec 32344 5 32354
spec 32340 1 32355
mp 654 32356 16051
mp 2198 32357 4982
mp 2019 32358 4982
mp 1993 4982 4982
intro 32360
intro 32361
mp 1995 32359 32362
intro 32363
dne 32364
mp 1993 4982 32365
intro 32366
= 619 1
mp 2007 4982 4982
intro 32369
intro 32370
mp 2018 4982 32371
intro 32372
dne 32373
mp 1233 32374 4982
= 619 13
= 529 1379
subst 32377 17 0 4982 27304
subst 11091 3135 0 28339 32378
refl 1992
law 32380
subst 32376 69 0 32379 32381
subst 32368 2 1 15627 32382
subst 32368 1 127 32375 32383
mp 1993 4982 32384
intro 32385
mp 1234 32367 32386
intro 32387
dne 32388
intro 32389
intro 32390
gen 32391
gen 32392
gen 32393
gen 32394
mp 2256 32326 32395
intro 32396
mp 654 28368 4982
= 619 142
imp 32399 89
imp 2274 32400
imp 32401 89
= 2275 255
imp 32403 89
all 32404
imp 32405 89
imp 32406 89
imp 2274 32407
imp 32408 89
imp 2216 32404
imp 32410 89
+ 2917 1
= 32412 673
imp 32413 89
imp 24375 32414
imp 32415 89
imp 2269 89
imp 5869 32417
= 27110 673
imp 32419 89
imp 24375 32420
imp 32421 89
imp 30741 2233
imp 32423 89
imp 32422 32424
imp 28397 32425
spec 28422 1 28469
spec 32426 17 32427
mp 28392 32428 4982
mp 32411 32429 4982
mp 2269 4982 4982
intro 32431
intro 32432
mp 32418 32430 32433
intro 32434
dne 32435
subst 32416 5 17 32436 4982
intro 32437
mp 2216 4982 4982
mp 32403 32439 4982
intro 32440
mp 32411 32438 32441
mp 2222 4982 32442
intro 32443
gen 32444
mp 32405 4982 32445
intro 32446
dne 32447
intro 32448
mp 32406 4982 4982
intro 32450
intro 32451
mp 32408 4982 32452
intro 32453
dne 32454
mp 32406 32449 32455
intro 32456
mp 2274 4982 4982
intro 32458
intro 32459
mp 32408 4982 32460
intro 32461
dne 32462
mp 2274 32457 32463
intro 32464
imp 1350 31912
imp 540 32409
imp 32467 89
imp 32466 32468
mp 32467 4982 4982
intro 32470
intro 32471
mp 32469 4982 32472
intro 32473
dne 32474
mp 540 32475 4982
mp 32409 32465 32476
intro 32477
mp 2188 32478 28510
intro 32479
mp 2186 32480 28518
intro 32481
mp 2191 32482 4982
mp 32402 4982 32483
intro 32484
gen 32485
mp 2193 32398 32486
intro 32487
dne 32488
intro 32489
intro 32490
intro 32491
gen 32492
gen 32493
gen 32494
gen 32495
mp 2250 32397 32496
intro 32497
spec 518 142 4982
imp 3425 441
imp 19946 32500
spec 7808 183 7809
spec 32501 142 32502
imp 112 375
spec 190 0 4982
spec 32504 17 32505
mp 13512 32506 13514
mp 19879 32503 32507
intro 32439
intro 32509
mp 2221 4982 32510
intro 32511
dne 32512
mp 2216 32508 32513
mp 3382 32499 32514
= 142 17
imp 1610 89
imp 32516 32517
imp 32518 89
= 254 6
imp 32520 89
all 32521
imp 32522 89
* 208 142
+ 32524 127
= 32525 673
imp 32526 89
imp 32523 32527
imp 32528 89
* 208 17
+ 32530 5
= 32531 673
imp 32532 89
imp 188 32533
imp 32534 89
= 128 255
imp 32536 89
all 32537
imp 32538 89
imp 7157 15386
imp 13086 32540
spec 229 142 4982
spec 32541 17 32542
* 6 127
+ 32544 17
= 32545 680
+ 58 142
= 32547 680
imp 32548 544
imp 32546 32549
imp 10871 32550
+ 3837 127
= 32552 777
+ 3956 255
= 32554 777
imp 32555 219
imp 32553 32556
imp 22151 32557
all 32558
= 3396 253
imp 32560 89
all 32561
imp 32562 89
+ 18757 142
= 32564 810
= 282 810
imp 32566 219
imp 32565 32567
imp 32563 32568
all 32569
all 32570
= 262 1249
= 265 1249
imp 32573 219
imp 32572 32574
imp 260 32575
all 32576
all 32577
all 32578
= 262 1511
= 265 1511
imp 32581 219
imp 32580 32582
imp 260 32583
all 32584
all 32585
all 32586
all 32587
spec 274 673 4982
spec 32588 1 32589
spec 32579 5 32590
spec 32571 127 32591
spec 32559 17 32592
spec 32551 142 32593
mp 188 32594 4982
mp 32532 32595 4982
mp 32526 32596 4982
mp 11065 32543 32597
= 3396 183
imp 32599 89
all 32600
imp 32601 89
* 6 255
+ 32603 142
= 32604 680
+ 58 17
= 32606 680
imp 32607 7157
imp 32605 32608
imp 32602 32609
= 5976 276
imp 32611 89
all 32612
imp 32613 89
+ 3837 255
= 32615 777
+ 3956 127
= 32617 777
imp 32618 219
imp 32616 32619
imp 32614 32620
all 32621
= 6088 253
imp 32623 89
all 32624
imp 32625 89
+ 18757 673
= 32627 810
imp 32628 32567
imp 32626 32629
all 32630
all 32631
spec 32579 127 32590
spec 32632 5 32633
spec 32622 142 32634
spec 32610 17 32635
mp 32523 32636 4982
mp 32526 32637 4982
mp 32532 32638 4982
mp 32539 32598 32639
mp 32516 4982 32640
+ 32524 5
= 32525 32642
= 19128 42
imp 32644 32516
= 17023 13
imp 32646 28416
all 32647
spec 46 127 4982
spec 32648 5 32649
spec 32645 32524 32650
= 32604 1
= 32545 32606
subst 2417 142 17 32640 26582
refl 32531
law 32655
subst 32653 17 142 32654 32656
= 1 32545
subst 32658 32531 673 4982 32656
subst 21251 32531 32642 32657 32659
subst 32652 673 32642 32660 4982
mp 32643 32651 32661
mp 1610 32641 32662
intro 32663
intro 32664
mp 32532 4982 4982
intro 32666
intro 32667
mp 32534 4982 32668
intro 32669
dne 32670
mp 32532 32665 32671
intro 32672
mp 188 4982 4982
intro 32674
intro 32675
mp 32534 4982 32676
intro 32677
dne 32678
mp 188 32673 32679
intro 32680
+ 1058 17
= 32682 680
imp 32683 89
imp 9498 32684
imp 32685 89
subst 32686 255 208 4982 4982
mp 32535 32681 32687
intro 32688
mp 32526 4982 4982
intro 32690
intro 32691
mp 32528 4982 32692
intro 32693
dne 32694
mp 32526 32689 32695
intro 32696
mp 32523 4982 4982
intro 32698
intro 32699
mp 32528 4982 32700
intro 32701
dne 32702
mp 32523 32697 32703
intro 32704
+ 19248 142
= 32706 680
imp 32707 89
imp 10699 32708
imp 32709 89
subst 32710 255 208 4982 4982
mp 32529 32705 32711
mp 32519 4982 32712
intro 32713
gen 32714
mp 27719 32515 32715
intro 32716
dne 32717
intro 32718
intro 32719
gen 32720
gen 32721
gen 32722
gen 32723
gen 32724
gen 32725
mp 2243 32498 32726
intro 32727
= 1992 142
imp 32729 89
imp 599 32730
imp 32731 89
imp 32732 89
all 32733
imp 32734 89
imp 32735 89
all 32736
imp 32737 89
imp 441 32738
spec 2004 5 4982
spec 32739 1 32740
mp 441 32741 9531
imp 32162 89
imp 2231 89
all 32744
imp 32745 89
imp 540 32746
imp 32747 89
imp 7008 32748
imp 32749 89
imp 32750 89
all 32751
imp 32752 89
spec 32751 5 4982
imp 2191 32337
imp 2231 32244
all 32756
imp 32347 32270
all 32758
all 32759
spec 2202 127 4982
spec 32760 17 32761
spec 32757 5 32762
spec 32755 1 32763
mp 1996 32764 4982
mp 2198 32754 32765
intro 32766
mp 32753 4982 32767
intro 32768
gen 32769
mp 1998 4982 32770
intro 32771
dne 32772
mp 32743 4982 32773
intro 32774
gen 32775
mp 2001 32742 32776
intro 32777
dne 32778
mp 2210 4982 32779
intro 32780
+ 4127 1
= 32782 17
imp 32783 89
imp 249 32784
imp 32785 89
imp 32786 89
all 32787
imp 32788 89
imp 441 32789
imp 32790 89
imp 1739 32791
imp 32792 89
spec 2208 0 4982
intro 9527
mp 1739 4982 32795
mp 441 16343 4982
mp 7481 32797 9644
intro 32798
dne 32799
intro 32800
mp 32790 32796 32801
intro 32802
mp 32793 32794 32803
intro 32804
mp 2210 4982 32805
intro 32806
mp 207 32781 32807
intro 32808
dne 32809
gen 32810
gen 32811
mp 2212 32728 32812
intro 32813
imp 201 441
imp 1902 32815
spec 7808 208 7809
spec 32816 17 32817
spec 32504 1 32505
mp 112 32819 9506
mp 375 32818 32820
mp 1995 4982 31875
intro 32822
dne 32823
mp 599 32821 32824
mp 654 7485 32825
mp 7480 32826 7615
intro 32827
dne 32828
intro 32829
mp 1417 4982 32830
spec 2192 1 4982
mp 1996 32832 4982
intro 32833
intro 32834
mp 2195 32831 32835
intro 32836
intro 32837
gen 32838
gen 32839
gen 32840
gen 32841
mp 2203 32814 32842
intro 32843
+ 127 69
+ 0 70
= 32845 32846
imp 32847 89
all 32848
imp 32849 89
imp 32850 89
all 32851
imp 32852 89
spec 2090 1 4982
spec 2089 5 32854
+ 142 69
= 32856 32846
imp 32857 89
all 32858
imp 32859 89
imp 32860 89
all 32861
imp 32862 89
+ 142 70
= 32845 32864
imp 32865 89
all 32866
imp 32867 89
imp 32868 89
all 32869
imp 32870 89
+ 142 163
+ 255 450
= 32872 32873
imp 32874 89
all 32875
imp 32876 89
imp 32877 89
all 32878
imp 32879 89
+ 255 163
+ 17 450
= 32881 32882
imp 32883 89
all 32884
imp 32885 89
imp 32886 89
all 32887
imp 32888 89
= 32872 32882
imp 32890 89
all 32891
imp 32892 89
imp 32893 89
all 32894
imp 32895 89
imp 32889 32896
imp 32880 32897
+ 255 2124
= 32899 2135
imp 32900 89
all 32901
imp 32902 89
imp 32903 89
all 32904
imp 32905 89
= 32899 2126
imp 32907 89
all 32908
imp 32909 89
imp 32910 89
all 32911
imp 32912 89
imp 2133 32913
imp 32906 32914
all 32915
spec 2122 1 4982
spec 2121 5 32917
spec 32916 17 32918
spec 32898 0 32919
+ 127 70
= 32856 32921
imp 32922 89
all 32923
imp 32924 89
imp 32925 89
all 32926
imp 32927 89
= 2080 32873
imp 32929 89
all 32930
imp 32931 89
imp 32932 89
all 32933
imp 32934 89
imp 32889 32935
spec 2145 1 4982
spec 2144 17 32937
spec 32936 5 32938
= 70 255
imp 32940 89
all 32941
imp 32942 89
+ 255 27128
+ 17 1554
= 32944 32945
imp 32946 89
all 32947
imp 32948 89
imp 32949 89
all 32950
imp 32951 89
imp 32952 32889
imp 32943 32953
= 450 673
imp 32955 89
all 32956
imp 32957 89
+ 127 27418
+ 17 2861
= 32959 32960
imp 32961 89
all 32962
imp 32963 89
imp 32964 89
all 32965
imp 32966 89
imp 32967 2133
imp 32958 32968
all 32969
spec 2155 1 4982
spec 2154 127 32971
spec 32970 17 32972
spec 32954 5 32973
mp 2165 4982 4982
intro 32975
intro 32976
mp 2167 4982 32977
intro 32978
dne 32979
mp 658 4982 4982
intro 32981
intro 32982
mp 2164 32980 32983
intro 32984
dne 32985
mp 658 32974 32986
mp 2101 32987 4982
mp 32928 32939 32988
mp 32871 32920 32989
spec 2158 1 4982
spec 2157 17 32991
mp 2167 4982 31761
intro 32993
dne 32994
mp 592 32992 32995
mp 32863 32990 32996
mp 32853 32855 32997
mp 480 4982 32998
mp 658 4982 32986
imp 2416 592
imp 548 33001
all 33002
imp 33003 89
imp 32943 33004
imp 33005 89
imp 33006 89
imp 2489 33007
mp 33006 4982 4982
intro 33009
intro 33010
mp 33008 4982 33011
intro 33012
dne 33013
mp 33003 4982 4982
intro 33015
intro 33016
mp 33005 33014 33017
intro 33018
dne 33019
spec 33002 1 33020
+ 255 69
= 33022 32846
imp 33023 89
all 33024
imp 33025 89
imp 33026 89
all 33027
imp 33028 89
spec 2089 127 32854
= 33022 32864
imp 33031 89
all 33032
imp 33033 89
imp 33034 89
all 33035
imp 33036 89
+ 673 163
= 33038 32873
imp 33039 89
all 33040
imp 33041 89
imp 33042 89
all 33043
imp 33044 89
= 33038 32882
imp 33046 89
all 33047
imp 33048 89
imp 33049 89
all 33050
imp 33051 89
imp 32889 33052
imp 33045 33053
+ 680 2124
= 33055 2135
imp 33056 89
all 33057
imp 33058 89
imp 33059 89
all 33060
imp 33061 89
= 33055 2126
imp 33063 89
all 33064
imp 33065 89
imp 33066 89
all 33067
imp 33068 89
imp 2133 33069
imp 33062 33070
all 33071
spec 2121 127 32917
spec 33072 17 33073
spec 33054 0 33074
+ 255 70
= 32856 33076
imp 33077 89
all 33078
imp 33079 89
imp 33080 89
all 33081
imp 33082 89
spec 32936 127 32938
= 32057 32960
imp 33085 89
all 33086
imp 33087 89
imp 33088 89
all 33089
imp 33090 89
imp 33091 32889
imp 27244 33092
= 450 680
imp 33094 89
all 33095
imp 33096 89
+ 127 26931
+ 17 2597
= 33098 33099
imp 33100 89
all 33101
imp 33102 89
imp 33103 89
all 33104
imp 33105 89
imp 33106 2133
imp 33097 33107
all 33108
spec 2154 142 32971
spec 33109 17 33110
spec 33093 127 33111
mp 548 33112 4982
+ 142 1554
= 32944 33114
imp 33115 89
all 33116
imp 33117 89
imp 33118 89
all 33119
imp 33120 89
+ 673 27418
= 33122 32960
imp 33123 89
all 33124
imp 33125 89
imp 33126 89
all 33127
imp 33128 89
+ 17 27418
+ 673 2861
= 33130 33131
imp 33132 89
all 33133
imp 33134 89
imp 33135 89
all 33136
imp 33137 89
imp 33129 33138
+ 17 26931
= 33140 32078
imp 33141 89
all 33142
imp 33143 89
imp 33144 89
all 33145
imp 33146 89
imp 33106 33147
all 33148
spec 2145 142 4982
spec 33149 127 33150
spec 33139 17 33151
mp 33121 33152 4982
mp 32054 33113 33153
mp 33083 33084 33154
mp 33037 33075 33155
mp 592 32992 4982
mp 32863 33156 33157
mp 33029 33030 33158
mp 658 33021 33159
mp 548 33160 4982
intro 33161
intro 33162
gen 33163
mp 2170 33000 33164
intro 33165
mp 2173 32999 33166
intro 33167
intro 33168
intro 33169
gen 33170
gen 33171
gen 33172
gen 33173
mp 2182 32844 33174
intro 33175
+ 0 1428
= 2125 33177
imp 33178 89
all 33179
imp 33180 89
imp 33181 89
all 33182
imp 33183 89
+ 17 16422
= 33185 2081
imp 33186 89
all 33187
imp 33188 89
spec 33182 0 4982
+ 5 32185
= 33191 32846
spec 33187 1 4982
= 33185 1
= 163 1
+ 0 163
= 1 33196
= 33196 1
+ 0 1379
spec 3 1379 4982
= 33196 2
refl 32846
law 33202
subst 33201 70 1379 19259 33203
subst 33198 33199 1379 33200 33204
subst 33197 32846 1379 33205 33203
subst 33195 1379 32846 33206 19259
subst 13646 70 5 4982 13648
subst 2232 70 32846 33207 33208
= 33185 25
refl 33191
law 33211
subst 33210 32185 0 32199 33212
subst 33194 8025 5 8038 33213
subst 33194 5 32846 33209 33214
mp 33192 33193 33215
intro 33216
mp 33189 33190 33217
intro 33218
mp 33184 4982 33219
intro 33220
gen 33221
mp 926 4982 33222
intro 33223
dne 33224
intro 33225
gen 33226
gen 33227
mp 2159 33176 33228
intro 33229
+ 127 1554
= 32046 33231
imp 33232 89
all 33233
imp 33234 89
imp 33235 89
all 33236
imp 33237 89
+ 142 2861
= 32057 33239
imp 33240 89
all 33241
imp 33242 89
imp 33243 89
all 33244
imp 33245 89
+ 673 26931
+ 255 2597
= 33247 33248
imp 33249 89
all 33250
imp 33251 89
imp 33252 89
all 33253
imp 33254 89
* 680 529
+ 255 33256
= 33257 33239
imp 33258 89
all 33259
imp 33260 89
spec 33253 69 4982
* 673 69
+ 142 33263
+ 127 27477
= 33264 33265
spec 33259 70 4982
= 33257 1
* 11175 5
+ 142 33269
* 27347 17
+ 255 33271
= 33272 1
+ 255 11175
= 33274 1
= 32046 1
+ 127 27356
* 27347 5
+ 142 33278
= 33279 1
* 1 27459
+ 33281 127
* 680 163
+ 142 33283
= 1 33284
= 33284 1
+ 127 33281
spec 19129 33281 19130
= 33284 143
= 33283 1
* 673 1379
* 680 1758
= 33292 1
* 1 11175
* 5 27347
= 33295 59
spec 27028 17 27029
refl 33294
law 33298
subst 33296 11175 27459 33297 33299
* 17056 17
* 845 1
* 5 2861
= 33302 33303
spec 85 673 29739
spec 33304 17 33305
* 1554 17
* 27418 127
= 33308 1058
spec 27028 1 27029
refl 33307
law 33311
subst 33309 1554 17056 33310 33312
= 1 33308
spec 27873 1 27874
spec 27481 17 33315
subst 33314 33307 33291 33316 33312
subst 33293 33307 33301 33313 33317
subst 33293 33301 33294 33306 33318
subst 33293 33294 33281 33300 33319
= 33283 2861
refl 27477
law 33322
subst 33321 70 1379 19259 33323
subst 33290 33291 33281 33320 33324
refl 33265
law 33326
subst 33289 27477 33281 33325 33327
subst 33286 33287 33282 33288 33328
subst 33285 33265 33282 33329 33327
= 33279 143
= 33278 1
* 18295 5
= 33333 1
* 17 17056
* 127 845
= 33336 1
* 1379 673
spec 30640 673 30641
* 70 673
* 163 680
= 33341 27027
refl 33340
law 33343
subst 33342 70 1379 19259 33344
= 1 33341
spec 27465 673 30649
subst 33346 33340 33335 33347 33344
subst 33337 33340 33338 33345 33348
subst 33337 33338 33281 33339 33349
* 127 27418
= 33351 450
refl 27461
law 33353
subst 33352 1554 17056 33310 33354
* 18295 1
* 127 2861
= 33356 33357
spec 27776 673 27777
spec 33358 1 33359
subst 33334 27461 33335 33355 33360
subst 33334 33335 33281 33350 33361
= 33278 64
refl 27356
law 33364
subst 33363 11175 27459 33297 33365
subst 33332 27460 33281 33362 33366
refl 33277
law 33368
subst 33331 27356 33281 33367 33369
subst 33280 33287 33282 33288 33370
subst 33280 33282 33265 33330 33371
+ 142 64
= 32046 33373
= 1 27347
refl 11175
law 33376
subst 33375 11175 255 4982 33377
refl 2094
law 33379
subst 33374 255 11175 33378 33380
subst 33276 33277 33265 33372 33381
subst 33275 2094 33265 33382 4982
+ 255 1379
= 33272 33384
refl 33270
law 33386
subst 33385 11175 255 4982 33387
subst 33273 2093 33265 33383 33388
* 5 27459
+ 33390 142
= 1 33272
+ 142 33390
spec 17060 33390 17061
= 33272 1344
= 33271 1
* 27459 5
* 18295 17
= 33398 1
* 17 937
* 127 17199
= 33401 1
* 1949 673
= 30631 30654
spec 27466 17 27467
spec 33404 673 33405
* 69 673
* 529 680
= 33408 27027
refl 33407
law 33410
subst 33409 69 1949 30203 33411
= 1 33408
= 1235 30620
spec 27776 5 27777
spec 33414 673 33415
subst 33413 33407 33400 33416 33411
subst 33402 33407 33403 33412 33417
subst 33402 33403 33390 33406 33418
* 17 27128
* 127 27740
= 33421 450
refl 33420
law 33423
subst 33422 27128 937 27843 33424
spec 33358 5 33359
subst 33399 33420 33400 33425 33426
subst 33399 33400 33390 33419 33427
= 33271 1379
refl 33269
law 33430
subst 33429 11175 27459 33297 33431
subst 33396 33397 33390 33428 33432
subst 33395 33269 33390 33433 33387
subst 33273 33393 33391 33394 33434
subst 33392 33270 33391 33435 33387
= 33257 1344
= 33256 1
* 673 1949
* 680 2745
= 33440 1
* 5 11175
* 17 27347
= 33443 70
refl 33442
law 33445
subst 33444 11175 27459 33297 33446
* 937 17
spec 27857 17 27858
* 27128 17
* 27740 127
= 33451 1058
refl 33450
law 33453
subst 33452 27128 937 27843 33454
= 1 33451
spec 27869 17 27875
subst 33456 33450 33439 33457 33454
subst 33441 33450 33448 33455 33458
subst 33441 33448 33442 33449 33459
subst 33441 33442 33390 33447 33460
= 33256 2861
refl 33263
law 33463
subst 33462 69 1949 30203 33464
subst 33438 33439 33390 33461 33465
refl 33264
law 33467
subst 33437 33263 33390 33466 33468
subst 33268 33393 33391 33394 33469
subst 33268 33391 33270 33436 33470
subst 33268 33270 33265 33389 33471
mp 33266 33267 33472
intro 33473
mp 33261 33262 33474
intro 33475
mp 33255 4982 33476
intro 33477
gen 33478
mp 2097 4982 33479
intro 33480
dne 33481
mp 33246 4982 33482
intro 33483
gen 33484
mp 2100 4982 33485
intro 33486
dne 33487
mp 33238 4982 33488
intro 33489
gen 33490
mp 2149 4982 33491
intro 33492
dne 33493
intro 33494
intro 33495
gen 33496
gen 33497
gen 33498
gen 33499
mp 2156 33230 33500
intro 33501
spec 32052 1 4982
= 2126 2125
spec 32040 5 4982
+ 142 11066
= 1 33506
refl 2125
law 33508
subst 33507 2125 2126 4982 33509
mp 33504 33505 33510
intro 33511
mp 32042 33503 33512
intro 33513
mp 32054 4982 33514
intro 33515
gen 33516
mp 2129 4982 33517
intro 33518
dne 33519
mp 32045 4982 33520
intro 33521
gen 33522
mp 2132 4982 33523
intro 33524
dne 33525
intro 33526
gen 33527
gen 33528
gen 33529
mp 2146 33502 33530
intro 33531
= 32944 33231
imp 33533 89
all 33534
imp 33535 89
imp 33536 89
all 33537
imp 33538 89
= 33122 33239
imp 33540 89
all 33541
imp 33542 89
imp 33543 89
all 33544
imp 33545 89
+ 680 26931
= 33547 33248
imp 33548 89
all 33549
imp 33550 89
imp 33551 89
all 33552
imp 33553 89
+ 777 27788
+ 673 3274
= 33555 33556
imp 33557 89
all 33558
imp 33559 89
imp 33560 89
all 33561
imp 33562 89
* 777 148
+ 680 33564
= 33565 33248
imp 33566 89
all 33567
imp 33568 89
spec 33561 150 4982
* 680 150
+ 673 33571
* 680 25
+ 142 33573
= 33572 33574
spec 33567 25 4982
= 33565 1
+ 673 27347
+ 33578 27418
* 777 142
+ 680 33580
+ 33581 27826
= 33582 1
+ 255 27740
+ 33584 27418
+ 673 27280
+ 33586 27826
= 33587 1
+ 32057 27740
+ 673 27826
+ 33590 27280
= 33591 1
+ 33239 27740
+ 255 26931
+ 33594 27280
= 33595 1
+ 17199 142
+ 27027 33597
* 777 150
+ 255 33599
= 1 33600
= 33600 1
+ 27027 17199
+ 142 33603
+ 1012 17202
+ 255 33605
= 33606 1
+ 142 17199
+ 27027 33608
+ 255 17202
+ 1012 33610
+ 1012 1
= 33611 33612
spec 17060 17199 17061
refl 33609
law 33615
subst 33613 33608 33597 33614 33616
+ 255 33612
+ 1012 1344
= 33618 33619
+ 673 8
+ 5 1503
= 33621 33622
all 33623
spec 34 142 4982
spec 33624 27027 33625
spec 33620 17199 33626
subst 33607 33609 33598 33617 33627
= 33600 1344
= 33599 1
* 680 42
* 777 19105
= 33632 1
+ 2861 27740
+ 26931 27280
= 33635 1
+ 27027 27740
+ 1012 27280
= 33638 33612
refl 33637
law 33640
subst 33639 27740 17199 27781 33641
+ 1 27280
= 33635 33643
spec 27764 1 27765
refl 33634
law 33646
subst 33644 2861 27027 33645 33647
subst 33636 33637 33603 33642 33648
* 777 8
+ 26931 2597
= 33650 33651
* 810 8
+ 27788 3274
= 33653 33654
all 33655
spec 74 680 4982
spec 33656 1 33657
spec 33652 17 33658
subst 33633 33634 33603 33649 33659
= 33599 2597
spec 17852 1 17853
refl 33573
law 33663
subst 33661 25 42 33662 33664
subst 33630 33631 33603 33660 33665
refl 33574
law 33667
subst 33629 33573 33603 33666 33668
subst 33602 33604 33598 33628 33669
subst 33601 33574 33598 33670 33668
+ 27027 142
+ 33672 17199
+ 1012 255
+ 33674 17202
= 33675 1
+ 33674 1
= 33677 33619
+ 27671 5
+ 33679 1
+ 27671 8
= 33680 33681
all 33682
spec 23 27027 4982
spec 33683 142 33684
spec 33678 17199 33685
subst 33676 33609 33598 33617 33686
+ 33672 27740
+ 33674 27280
= 33689 33677
refl 33688
law 33691
subst 33690 27740 17199 27781 33692
= 33595 33643
= 33594 1
+ 142 27027
spec 17060 27027 17061
= 33594 1344
refl 33239
law 33699
subst 33698 2861 27027 33645 33700
subst 33695 33696 33672 33697 33701
refl 33593
law 33703
subst 33694 33239 33672 33702 33704
subst 33596 33688 33673 33693 33705
subst 33596 33673 33598 33687 33706
subst 33596 33598 33574 33671 33707
= 33591 33643
refl 33589
law 33710
subst 33709 32057 33239 4982 33711
subst 33592 33593 33574 33708 33712
+ 17199 255
+ 845 33714
= 1 33591
+ 845 255
+ 33717 17199
+ 27649 673
+ 33719 17202
= 33720 1
+ 255 17199
+ 845 33722
+ 673 17202
+ 27649 33724
+ 27649 1
= 33725 33726
spec 17037 17199 17038
refl 33723
law 33729
subst 33727 33722 33714 33728 33730
+ 33719 1
+ 27649 1503
= 33732 33733
+ 25097 5
+ 33735 1
+ 25097 8
= 33736 33737
all 33738
spec 23 845 4982
spec 33739 255 33740
spec 33734 17199 33741
subst 33721 33723 33715 33731 33742
+ 33717 27740
+ 33719 27280
= 33745 33732
refl 33744
law 33747
subst 33746 27740 17199 27781 33748
= 33590 1
+ 255 845
spec 17037 845 17038
= 33590 1503
refl 32057
law 33754
subst 33753 27418 845 27829 33755
subst 33750 33751 33717 33752 33756
subst 33709 32057 33717 33757 33711
subst 33592 33744 33718 33749 33758
subst 33592 33718 33715 33743 33759
subst 33716 33589 33715 33760 33711
+ 33714 845
+ 17202 673
+ 33763 27649
= 33764 1
+ 17199 33717
+ 17202 33726
+ 17202 1
+ 27649 33768
= 33767 33769
+ 17242 8
+ 17242 1
+ 5 33772
= 33771 33773
all 33774
spec 34 17199 4982
spec 33775 845 33776
spec 33770 255 33777
+ 17199 33751
+ 673 27649
+ 17202 33780
= 33781 33768
refl 33779
law 33783
subst 33782 33751 33717 33752 33784
+ 33763 1
+ 17202 1503
= 33786 33787
+ 17242 5
+ 33789 1
= 33790 33771
all 33791
spec 23 17199 4982
spec 33792 255 33793
spec 33788 845 33794
subst 33765 33779 33766 33785 33795
subst 33765 33766 33715 33778 33796
+ 33714 27418
+ 33763 27826
= 33799 33786
refl 33798
law 33801
subst 33800 27418 845 27829 33802
+ 1 27826
= 33587 33804
= 33586 1
= 33586 1503
refl 33584
law 33808
subst 33807 27740 17199 27781 33809
subst 33806 33722 33714 33728 33810
refl 33585
law 33812
subst 33805 33584 33714 33811 33813
subst 33588 33798 33762 33803 33814
subst 33588 33762 33715 33797 33815
subst 33588 33715 33589 33761 33816
subst 33588 33589 33574 33713 33817
= 33582 33804
refl 33579
law 33820
subst 33819 33578 33584 4982 33821
subst 33583 33585 33574 33818 33822
+ 18295 673
+ 845 33824
= 1 33582
+ 33824 845
* 142 777
+ 33828 680
+ 33829 27649
= 33830 1
+ 845 673
+ 18295 33832
+ 33828 33726
+ 33828 1
+ 27649 33835
= 33834 33836
* 255 810
+ 33838 8
+ 33838 1
+ 5 33840
= 33839 33841
all 33842
spec 34 18295 4982
spec 33843 845 33844
spec 33837 673 33845
+ 673 845
+ 18295 33847
+ 680 27649
+ 33828 33849
= 33850 33835
spec 25362 845 25363
refl 33848
law 33853
subst 33851 33847 33832 33852 33854
+ 33829 1
+ 33828 2816
= 33856 33857
+ 33838 5
+ 33859 1
= 33860 33839
all 33861
spec 23 18295 4982
spec 33862 673 33863
spec 33858 845 33864
subst 33831 33848 33833 33855 33865
subst 33831 33833 33825 33846 33866
+ 33824 27418
+ 33829 27826
= 33869 33856
refl 33868
law 33871
subst 33870 27418 845 27829 33872
= 33581 1
+ 673 18295
spec 25362 18295 25363
= 33581 2816
spec 27764 127 27765
refl 33578
law 33879
subst 33877 27347 18295 33878 33880
subst 33874 33875 33824 33876 33881
subst 33819 33578 33824 33882 33821
subst 33583 33868 33827 33873 33883
subst 33583 33827 33825 33867 33884
subst 33826 33579 33825 33885 33821
+ 845 18295
+ 673 33887
+ 27649 33828
+ 680 33889
= 33890 1
+ 845 33875
+ 680 33828
+ 27649 33893
= 33894 33726
refl 33892
law 33896
subst 33895 33875 33824 33876 33897
+ 680 33726
+ 27649 2816
= 33899 33900
+ 777 8
+ 5 2546
= 33902 33903
all 33904
spec 34 673 4982
spec 33905 845 33906
spec 33901 18295 33907
subst 33891 33892 33825 33898 33908
= 33565 2816
= 33564 1
* 680 19105
* 777 19110
= 33913 1
+ 27418 27347
+ 27826 33580
= 33916 1
+ 845 27347
+ 27649 33580
= 33919 33726
refl 33918
law 33921
subst 33920 27347 18295 33878 33922
+ 1 33580
= 33916 33924
refl 33915
law 33926
subst 33925 27418 845 27829 33927
subst 33917 33918 33887 33923 33928
* 777 25
+ 27826 2597
= 33930 33931
spec 33656 5 33657
spec 33932 127 33933
subst 33914 33915 33887 33929 33934
= 33564 2597
refl 33571
law 33937
subst 33936 150 19105 19164 33938
subst 33911 33912 33887 33935 33939
refl 33572
law 33941
subst 33910 33571 33887 33940 33942
subst 33577 33888 33825 33909 33943
subst 33577 33825 33579 33886 33944
subst 33577 33579 33574 33823 33945
mp 33575 33576 33946
intro 33947
mp 33569 33570 33948
intro 33949
mp 33563 4982 33950
intro 33951
gen 33952
mp 33242 4982 33953
intro 33954
dne 33955
mp 33554 4982 33956
intro 33957
gen 33958
mp 33245 4982 33959
intro 33960
dne 33961
mp 33546 4982 33962
intro 33963
gen 33964
mp 2097 4982 33965
intro 33966
dne 33967
mp 33539 4982 33968
intro 33969
gen 33970
mp 2100 4982 33971
intro 33972
dne 33973
intro 33974
intro 33975
gen 33976
gen 33977
gen 33978
gen 33979
mp 2123 33532 33980
intro 33981
+ 127 161
= 1428 33983
imp 33984 89
all 33985
imp 33986 89
= 1428 161
imp 33988 89
all 33989
imp 33990 89
= 1283 19267
imp 33992 89
all 33993
imp 33994 89
imp 33995 7716
imp 1287 33996
= 1554 18
imp 33998 89
all 33999
imp 34000 89
imp 34001 18490
imp 1597 34002
all 34003
spec 2078 127 4982
spec 34004 17 34005
spec 33997 163 34006
= 163 163
spec 33989 5 4982
mp 34008 34009 28324
intro 34010
mp 33991 34007 34011
= 450 2080
spec 33985 1 4982
= 1 33983
refl 2080
law 34016
subst 34015 2080 2081 4982 34017
+ 0 2124
= 1 34019
= 34019 1
+ 0 1058
spec 3 1058 4982
= 34019 2
refl 2081
law 34025
subst 34024 450 1058 28307 34026
subst 34021 34022 1058 34023 34027
subst 34020 2081 1058 34028 34026
subst 16421 1058 2081 34029 28307
subst 16421 2081 2080 34018 34030
mp 34013 34014 34031
intro 34032
mp 33987 34012 34033
mp 2150 4982 34034
intro 34035
gen 34036
mp 2084 4982 34037
intro 34038
dne 34039
mp 454 4982 34040
intro 34041
gen 34042
mp 2087 4982 34043
intro 34044
dne 34045
intro 34046
gen 34047
gen 34048
mp 2091 33982 34049
intro 34050
+ 5 17
= 450 34052
imp 34053 89
all 34054
imp 34055 89
= 1428 18
imp 34057 89
all 34058
imp 34059 89
imp 34060 1432
imp 1685 34061
= 1283 18
imp 34063 89
all 34064
imp 34065 89
imp 34066 1287
imp 1391 34067
all 34068
spec 2073 17 4982
spec 34069 1 34070
spec 34062 5 34071
mp 931 34072 4982
spec 19193 1 19194
subst 1432 8 13 34074 4982
mp 34056 34073 34075
intro 34076
intro 34077
gen 34078
gen 34079
gen 34080
mp 2079 34051 34081
intro 34082
= 1428 2914
imp 34084 89
all 34085
+ 28677 1
= 34087 142
imp 34088 89
all 34089
imp 34090 89
spec 102 142 4982
subst 1597 0 17 7615 34092
intro 34093
= 128 0
imp 34095 89
all 34096
imp 34097 89
spec 1980 17 4982
+ 127 142
+ 34100 1
+ 0 142
= 34101 34102
imp 34103 89
all 34104
imp 34105 89
= 19314 15232
imp 34107 89
all 34108
imp 34109 89
= 143 0
imp 34111 89
all 34112
imp 34113 89
imp 34110 34114
+ 636 1
= 34116 18
imp 34117 89
all 34118
imp 34119 89
imp 34120 12995
all 34121
spec 181 17 4982
spec 34122 0 34123
spec 34115 127 34124
= 34087 34102
imp 34126 89
all 34127
imp 34128 89
= 34101 28677
imp 34130 89
all 34131
imp 34132 89
+ 142 255
+ 34134 1
= 34135 25343
imp 34136 89
all 34137
imp 34138 89
+ 25343 1
= 34140 5
imp 34141 89
all 34142
imp 34143 89
= 34135 5
imp 34145 89
all 34146
imp 34147 89
imp 34144 34148
imp 34139 34149
+ 0 127
+ 25344 1
= 34152 17
imp 34153 89
all 34154
imp 34155 89
= 34152 5
imp 34157 89
all 34158
imp 34159 89
imp 123 34160
imp 34156 34161
all 34162
+ 17 127
spec 140 34164 4982
spec 34163 2914 34165
spec 34150 34151 34166
= 34164 2914
= 34100 1
imp 34169 34148
spec 125 34164 4982
spec 34170 2914 34171
spec 19129 17 19130
refl 2914
law 34174
subst 28678 2914 34164 34173 34175
mp 34168 34172 34176
mp 34133 34167 34177
= 143 34102
imp 34179 89
all 34180
imp 34181 89
= 34140 255
imp 34183 89
all 34184
imp 34185 89
imp 8894 34144
imp 34186 34187
+ 25357 1
= 34189 17
imp 34190 89
all 34191
imp 34192 89
= 34189 5
imp 34194 89
all 34195
imp 34196 89
imp 123 34197
imp 34193 34198
all 34199
spec 140 2914 4982
spec 34200 127 34201
spec 34188 34151 34202
mp 34091 34203 4982
= 127 34151
imp 8034 8894
spec 125 127 4982
spec 34206 34151 34207
= 1 34102
spec 3 127 4982
refl 34151
law 34211
subst 34209 34151 127 34210 34212
mp 34205 34208 34213
mp 34182 34204 34214
mp 34129 34178 34215
mp 34106 34125 34216
mp 34098 34099 34217
mp 1233 34094 34218
intro 34219
all 28198
imp 34221 89
= 34087 2092
imp 34223 89
all 34224
imp 34225 89
= 34140 11175
imp 34227 89
all 34228
imp 34229 89
= 11176 5
imp 34231 89
all 34232
imp 34233 89
imp 34234 34144
imp 34230 34235
spec 34200 1428 34201
spec 34236 127 34237
= 2914 1428
= 28677 1
imp 34240 34144
spec 125 2914 4982
spec 34241 1428 34242
= 1 2092
refl 1428
law 34245
subst 34244 1428 2914 4982 34246
mp 34239 34243 34247
mp 34226 34238 34248
all 28272
imp 34250 89
= 27110 11066
imp 34252 89
all 34253
imp 34254 89
= 11176 27531
imp 34256 89
all 34257
imp 34258 89
+ 27531 1
= 34260 5
imp 34261 89
all 34262
imp 34263 89
imp 34264 34234
imp 34259 34265
+ 27347 1
= 34267 17
imp 34268 89
all 34269
imp 34270 89
= 34267 5
imp 34272 89
all 34273
imp 34274 89
imp 123 34275
imp 34271 34276
all 34277
spec 140 1428 4982
spec 34278 2124 34279
spec 34266 127 34280
= 1503 673
imp 34282 89
all 34283
imp 34284 89
= 11176 27128
imp 34286 89
all 34287
imp 34288 89
imp 123 34289
imp 34285 34290
= 2816 680
imp 34292 89
all 34293
imp 34294 89
+ 27740 1
= 34296 27418
imp 34297 89
all 34298
imp 34299 89
imp 123 34300
imp 34295 34301
all 34302
= 2546 127
imp 34304 89
all 34305
imp 34306 89
+ 27826 1
= 34308 163
imp 34309 89
all 34310
imp 34311 89
imp 123 34312
imp 34307 34313
all 34314
all 34315
spec 172 142 4982
spec 34316 142 34317
spec 34303 1 34318
spec 34291 5 34319
mp 11163 34320 31162
imp 484 476
spec 221 5 4982
spec 34322 1 34323
mp 215 34324 4982
mp 219 34321 34325
mp 34255 34281 34326
= 11066 1
imp 34328 34264
spec 125 2124 4982
spec 34329 127 34330
mp 27722 34331 4982
mp 34251 34327 34332
mp 34222 34249 34333
mp 34091 34220 34334
mp 27169 4982 34335
intro 34336
= 1554 142
imp 34338 89
all 34339
imp 34340 89
spec 34339 1 4982
= 32038 28677
+ 1 27128
= 34344 19128
= 27128 142
imp 34345 34346
+ 1 27740
= 34348 13
= 27740 5
imp 34349 34350
all 34351
spec 46 1283 4982
spec 34352 127 34353
spec 34347 142 34354
= 32944 1
+ 11066 1283
+ 27531 27128
= 34358 1
* 255 25
* 673 150
= 34361 1
= 34361 1554
refl 34360
law 34364
subst 34363 25 5 4982 34365
subst 34362 2092 28677 4982 34366
= 1 34361
* 673 128
+ 27531 1554
= 34369 34370
* 680 8
+ 27418 2861
= 34372 34373
all 34374
spec 74 255 4982
spec 34375 17 34376
spec 34371 1 34377
subst 34368 34360 34357 34378 34365
subst 34359 34360 28677 34367 34379
= 32944 34344
= 1 27531
refl 11066
law 34383
subst 34382 11066 142 4982 34384
refl 32038
law 34386
subst 34381 142 11066 34385 34387
subst 34356 34357 28677 34380 34388
mp 34343 34355 34389
mp 27166 34342 34390
intro 34391
mp 34341 4982 34392
intro 34393
gen 34394
mp 122 4982 34395
intro 34396
dne 34397
mp 27169 4982 34398
intro 34399
mp 215 34337 34400
intro 34401
dne 34402
mp 27169 4982 34403
intro 34404
gen 34405
mp 34086 4982 34406
intro 34407
dne 34408
mp 1685 4982 34409
intro 34410
gen 34411
mp 453 4982 34412
intro 34413
dne 34414
intro 34415
intro 34416
gen 34417
gen 34418
gen 34419
mp 2074 34083 34420
intro 34421
mp 480 4982 9461
mp 592 4982 31764
gen 31307
mp 2055 34424 34425
intro 34426
mp 2058 34423 34427
intro 34428
intro 34429
gen 34430
gen 34431
gen 34432
mp 2065 34422 34433
intro 34434
imp 2019 89
all 34436
imp 34437 89
imp 32231 89
all 34439
imp 34440 89
spec 34439 1 4982
imp 2191 32231
imp 2231 32256
all 34444
imp 32347 32282
all 34446
all 34447
spec 2023 127 4982
spec 34448 17 34449
spec 34445 5 34450
spec 34443 1 34451
mp 1996 34452 4982
mp 2019 34442 34453
intro 34454
mp 34441 4982 34455
intro 34456
gen 34457
mp 1998 4982 34458
intro 34459
dne 34460
mp 34438 4982 34461
intro 34462
gen 34463
mp 2001 32742 34464
intro 34465
dne 34466
mp 2041 4982 34467
intro 34468
= 5 5
imp 206 34470
+ 59 17
= 34472 17
imp 34473 89
all 34474
imp 34475 89
imp 34476 89
imp 201 34477
imp 34478 89
imp 441 34479
imp 34480 89
imp 34471 34481
imp 34482 89
spec 2039 5 4982
intro 6752
mp 34471 4982 34485
mp 34480 34486 32801
intro 34487
mp 34483 34484 34488
intro 34489
mp 2041 4982 34490
intro 34491
mp 207 34469 34492
intro 34493
dne 34494
gen 34495
gen 34496
mp 2043 34435 34497
intro 34498
mp 2007 4982 32830
mp 599 4982 32824
spec 2010 5 4982
mp 1995 4982 32362
intro 34503
dne 34504
mp 1993 34502 34505
intro 34506
mp 2012 34501 34507
intro 34508
intro 34509
mp 2016 34500 34510
intro 34511
intro 34512
gen 34513
gen 34514
gen 34515
gen 34516
mp 2024 34499 34517
intro 34518
spec 518 1 4982
mp 441 34520 4982
imp 3103 89
all 34522
imp 34523 89
imp 32165 89
all 34525
imp 34526 89
subst 2025 5 208 4982 6752
+ 3956 5
= 34529 142
imp 34530 89
all 34531
imp 34532 89
imp 34533 89
imp 9478 34534
imp 34535 89
imp 34536 89
all 34537
spec 505 1 4982
spec 504 17 34539
+ 18757 1
= 34541 255
imp 34542 89
imp 31855 34543
imp 34544 89
imp 34545 89
all 34546
imp 34547 89
imp 34548 89
all 34549
imp 34550 89
= 7 256
imp 34552 89
all 34553
imp 34554 89
+ 261 1
= 34556 673
imp 34557 89
imp 34555 34558
imp 34559 89
imp 34560 89
all 34561
imp 34562 89
imp 34563 89
all 34564
imp 34565 89
spec 34564 1 4982
imp 280 34531
imp 34568 89
spec 34546 5 4982
mp 280 4982 4982
mp 34530 34571 4982
intro 34572
mp 34569 34570 34573
intro 34574
mp 34548 34567 34575
intro 34576
mp 34566 4982 34577
intro 34578
gen 34579
mp 34532 4982 34580
intro 34581
dne 34582
intro 34583
mp 34533 4982 4982
intro 34585
intro 34586
mp 34535 4982 34587
intro 34588
dne 34589
mp 34533 34584 34590
intro 34591
mp 9478 4982 4982
intro 34593
intro 34594
mp 34535 4982 34595
intro 34596
dne 34597
mp 9478 34592 34598
intro 34599
mp 34536 34600 4982
mp 34551 4982 34601
intro 34602
gen 34603
mp 34538 34540 34604
intro 34605
dne 34606
subst 34527 208 5 34528 34607
mp 34524 4982 34608
intro 34609
gen 34610
mp 211 34521 34611
intro 34612
dne 34613
intro 34614
gen 34615
gen 34616
mp 2005 34519 34617
intro 34618
mp 102 4982 30595
mp 92 4982 9628
intro 4982
intro 34622
gen 34623
mp 1984 34621 34624
intro 34625
mp 1987 34620 34626
intro 34627
gen 34628
mp 1991 34619 34629
intro 34630
spec 228 0 21646
mp 1948 34632 4982
mp 112 34633 9506
intro 34634
gen 34635
mp 1981 34631 34636
intro 34637
imp 1651 89
spec 213 1 4982
mp 207 34640 4982
imp 3458 89
all 34642
imp 34643 89
= 1908 937
imp 34645 89
all 34646
imp 34647 89
imp 34648 89
imp 1906 34649
imp 34650 89
imp 34651 89
imp 3537 34652
imp 34653 89
imp 34654 89
all 34655
imp 34656 89
imp 1902 34657
imp 1248 34658
imp 34659 89
imp 1898 34660
imp 34661 89
imp 34662 89
imp 3523 34663
imp 34664 89
imp 34665 89
all 34666
imp 34667 89
spec 1934 17 4982
imp 1466 89
imp 11081 2186
spec 251 17 4982
spec 34671 51 34672
mp 34670 34673 4982
mp 1480 34669 34674
spec 34668 1 34675
subst 5866 208 5 34528 34676
mp 34644 4982 34677
intro 34678
gen 34679
mp 211 34641 34680
intro 34681
dne 34682
mp 1977 4982 34683
intro 34684
spec 1975 0 4982
imp 1466 1468
imp 16886 968
imp 34688 89
imp 34689 89
imp 393 34690
imp 34691 89
imp 34692 89
all 34693
imp 34694 89
imp 34695 89
all 34696
imp 34697 89
imp 34698 1874
imp 34699 89
imp 34700 89
all 34701
imp 34702 89
imp 441 34703
imp 1480 34704
imp 34705 89
imp 1739 34706
imp 34707 89
imp 34708 89
imp 34687 34709
imp 34710 89
spec 1970 5 4982
subst 34711 0 1 9644 34712
mp 1779 34686 34713
intro 34714
mp 1977 4982 34715
intro 34716
mp 207 34685 34717
intro 34718
dne 34719
mp 1977 4982 34720
intro 34721
imp 1466 34711
spec 1973 5 4982
spec 34723 1 34724
mp 1651 34725 4982
mp 1779 34686 34726
intro 34727
mp 1977 4982 34728
intro 34729
mp 34639 34722 34730
intro 34731
dne 34732
gen 34733
gen 34734
mp 1979 34638 34735
intro 34736
mp 1738 4982 32795
imp 136 1896
imp 1480 34739
spec 10615 5 10616
spec 34740 51 34741
mp 1743 34742 4982
mp 1651 34743 4982
mp 7006 10612 34744
intro 34745
dne 34746
intro 34747
intro 34748
mp 1773 32796 34749
intro 34750
mp 1776 34738 34751
intro 34752
intro 34753
gen 34754
gen 34755
mp 1974 34737 34756
intro 34757
mp 1940 4982 32795
mp 1941 4982 32795
= 2 0
imp 34761 89
all 34762
imp 34763 89
imp 112 441
imp 1945 34765
spec 7808 0 7809
spec 34766 0 34767
mp 1945 34768 4982
spec 107 0 4982
mp 34764 34769 34770
mp 1945 7805 34771
intro 34772
dne 34773
intro 34774
intro 34775
mp 1964 34760 34776
intro 34777
mp 1967 34759 34778
intro 34779
gen 34780
mp 1971 34758 34781
intro 34782
= 11806 0
imp 34784 206
= 371 401
imp 34786 89
all 34787
imp 34788 89
= 8 1907
imp 34790 89
all 34791
imp 34792 89
s 1907
+ 34794 1
= 34795 1799
imp 34796 89
all 34797
imp 34798 89
imp 34799 89
imp 34793 34800
imp 34801 89
imp 34802 89
imp 1798 34803
imp 34804 89
imp 34805 89
all 34806
imp 34807 89
imp 34789 34808
imp 1480 34809
imp 34810 89
imp 34785 34811
imp 34812 89
imp 34813 89
imp 1783 34814
imp 34815 89
imp 34816 89
all 34817
imp 34818 89
imp 1932 34819
all 34820
imp 1655 206
= 378 1758
imp 34823 89
all 34824
imp 34825 89
imp 34826 89
imp 1939 34827
imp 34828 89
imp 34829 89
imp 875 34830
imp 34831 89
imp 34832 89
all 34833
imp 34834 89
imp 12337 34835
imp 1743 34836
imp 34837 89
imp 34822 34838
imp 34839 89
imp 34840 89
imp 3485 34841
imp 34842 89
imp 34843 89
all 34844
imp 34845 89
ind 1932
imp 1655 1468
= 378 1949
imp 34849 89
all 34850
imp 34851 89
imp 34852 89
imp 1939 34853
imp 34854 89
imp 34855 89
imp 979 34856
imp 34857 89
imp 34858 89
all 34859
imp 34860 89
imp 12337 34861
imp 1896 34862
imp 34863 89
imp 34848 34864
imp 34865 89
imp 34866 89
imp 1940 34867
imp 34868 89
spec 34844 0 4982
spec 1781 1 4982
spec 1780 51 34871
mp 1896 34872 4982
mp 34869 34870 34873
intro 34874
mp 34846 34847 34875
= 401 0
imp 34877 206
= 371 1907
imp 34879 89
all 34880
imp 34881 89
= 8 887
imp 34883 89
all 34884
imp 34885 89
s 887
+ 34887 1
= 34888 398
imp 34889 89
all 34890
imp 34891 89
imp 34892 89
imp 34886 34893
imp 34894 89
imp 34895 89
imp 1129 34896
imp 34897 89
imp 34898 89
all 34899
imp 34900 89
imp 34882 34901
imp 1427 34902
imp 34903 89
imp 34878 34904
imp 34905 89
imp 34906 89
imp 3445 34907
imp 34908 89
imp 34909 89
all 34910
imp 34911 89
imp 22290 206
= 8 253
imp 34914 89
all 34915
imp 34916 89
= 11776 398
imp 34918 89
all 34919
imp 34920 89
imp 34921 89
imp 34917 34922
imp 34923 89
imp 34924 89
imp 1129 34925
imp 34926 89
imp 34927 89
all 34928
imp 34929 89
imp 19879 34930
imp 1427 34931
imp 34932 89
imp 34913 34933
imp 34934 89
imp 34935 89
imp 3445 34936
imp 34937 89
imp 34938 34930
imp 19879 34939
imp 1427 34940
imp 5863 5855
imp 437 34942
imp 1248 34943
all 34944
spec 1825 17 4982
spec 34945 6 34946
spec 34941 1 34947
mp 1480 34948 4982
spec 375 5 4982
mp 1902 34949 34950
mp 1929 34951 4982
= 1907 0
imp 34953 206
= 371 887
imp 34955 89
all 34956
imp 34957 89
= 8 4086
imp 34959 89
all 34960
imp 34961 89
s 4086
+ 34963 1
= 34964 937
imp 34965 89
all 34966
imp 34967 89
imp 34968 89
imp 34962 34969
imp 34970 89
imp 34971 89
imp 3537 34972
imp 34973 89
imp 34974 89
all 34975
imp 34976 89
imp 34958 34977
imp 1248 34978
imp 34979 89
imp 34954 34980
imp 34981 89
imp 34982 89
imp 3523 34983
imp 34984 89
imp 34985 89
all 34986
imp 34987 89
imp 1414 1897
imp 34877 1897
imp 16852 4102
imp 34991 89
imp 34992 89
imp 393 34993
imp 34994 89
imp 34995 89
all 34996
imp 34997 89
imp 34998 89
all 34999
imp 35000 89
imp 35001 34896
imp 35002 89
imp 35003 89
all 35004
imp 35005 89
imp 34882 35006
imp 1427 35007
imp 35008 89
imp 34990 35009
imp 35010 89
imp 35011 89
imp 34989 35012
imp 35013 89
spec 34986 6 4982
imp 1348 22290
imp 206 22290
imp 24966 17947
imp 35018 89
imp 35019 89
imp 393 35020
imp 35021 89
imp 35022 89
all 35023
imp 35024 89
imp 35025 89
all 35026
imp 35027 89
imp 35028 16114
imp 35029 89
imp 35030 89
all 35031
imp 35032 89
imp 441 35033
imp 1248 35034
imp 35035 89
imp 35017 35036
imp 35037 89
imp 35038 89
imp 35016 35039
imp 35040 89
+ 1799 1
= 35042 1907
imp 35043 89
all 35044
imp 35045 89
+ 2735 1
= 35047 5
imp 35048 89
all 35049
imp 35050 89
= 8 2735
imp 35052 89
all 35053
imp 35054 89
= 1799 1
imp 35055 35056
imp 35051 35057
spec 229 1058 4982
spec 35058 401 35059
= 34888 5
imp 35061 89
all 35062
imp 35063 89
imp 35064 89
imp 35065 34886
spec 1829 401 4982
spec 35066 1058 35067
mp 34800 35068 4982
mp 35046 35060 35069
mp 1912 35070 4982
imp 880 1027
all 35072
all 35073
s 27744
+ 35075 1
= 35076 889
imp 35077 89
all 35078
imp 35079 89
+ 894 27744
= 17 35081
imp 35082 89
all 35083
imp 35084 89
imp 35085 89
imp 35080 35086
imp 35087 89
imp 35088 89
imp 35074 35089
imp 35090 89
imp 35091 89
imp 393 35092
imp 35093 89
imp 35094 89
all 35095
imp 35096 89
imp 35097 89
all 35098
imp 35099 89
imp 35001 35041
imp 1248 35101
imp 1586 24290
imp 35103 89
imp 35104 89
all 35105
imp 35106 89
imp 441 35107
imp 1552 35108
imp 35109 89
imp 1866 35110
imp 35111 89
imp 35112 89
imp 1571 35113
imp 35114 89
imp 3537 35115
imp 1552 35116
all 35117
spec 1891 127 4982
spec 35118 6 35119
spec 35102 1058 35120
mp 1427 35121 4982
= 18297 4088
imp 35123 89
all 35124
imp 35125 89
+ 4093 18295
= 17 35127
imp 35128 89
all 35129
imp 35130 89
imp 35131 89
imp 35126 35132
imp 35133 89
imp 35134 89
imp 16852 35135
imp 35136 89
imp 35137 89
imp 393 35138
imp 35139 89
imp 35140 89
all 35141
imp 35142 89
imp 35143 89
all 35144
imp 35145 89
imp 1224 35146
spec 18353 5 18354
spec 35147 1 35148
mp 1798 35149 4982
mp 35100 35122 35150
subst 35041 1058 401 35071 35151
mp 35014 35015 35152
intro 35153
mp 34988 4982 35154
intro 35155
imp 34877 1415
imp 1224 34896
imp 35158 89
imp 35159 89
all 35160
imp 35161 89
imp 34882 35162
imp 1427 35163
imp 35164 89
imp 35157 35165
imp 35166 89
imp 35167 89
imp 1416 35168
imp 35169 89
spec 34986 5 4982
imp 34953 1233
imp 1378 34972
imp 35173 89
imp 35174 89
all 35175
imp 35176 89
imp 34958 35177
imp 1248 35178
imp 35179 89
imp 35172 35180
imp 35181 89
imp 35182 89
imp 1349 35183
imp 35184 89
imp 34892 35185
imp 34886 35186
imp 1224 35187
imp 34958 35188
imp 1248 35189
= 371 4086
imp 35191 89
all 35192
imp 35193 89
= 887 0
imp 35195 1415
= 8 13282
imp 35197 89
all 35198
imp 35199 89
s 13282
+ 35201 1
= 35202 845
imp 35203 89
all 35204
imp 35205 89
imp 35206 89
imp 35200 35207
imp 35208 89
imp 35209 89
imp 1586 35210
imp 35211 89
imp 35212 89
all 35213
imp 35214 89
imp 35194 35215
imp 1552 35216
imp 35217 89
imp 35196 35218
imp 35219 89
imp 35220 89
imp 1571 35221
imp 35222 89
imp 34968 35223
imp 34962 35224
imp 3537 35225
imp 35194 35226
imp 1552 35227
all 35228
= 254 1012
imp 35230 89
all 35231
imp 35232 89
imp 35233 89
imp 544 35234
imp 35235 89
imp 35236 89
imp 3050 35237
imp 35238 89
imp 35239 89
all 35240
imp 35241 89
imp 654 35242
imp 2511 35243
imp 35244 89
imp 1417 35245
imp 35246 89
imp 35247 89
imp 3036 35248
imp 35249 89
imp 15776 35250
imp 476 35251
imp 3659 35252
imp 654 35253
imp 2511 35254
all 35255
all 35256
spec 1859 127 4982
spec 35257 401 35258
spec 35229 5 35259
spec 35190 1 35260
mp 1427 35261 4982
spec 375 183 4982
mp 34882 35262 35263
mp 1798 35264 4982
= 752 1907
imp 35266 89
all 35267
imp 35268 89
= 25 253
imp 35270 89
all 35271
imp 35272 89
imp 3425 123
imp 35273 35274
spec 139 183 24098
spec 35275 401 35276
mp 1906 35277 4982
spec 117 183 4982
mp 35269 35278 35279
mp 34793 35265 35280
mp 34799 35281 4982
mp 35170 35171 35282
intro 35283
mp 34988 4982 35284
intro 35285
mp 34800 35156 35286
intro 35287
dne 35288
intro 35289
mp 1912 4982 4982
intro 35291
intro 35292
mp 1914 4982 35293
intro 35294
dne 35295
mp 1912 35290 35296
intro 35297
mp 1906 4982 4982
intro 35299
intro 35300
mp 1914 4982 35301
intro 35302
dne 35303
mp 1906 35298 35304
intro 35305
mp 1915 4982 4982
intro 35307
intro 35308
mp 1917 4982 35309
intro 35310
dne 35311
mp 1915 35306 35312
intro 35313
mp 1798 4982 4982
intro 35315
intro 35316
mp 1917 4982 35317
intro 35318
dne 35319
mp 1798 35314 35320
intro 35321
mp 1918 35322 4982
mp 34988 4982 35323
intro 35324
gen 35325
mp 1920 34952 35326
intro 35327
dne 35328
mp 34912 4982 35329
intro 35330
gen 35331
mp 1931 4982 35332
intro 35333
dne 35334
intro 35335
gen 35336
mp 34821 34876 35337
intro 35338
gen 35339
mp 1935 34783 35340
intro 35341
= 7 1758
imp 35343 89
all 35344
imp 35345 89
= 752 398
imp 35347 89
all 35348
imp 35349 89
imp 35350 89
imp 476 35351
imp 35352 89
imp 35353 89
imp 4836 35354
imp 35355 89
imp 35356 89
all 35357
imp 35358 89
imp 437 35359
imp 1427 35360
imp 35361 89
imp 12413 35362
imp 35363 89
imp 35364 89
imp 4825 35365
imp 35366 89
imp 1870 35367
imp 219 35368
imp 1057 35369
imp 437 35370
imp 1427 35371
imp 1279 3545
imp 35373 89
imp 35374 89
all 35375
imp 35376 89
imp 654 35377
imp 1248 35378
imp 35379 89
imp 1417 35380
imp 35381 89
imp 35382 89
imp 2316 35383
imp 35384 89
imp 35350 35385
imp 476 35386
imp 1129 35387
imp 654 35388
imp 1248 35389
all 35390
imp 1586 3667
imp 35392 89
imp 35393 89
all 35394
imp 35395 89
imp 654 35396
imp 1552 35397
imp 35398 89
imp 1417 35399
imp 35400 89
imp 35401 89
imp 1571 35402
imp 35403 89
imp 5846 35404
imp 476 35405
imp 3537 35406
imp 654 35407
imp 1552 35408
all 35409
all 35410
spec 1859 17 4982
spec 35411 1 35412
spec 35391 5 35413
spec 35372 1 35414
mp 1480 35415 4982
mp 441 35416 16351
mp 875 35417 4982
mp 107 35418 11676
= 11566 1758
imp 35420 89
all 35421
imp 35422 89
spec 11587 1379 11589
mp 11574 35424 11626
= 3096 1758
imp 35426 89
all 35427
imp 35428 89
= 11566 163
imp 35430 89
all 35431
imp 35432 89
= 11581 161
imp 35434 89
all 35435
imp 35436 89
= 162 5
imp 35438 89
all 35439
imp 35440 89
imp 35441 11585
imp 35437 35442
spec 11647 70 11648
spec 35443 1379 35444
= 11581 2124
imp 35446 89
all 35447
imp 35448 89
imp 123 35449
imp 437 35450
imp 1427 35451
= 11581 2092
imp 35453 89
all 35454
imp 35455 89
imp 123 35456
imp 437 35457
imp 1248 35458
all 35459
spec 11666 17 11667
spec 35460 1 35461
spec 35452 1 35462
mp 1480 35463 4982
mp 441 35464 16351
mp 107 35465 11676
mp 35433 35445 35466
imp 33195 35441
spec 125 70 4982
spec 35468 1379 35469
mp 10927 35470 19259
mp 35429 35467 35471
mp 35423 35425 35472
mp 35346 35419 35473
intro 35474
intro 35475
gen 35476
gen 35477
gen 35478
mp 1892 35342 35479
intro 35480
imp 1007 441
all 35482
imp 1862 35483
all 35484
imp 979 441
all 35486
ind 1862
imp 1757 980
spec 982 5 4982
spec 35489 1 35490
mp 979 35491 4982
subst 3823 1 51 35492 5798
spec 107 51 4982
subst 441 51 1 35493 35494
intro 35495
gen 35496
mp 35487 35488 35497
= 5 19220
imp 35499 89
imp 4836 35500
imp 35501 89
imp 35502 89
all 35503
imp 35504 89
imp 4113 35505
imp 880 1115
all 35507
all 35508
imp 35509 996
imp 35510 89
imp 35511 89
imp 393 35512
imp 35513 89
imp 35514 89
all 35515
imp 35516 89
imp 35517 89
all 35518
imp 35519 89
= 5 19248
imp 35521 89
imp 1279 35522
imp 35523 89
imp 35524 89
all 35525
imp 35526 89
imp 35520 35527
all 35528
spec 1068 17 4982
spec 35529 5 35530
spec 35506 1 35531
mp 1007 35532 4982
mp 1059 4982 4982
intro 35534
intro 35535
mp 1061 4982 35536
intro 35537
dne 35538
subst 2025 5 1058 35539 6752
spec 448 1 4982
spec 447 127 35541
imp 4836 441
spec 35543 1 4982
mp 1057 4982 4982
intro 35545
intro 35546
mp 1061 4982 35547
intro 35548
dne 35549
mp 1057 35544 35550
mp 441 35542 35551
mp 540 35552 4982
subst 441 1058 5 35540 35553
mp 437 4982 35554
intro 35555
gen 35556
mp 1064 35533 35557
intro 35558
dne 35559
intro 35560
gen 35561
intro 35562
gen 35563
mp 35485 35498 35564
intro 35565
gen 35566
mp 1865 35481 35567
intro 35568
imp 8894 1896
imp 1248 35570
spec 10615 127 10616
spec 35571 51 35572
mp 1427 35573 4982
mp 1414 35574 4982
mp 7006 10612 35575
intro 35576
dne 35577
intro 35578
mp 1416 4982 35579
imp 722 441
imp 540 35581
spec 7808 17 7809
spec 35582 0 35583
mp 654 35584 4982
imp 5869 722
spec 125 17 4982
spec 35586 0 35587
mp 1233 35588 4982
mp 34098 35585 35589
mp 1945 7805 35590
intro 35591
dne 35592
intro 35593
mp 1417 4982 35594
spec 1841 1 4982
mp 476 4982 4982
mp 1803 35597 4982
intro 35598
mp 1806 35315 35599
intro 35600
mp 1809 35596 35601
intro 35602
intro 35603
intro 35604
mp 1845 35595 35605
intro 35606
mp 1848 35580 35607
intro 35608
intro 35609
intro 35610
intro 35611
intro 35612
intro 35613
gen 35614
gen 35615
gen 35616
gen 35617
mp 1860 35569 35618
intro 35619
imp 219 89
spec 251 1 4982
spec 250 5 35622
mp 35621 35623 4982
mp 201 4982 35624
intro 35625
dne 35626
intro 35627
gen 35628
gen 35629
mp 1830 35620 35630
intro 35631
mp 1817 4982 4982
intro 35633
intro 35634
mp 1819 4982 35635
intro 35636
dne 35637
mp 1814 4982 4982
intro 35639
intro 35640
mp 1816 35638 35641
intro 35642
dne 35643
mp 1480 35644 4982
mp 437 35645 4982
intro 35646
intro 35647
intro 35648
gen 35649
gen 35650
gen 35651
mp 1826 35632 35652
intro 35653
imp 955 421
imp 35655 89
imp 35656 89
imp 393 35657
imp 35658 89
imp 35659 89
all 35660
imp 35661 89
imp 35662 89
all 35663
imp 35664 89
= 7 11575
imp 35666 89
all 35667
imp 35668 89
imp 35669 89
imp 441 35670
imp 35671 89
imp 35672 89
imp 35665 35673
imp 35674 89
spec 1769 51 4982
spec 432 5 4982
mp 35665 4982 35677
mp 441 4982 4982
= 1 11575
spec 56 5 4982
refl 379
law 35682
subst 35680 379 5 35681 35683
subst 201 5 379 35684 4982
mp 35669 35679 35685
intro 35686
mp 35672 35678 35687
intro 35688
mp 35675 35676 35689
intro 35690
intro 35691
intro 35692
mp 1773 32796 35693
intro 35694
mp 1776 34738 35695
intro 35696
intro 35697
gen 35698
gen 35699
mp 1782 35654 35700
intro 35701
spec 7760 1 7761
imp 2378 89
all 35704
imp 35705 89
imp 2706 89
all 35707
imp 35708 89
spec 35707 5 4982
spec 2404 1 4982
mp 1444 35711 4982
intro 35712
mp 2406 35710 35713
intro 35714
mp 35709 4982 35715
intro 35716
gen 35717
mp 1621 4982 35718
intro 35719
dne 35720
mp 35706 4982 35721
intro 35722
gen 35723
mp 1734 35703 35724
intro 35725
dne 35726
gen 35727
gen 35728
mp 1737 35702 35729
intro 35730
imp 249 7760
all 35732
all 35733
imp 9478 7760
imp 249 7787
all 35736
spec 35737 208 4982
spec 35735 1 35738
mp 9474 35739 9482
gen 35740
intro 35741
all 35735
imp 35733 35743
all 35744
imp 3134 1735
all 35746
ind 35733
mp 35747 35748 9512
imp 1414 1468
imp 1415 1468
imp 16994 9263
imp 35752 89
imp 35753 89
all 35754
imp 35755 89
imp 1702 1433
imp 1427 35757
imp 35758 89
imp 35756 35759
imp 35760 89
imp 35761 89
imp 35751 35762
imp 35763 89
imp 35764 89
imp 35750 35765
imp 35766 89
imp 35767 89
all 35768
imp 35769 89
spec 7758 0 4982
= 64 5
imp 35772 89
imp 34698 35773
imp 35774 89
imp 35775 89
all 35776
imp 35777 89
imp 207 1482
imp 1480 35779
imp 35780 89
imp 35778 35781
imp 35782 89
imp 35783 89
imp 1739 35784
imp 35785 89
imp 35786 89
imp 34687 35787
imp 35788 89
spec 35768 1 4982
mp 34687 4982 32795
imp 1746 421
imp 35792 89
imp 35793 89
imp 393 35794
imp 35795 89
imp 35796 89
all 35797
imp 35798 89
imp 35799 89
all 35800
imp 35801 89
imp 56 89
imp 35802 35803
imp 35804 89
spec 35776 51 4982
spec 432 17 4982
mp 35802 4982 35807
mp 56 35808 9415
intro 35809
mp 35805 35806 35810
intro 35811
mp 35778 4982 35812
mp 35780 35813 34623
intro 35814
mp 35783 32796 35815
intro 35816
mp 35786 35791 35817
intro 35818
mp 35789 35790 35819
intro 35820
mp 35770 35771 35821
intro 35822
mp 7760 4982 35823
intro 35824
imp 2474 89
all 35826
imp 35827 89
imp 599 7798
spec 35829 1 4982
= 11566 17
imp 35831 89
all 35832
imp 35833 89
spec 11587 5 11589
mp 11574 35835 11626
= 2227 17
imp 35837 89
all 35838
imp 35839 89
= 11566 2124
imp 35841 89
all 35842
imp 35843 89
= 11581 11066
imp 35845 89
all 35846
imp 35847 89
= 11067 5
imp 35849 89
all 35850
imp 35851 89
imp 35852 11585
imp 35848 35853
spec 11647 450 11648
spec 35854 5 35855
= 11581 27128
imp 35857 89
all 35858
imp 35859 89
imp 123 35860
imp 437 35861
imp 1552 35862
all 35863
spec 11666 127 11667
spec 35864 1 35865
spec 35459 1 35866
mp 1427 35867 16058
subst 28114 0 1 9644 16424
subst 2232 450 0 35869 30548
mp 1415 4982 35870
intro 35871
mp 206 35872 9528
intro 35873
mp 7482 9525 35874
mp 441 35868 35875
mp 107 35876 11676
mp 35844 35856 35877
imp 16421 35852
spec 125 450 4982
spec 35879 5 35880
mp 928 35881 4982
mp 35840 35878 35882
mp 35834 35836 35883
mp 249 35830 35884
imp 3066 89
all 35886
imp 35887 89
imp 16253 89
all 35889
imp 35890 89
imp 6459 2586
imp 35892 89
imp 35893 89
all 35894
imp 35895 89
imp 35896 3316
imp 35897 89
imp 35898 89
imp 5645 35899
imp 35900 89
imp 35901 89
imp 6445 35902
imp 35903 89
imp 35904 89
all 35905
imp 35906 89
imp 35907 89
all 35908
imp 35909 89
imp 2550 22292
imp 2523 22292
imp 17598 2570
all 35913
all 35914
imp 35915 18260
imp 35916 89
imp 35917 89
imp 393 35918
imp 35919 89
imp 35920 89
all 35921
imp 35922 89
imp 35923 89
all 35924
imp 35925 89
imp 35926 2634
imp 35927 89
imp 35928 89
all 35929
imp 35930 89
imp 35931 2642
imp 35932 89
imp 35933 89
imp 35912 35934
imp 35935 89
imp 35936 89
imp 35911 35937
imp 35938 89
imp 35939 89
all 35940
imp 35941 89
spec 35908 183 4982
imp 2820 22290
imp 1509 22290
imp 17928 2839
all 35946
all 35947
imp 35948 17947
imp 35949 89
imp 35950 89
imp 393 35951
imp 35952 89
imp 35953 89
all 35954
imp 35955 89
imp 35956 89
all 35957
imp 35958 89
imp 35959 24644
imp 35960 89
imp 35961 89
all 35962
imp 35963 89
imp 1553 2866
imp 2511 35965
imp 35966 89
imp 35964 35967
imp 35968 89
imp 35969 89
imp 35945 35970
imp 35971 89
imp 35972 89
imp 35944 35973
imp 35974 89
spec 35940 5 4982
mp 2820 4982 4982
intro 35977
dne 35978
intro 35979
mp 35944 4982 35980
mp 1509 4982 4982
intro 35982
dne 35983
intro 35984
mp 35945 4982 35985
imp 4082 1527
all 35987
all 35988
= 25099 4088
imp 35990 89
all 35991
imp 35992 89
+ 4093 25097
= 17 35994
imp 35995 89
all 35996
imp 35997 89
imp 35998 89
imp 35993 35999
imp 36000 89
imp 36001 89
imp 35989 36002
imp 36003 89
imp 36004 89
imp 393 36005
imp 36006 89
imp 36007 89
all 36008
imp 36009 89
imp 36010 89
all 36011
imp 36012 89
* 17056 5
= 36014 142
imp 36015 89
imp 36013 36016
imp 36017 89
spec 35962 17056 4982
= 25130 17933
imp 36020 89
all 36021
imp 36022 89
+ 17938 25128
= 17 36024
imp 36025 89
all 36026
imp 36027 89
imp 36028 89
imp 36023 36029
imp 36030 89
imp 36031 89
imp 35948 36032
imp 36033 89
imp 36034 89
imp 393 36035
imp 36036 89
imp 36037 89
all 36038
imp 36039 89
imp 36040 89
all 36041
imp 36042 89
imp 2892 36043
imp 880 2570
all 36045
all 36046
* 127 1511
s 36048
+ 36049 1
= 36050 889
imp 36051 89
all 36052
imp 36053 89
+ 894 36048
= 17 36055
imp 36056 89
all 36057
imp 36058 89
imp 36059 89
imp 36054 36060
imp 36061 89
imp 36062 89
imp 36047 36063
imp 36064 89
imp 36065 89
imp 393 36066
imp 36067 89
imp 36068 89
all 36069
imp 36070 89
imp 36071 89
all 36072
imp 36073 89
imp 9767 36074
all 36075
spec 917 673 4982
spec 36076 17 36077
spec 36044 1 36078
mp 1586 36079 4982
mp 36013 4982 36080
* 845 17
= 36082 1
* 673 64
* 680 1949
= 36085 1
= 36085 2861
refl 36084
law 36088
subst 36087 64 127 4982 36089
subst 36086 27531 142 4982 36090
* 1 937
= 1 36085
* 1 27128
* 5 27740
= 36095 59
refl 36094
law 36097
subst 36096 27128 937 27843 36098
spec 33304 5 33305
* 1554 5
* 27418 17
= 36102 1379
refl 36101
law 36104
subst 36103 1554 17056 33310 36105
= 1 36102
spec 27481 5 33315
subst 36107 36101 36084 36108 36105
subst 36086 36101 36014 36106 36109
subst 36086 36014 36094 36100 36110
subst 36086 36094 36092 36099 36111
subst 36093 36084 36092 36112 36089
subst 36083 36094 36092 36099 36100
subst 36083 36092 36084 36113 36114
subst 36083 36084 142 36091 36115
mp 36015 36081 36116
intro 36117
mp 36018 36019 36118
intro 36119
mp 35964 4982 36120
mp 2511 4982 4982
= 2861 0
mul0 673
law 36124
subst 36123 0 127 15144 36125
= 1 26009
refl 27531
law 36128
subst 36127 27531 142 4982 36129
subst 15386 27531 0 36126 36130
mp 1509 4982 36131
intro 36132
mp 1387 36122 36133
intro 36134
intro 36135
mp 35966 36121 36136
intro 36137
mp 35969 35986 36138
intro 36139
mp 35972 35981 36140
intro 36141
mp 35975 35976 36142
intro 36143
mp 35942 35943 36144
intro 36145
intro 36146
mp 1280 4982 4982
intro 36148
intro 36149
mp 4298 4982 36150
intro 36151
dne 36152
mp 1280 36147 36153
intro 36154
mp 1586 4982 4982
intro 36156
intro 36157
mp 4298 4982 36158
intro 36159
dne 36160
mp 1586 36155 36161
intro 36162
mp 4299 36163 4982
mp 35910 4982 36164
intro 36165
gen 36166
mp 4301 4982 36167
intro 36168
dne 36169
intro 36170
mp 4304 4982 4982
intro 36172
intro 36173
mp 4306 4982 36174
intro 36175
dne 36176
mp 4304 36171 36177
intro 36178
mp 4302 4982 4982
intro 36180
intro 36181
mp 4306 4982 36182
intro 36183
dne 36184
mp 4302 36179 36185
intro 36186
mp 4307 4982 4982
intro 36188
intro 36189
mp 4309 4982 36190
intro 36191
dne 36192
mp 4307 36187 36193
intro 36194
mp 4309 4982 28540
intro 36196
dne 36197
mp 1417 36195 36198
intro 36199
mp 4310 4982 4982
intro 36201
intro 36202
mp 4312 4982 36203
intro 36204
dne 36205
mp 4310 36200 36206
intro 36207
mp 1571 4982 4982
intro 36209
intro 36210
mp 4312 4982 36211
intro 36212
dne 36213
mp 1571 36208 36214
intro 36215
mp 4313 36216 4982
mp 35891 4982 36217
intro 36218
gen 36219
mp 4315 4982 36220
intro 36221
dne 36222
mp 35888 4982 36223
intro 36224
gen 36225
mp 7786 35885 36226
intro 36227
dne 36228
mp 35828 4982 36229
intro 36230
gen 36231
mp 930 4982 36232
intro 36233
dne 36234
mp 7760 4982 36235
intro 36236
mp 1482 35825 36237
intro 36238
dne 36239
mp 7760 4982 36240
intro 36241
mp 206 4982 4982
intro 36243
dne 36244
intro 36245
intro 36246
mp 35780 35813 36247
intro 36248
mp 35783 32796 36249
intro 36250
mp 35786 35791 36251
intro 36252
mp 35789 35790 36253
intro 36254
mp 35770 35771 36255
intro 36256
mp 7760 4982 36257
intro 36258
mp 207 36242 36259
intro 36260
dne 36261
mp 7760 4982 36262
intro 36263
intro 16341
mp 35780 35813 36265
intro 36266
mp 35783 32796 36267
intro 36268
mp 35786 35791 36269
intro 36270
mp 35789 35790 36271
intro 36272
mp 35770 35771 36273
intro 36274
mp 7760 4982 36275
intro 36276
mp 34670 36264 36277
intro 36278
dne 36279
intro 36280
imp 2186 7798
spec 36282 1 4982
mp 599 36283 9673
intro 36284
gen 36285
mp 35737 36281 36286
intro 36287
gen 36288
intro 36289
gen 36290
mp 35745 35749 36291
mp 35734 35742 36292
gen 36293
mp 1737 35731 36294
intro 36295
= 1721 11326
imp 36297 89
all 36298
imp 36299 89
= 1140 20581
imp 36301 89
all 36302
imp 36303 89
+ 20581 1
= 36305 5
imp 36306 89
all 36307
imp 36308 89
= 1140 5
imp 36310 89
all 36311
imp 36312 89
imp 36309 36313
imp 36304 36314
s 14533
+ 36316 1
= 36317 17
imp 36318 89
all 36319
imp 36320 89
= 36317 5
imp 36322 89
all 36323
imp 36324 89
imp 123 36325
imp 36321 36326
all 36327
s 163
spec 140 36329 4982
spec 36328 18757 36330
spec 36315 70 36331
+ 161 51
+ 36333 1
= 36334 11326
imp 36335 89
all 36336
imp 36337 89
= 1721 36333
imp 36339 89
all 36340
imp 36341 89
+ 1138 51
= 1140 36343
imp 36344 89
all 36345
imp 36346 89
+ 36343 1
= 36348 5
imp 36349 89
all 36350
imp 36351 89
imp 36352 36313
imp 36347 36353
+ 163 51
spec 36328 36355 36330
spec 36354 18757 36356
= 36329 36355
= 1720 1
imp 36359 36313
spec 125 36329 4982
spec 36360 36355 36361
+ 51 1758
= 1 36333
= 36333 1
+ 1758 51
+ 2740 1
+ 1 2740
= 36367 36368
spec 15 1758 4982
spec 36369 51 36370
= 36333 10581
refl 36355
law 36373
subst 36372 163 1758 27490 36374
subst 36365 36366 36363 36371 36375
subst 36364 36355 36363 36376 36374
s 1758
+ 2740 51
= 1 36379
= 36379 1
+ 1758 0
s 36382
+ 2740 0
s 36384
= 36385 208
add0 1758
law 36387
refl 36383
law 36389
subst 36386 36382 1758 36388 36390
addS 1758 0
law 36392
subst 36381 36383 36378 36391 36393
refl 36366
law 36395
subst 36380 36366 36378 36394 36396
= 1720 208
refl 36329
law 36399
subst 36398 163 1758 27490 36400
subst 36359 36378 36366 36397 36401
subst 36359 36366 36363 36371 36402
subst 36359 36363 36355 36377 36403
mp 36358 36362 36404
mp 36342 36357 36405
+ 161 17
+ 36407 1
= 36408 11326
imp 36409 89
all 36410
imp 36411 89
= 36334 36407
imp 36413 89
all 36414
imp 36415 89
+ 1138 127
= 36348 36417
imp 36418 89
all 36419
imp 36420 89
+ 36417 1
= 36422 5
imp 36423 89
all 36424
imp 36425 89
imp 36426 36352
imp 36421 36427
+ 14533 51
+ 36429 1
= 36430 17
imp 36431 89
all 36432
imp 36433 89
= 36430 5
imp 36435 89
all 36436
imp 36437 89
imp 123 36438
imp 36434 36439
all 36440
+ 163 5
spec 140 36355 4982
spec 36441 36442 36443
spec 36428 18757 36444
= 162 161
imp 36446 89
all 36447
imp 36448 89
= 28185 1138
imp 36450 89
all 36451
imp 36452 89
+ 1138 5
= 36348 36454
imp 36455 89
all 36456
imp 36457 89
imp 441 36458
imp 36453 36459
+ 14533 1
= 36461 14533
imp 36462 89
all 36463
imp 36464 89
+ 14533 17
+ 36466 1
+ 14533 5
= 36467 36468
imp 36469 89
all 36470
imp 36471 89
imp 123 36472
imp 36465 36473
all 36474
+ 14550 1
= 36476 127
imp 36477 89
all 36478
imp 36479 89
+ 14550 17
+ 36481 1
= 36482 150
imp 36483 89
all 36484
imp 36485 89
imp 123 36486
imp 36480 36487
all 36488
all 36489
spec 159 163 4982
spec 36490 163 36491
spec 36475 51 36492
spec 36460 5 36493
spec 107 163 4982
mp 36449 36494 36495
mp 437 36496 4982
mp 36416 36445 36497
= 36442 18757
= 36407 1
imp 36500 36426
spec 125 36442 4982
spec 36501 18757 36502
+ 5 1758
= 1 11326
= 11326 1
* 19113 5
* 17030 17
= 36508 1
+ 379 163
+ 11575 161
= 36511 1
+ 5 163
+ 17 161
= 36514 25
refl 36513
law 36516
subst 36515 163 1758 27490 36517
+ 1 161
= 36511 36519
refl 36510
law 36521
subst 36520 379 5 35681 36522
subst 36512 36513 36504 36518 36523
* 17030 1
+ 55 1428
= 36525 36526
spec 10547 127 10548
spec 36527 5 36528
subst 36509 36510 36504 36524 36529
= 11326 1379
= 253 1
= 1 17059
= 17059 1
= 17067 208
refl 17860
law 36536
subst 36535 17859 127 32196 36537
addS 127 0
law 36539
subst 36534 17860 276 36538 36540
refl 17855
law 36542
subst 36533 17855 276 36541 36543
subst 36532 17855 19113 19131 36544
refl 18757
law 36546
subst 36531 276 19113 36545 36547
subst 36506 36507 36504 36530 36548
subst 36505 18757 36504 36549 36547
+ 1758 5
spec 36369 5 36370
= 36407 42
refl 36442
law 36554
subst 36553 163 1758 27490 36555
subst 36500 36551 36504 36552 36556
subst 36500 36504 18757 36550 36557
mp 36499 36503 36558
mp 36412 36498 36559
mp 36338 36406 36560
mp 36300 36332 36561
= 36305 2124
imp 36563 89
all 36564
imp 36565 89
imp 136 36566
imp 24994 36567
= 10777 2092
imp 36569 89
all 36570
imp 36571 89
imp 123 36572
imp 25028 36573
all 36574
* 1296 17
+ 36576 1
= 36577 163
imp 36578 89
all 36579
imp 36580 89
imp 123 36581
imp 25061 36582
all 36583
all 36584
spec 172 276 4982
spec 36585 17 36586
spec 36575 5 36587
spec 36568 1 36588
mp 1719 36589 4982
mp 123 36590 4982
mp 11331 36562 36591
intro 36592
intro 36593
intro 36594
gen 36595
gen 36596
gen 36597
gen 36598
mp 1732 36296 36599
intro 36600
= 69 0
= 0 69
= 371 529
imp 36604 89
all 36605
imp 36606 89
spec 7483 69 7484
spec 13505 5 13506
mp 654 36609 16051
mp 1415 4982 18415
intro 36611
mp 18367 18374 36612
mp 437 36610 36613
mp 36607 36608 36614
subst 30208 69 0 4982 27304
mp 36603 36615 36616
intro 36617
= 48 529
imp 36619 89
all 36620
imp 36621 89
spec 1636 69 4982
= 70 529
imp 36624 89
all 36625
imp 36626 89
= 450 529
imp 36628 89
all 36629
imp 36630 89
imp 27165 3081
all 36632
imp 2901 1686
all 36634
imp 36635 89
imp 454 36636
imp 36637 89
imp 36638 89
imp 18490 36639
imp 36640 89
imp 1597 1695
imp 36641 36642
all 36643
all 36644
spec 1700 17 4982
spec 36645 5 36646
spec 36633 1 36647
spec 1697 69 36648
mp 1709 36649 4982
= 69 69
spec 36629 5 4982
mp 36651 36652 27304
intro 36653
mp 36631 36650 36654
= 1949 69
spec 36625 17 4982
mp 36656 36657 30209
intro 36658
mp 36627 36655 36659
subst 30259 1 0 4982 36660
mp 36622 36623 36661
mp 36602 36618 36662
intro 36663
intro 36664
intro 36665
intro 36666
gen 36667
gen 36668
gen 36669
mp 1715 36601 36670
intro 36671
mp 1432 28571 4982
mp 931 36673 4982
intro 36674
intro 36675
intro 36676
gen 36677
gen 36678
gen 36679
gen 36680
mp 1701 36672 36681
intro 36682
imp 1939 89
imp 1645 89
spec 1626 1 4982
spec 1625 51 36686
spec 124 51 8023
spec 1646 1 4982
mp 1645 36689 4982
mp 980 36688 36690
mp 1939 4982 36691
intro 36692
mp 36685 36687 36693
mp 1680 4982 36694
intro 36695
spec 1653 1 4982
spec 1652 51 36697
mp 1939 36698 4982
mp 1680 4982 36699
intro 36700
mp 36684 36696 36701
intro 36702
dne 36703
gen 36704
mp 1681 36683 36705
intro 36706
imp 2403 1349
imp 1609 1571
all 36709
imp 4186 3036
all 36711
all 36712
spec 1501 127 4982
spec 36713 17 36714
spec 36710 5 36715
spec 36708 1 36716
mp 1444 36717 4982
mp 1414 36718 4982
mp 1415 4982 36719
intro 36720
gen 36721
mp 1621 4982 36722
intro 36723
dne 36724
intro 36725
gen 36726
intro 36727
gen 36728
gen 36729
mp 1654 36707 36730
intro 36731
spec 1640 1 4982
spec 1639 51 36733
mp 1645 36734 4982
mp 97 36735 30340
intro 36736
gen 36737
mp 1647 36732 36738
intro 36739
mp 927 25195 4982
mp 207 36741 4982
mp 123 15756 36742
mp 1702 11390 4982
mp 219 36743 36744
mp 119 4982 36745
intro 36746
subst 119 0 5 11376 4982
intro 36748
= 48 17
imp 36750 89
all 36751
imp 36752 89
spec 1636 5 4982
subst 592 1 0 4982 4982
mp 36753 36754 36755
mp 1415 36749 36756
subst 3823 1 5 36757 5798
mp 119 4982 36758
intro 36759
mp 207 36747 36760
intro 36761
dne 36762
mp 119 4982 36763
intro 36764
subst 2232 0 1 9644 4982
intro 36766
mp 206 36767 11444
mp 119 4982 36768
intro 36769
mp 1702 36765 36770
intro 36771
dne 36772
intro 36773
intro 36774
gen 36775
gen 36776
mp 1641 36740 36777
intro 36778
subst 28336 48 5 4982 28333
subst 2232 48 0 28337 36780
mp 1415 4982 36781
intro 36782
gen 36783
mp 1634 4982 36784
intro 36785
dne 36786
intro 36787
gen 36788
mp 1637 36779 36789
intro 36790
all 3115
imp 36792 89
= 128 163
imp 36794 89
all 36795
imp 36796 89
= 143 161
imp 36798 89
all 36799
imp 36800 89
imp 35441 722
imp 36801 36802
spec 12998 70 12999
spec 36803 5 36804
= 143 2124
imp 36806 89
all 36807
imp 36808 89
imp 441 36809
spec 471 17 4982
spec 36810 1 36811
mp 441 36812 9531
mp 36797 36805 36813
spec 35468 5 35469
mp 924 36815 4982
mp 36793 36814 36816
intro 36817
= 163 450
subst 36819 1 0 4982 13648
subst 33195 32185 0 32199 36820
subst 2232 70 0 36821 33208
mp 1415 4982 36822
intro 36823
mp 207 36818 36824
mp 132 4982 36825
intro 36826
gen 36827
mp 926 4982 36828
intro 36829
dne 36830
intro 36831
intro 36832
gen 36833
gen 36834
mp 1631 36791 36835
intro 36836
imp 1233 1468
= 1058 127
imp 36839 89
imp 16994 36840
imp 36841 89
imp 36842 89
all 36843
imp 36844 89
imp 2150 89
imp 1234 36846
imp 1427 36847
imp 36848 89
imp 36845 36849
imp 36850 89
imp 36851 89
imp 36838 36852
imp 36853 89
imp 36854 89
imp 35750 36855
imp 36856 89
imp 1348 1468
imp 24400 2359
imp 36859 89
imp 36860 89
all 36861
imp 36862 89
imp 36863 2367
imp 36864 89
imp 36865 89
imp 9688 36866
imp 36867 89
imp 36868 89
imp 36858 36869
imp 36870 89
imp 36871 1233
imp 1403 36872
imp 4257 30741
imp 24684 36874
all 36875
all 36876
all 30740
all 36878
imp 3308 1543
imp 36880 89
imp 36881 89
all 36882
imp 36883 89
imp 1553 28830
imp 3272 36885
imp 36886 89
imp 36884 36887
imp 36888 89
imp 36889 89
imp 1510 36890
imp 36891 89
imp 36892 89
imp 3294 36893
imp 36894 89
imp 9947 1610
imp 36895 36896
all 36897
all 36898
all 36899
all 36900
spec 1617 127 4982
spec 36901 17 36902
spec 36879 5 36903
spec 36877 1 36904
spec 1613 0 36905
spec 36873 17 36906
mp 1444 36907 4982
mp 35750 4982 32795
mp 36838 4982 32795
imp 16886 421
imp 36911 89
imp 36912 89
imp 393 36913
imp 36914 89
imp 36915 89
all 36916
imp 36917 89
imp 36918 89
all 36919
imp 36920 89
= 11575 17
imp 36922 89
imp 36921 36923
imp 36924 89
spec 36843 51 4982
spec 432 127 4982
mp 36921 4982 36927
spec 56 17 4982
mp 36922 36928 36929
intro 36930
mp 36925 36926 36931
intro 36932
mp 36845 4982 36933
mp 36848 36934 34623
intro 36935
mp 36851 36910 36936
intro 36937
mp 36854 36909 36938
intro 36939
mp 36857 36908 36940
mp 1415 4982 36941
intro 36942
gen 36943
mp 1621 4982 36944
intro 36945
dne 36946
intro 36947
gen 36948
intro 36949
gen 36950
gen 36951
mp 1627 36837 36952
intro 36953
imp 3395 8034
imp 8894 36955
spec 229 127 4982
spec 36956 5 36957
imp 1541 2416
all 36959
imp 36960 1329
imp 1329 36960
imp 36962 89
imp 36961 36963
imp 1586 1587
all 36965
imp 2892 2633
all 36967
imp 8206 2536
all 36969
imp 36970 11065
imp 11065 36970
imp 36972 89
imp 36971 36973
imp 36974 89
imp 2902 36975
imp 36968 36976
imp 2524 36977
imp 2511 36978
all 24737
imp 17815 2515
all 36981
imp 36982 8360
imp 8360 36982
imp 36984 89
imp 36983 36985
imp 36986 89
imp 2602 36987
imp 36980 36988
imp 2596 36989
imp 2595 36990
all 36991
imp 17182 658
all 36993
imp 36994 13604
imp 13604 36994
imp 36996 89
imp 36995 36997
imp 36998 89
imp 3279 36999
imp 31640 37000
imp 1234 37001
imp 3272 37002
all 37003
all 37004
imp 6590 1280
all 37006
imp 8500 658
all 37008
imp 37009 1329
imp 1329 37009
imp 37011 89
imp 37010 37012
imp 37013 89
imp 6605 37014
imp 37007 37015
imp 1234 37016
imp 6599 37017
all 37018
all 37019
all 37020
spec 1342 255 4982
spec 37021 127 37022
spec 37005 142 37023
spec 36992 5 37024
spec 36979 1 37025
mp 1552 37026 24092
mp 1553 37027 4982
imp 3032 36968
imp 16438 36980
all 37030
imp 12121 31640
all 37032
all 37033
spec 1449 255 4982
spec 37034 142 37035
spec 37031 5 37036
spec 37029 1 37037
mp 1609 37038 4982
mp 36966 37028 37039
imp 3032 3023
imp 16438 2604
all 37042
imp 12121 12112
all 37044
all 37045
spec 1454 255 4982
spec 37046 142 37047
spec 37043 5 37048
spec 37041 1 37049
mp 1609 37050 4982
mp 1552 37051 24092
mp 1553 37052 4982
mp 1598 37040 37053
mp 36961 4982 4982
intro 37055
intro 37056
mp 36964 37054 37057
intro 37058
dne 37059
imp 30713 36970
imp 2668 2515
all 37062
imp 16438 37063
all 37064
imp 6459 658
all 37066
imp 12121 37067
all 37068
all 37069
spec 1461 255 4982
spec 37070 142 37071
spec 37065 127 37072
spec 37061 17 37073
mp 1570 37074 4982
mp 36960 37060 37075
mp 1329 36958 37076
imp 1586 2416
all 37078
imp 37079 22099
imp 22099 37079
imp 37081 89
imp 37080 37082
imp 1541 1542
all 37084
all 24711
imp 2892 2536
all 37087
imp 37088 32539
imp 32539 37088
imp 37090 89
imp 37089 37091
imp 37092 89
imp 2902 37093
imp 37086 37094
imp 2524 37095
imp 2511 37096
imp 31044 1329
imp 1329 31044
imp 37099 89
imp 37098 37100
imp 37101 89
imp 2602 37102
imp 36980 37103
imp 2596 37104
imp 2595 37105
all 37106
imp 3261 658
all 37108
imp 37109 12995
imp 12995 37109
imp 37111 89
imp 37110 37112
imp 37113 89
imp 3279 37114
imp 31640 37115
imp 1234 37116
imp 3272 37117
all 37118
all 37119
spec 37021 5 37022
spec 37120 142 37121
spec 37107 127 37122
spec 37097 17 37123
mp 1552 37124 24092
mp 1553 37125 4982
imp 30713 37086
spec 37031 127 37036
spec 37127 17 37128
mp 1570 37129 4982
mp 37085 37126 37130
imp 30713 3023
spec 37043 127 37048
spec 37132 17 37133
mp 1570 37134 4982
mp 1552 37135 24092
mp 1553 37136 4982
mp 1559 37131 37137
mp 37080 4982 4982
intro 37139
intro 37140
mp 37083 37138 37141
intro 37142
dne 37143
imp 3032 37088
spec 37065 5 37072
spec 37145 1 37146
mp 1609 37147 4982
mp 37079 37144 37148
mp 22099 37077 37149
mp 1610 4982 37150
intro 37151
imp 1586 1471
imp 37153 89
imp 37154 89
all 37155
imp 37156 89
imp 37157 24808
imp 37158 89
imp 37159 89
imp 1469 37160
imp 37161 89
imp 37162 89
imp 1571 37163
imp 37164 89
imp 2892 1471
imp 37166 89
imp 37167 89
all 37168
imp 37169 89
imp 37170 17770
imp 37171 89
imp 37172 89
imp 18103 37173
imp 37174 89
imp 37175 89
imp 2878 37176
imp 37177 89
imp 37178 1233
imp 17797 1415
all 37180
spec 1496 255 4982
spec 37181 5 37182
spec 37179 1 37183
imp 2892 24824
imp 37185 89
imp 37186 89
all 37187
imp 37188 89
imp 207 2866
imp 2511 37190
imp 37191 89
imp 37189 37192
imp 37193 89
imp 37194 89
imp 16145 37195
imp 37196 89
imp 37197 89
imp 2878 37198
imp 37199 89
subst 37200 142 0 4982 4982
mp 37165 37184 37201
subst 2025 5 0 37202 6752
imp 30590 89
imp 1541 37204
imp 37205 89
imp 37206 89
all 37207
imp 37208 89
imp 1481 1559
imp 1552 37210
imp 37211 89
imp 37209 37212
imp 37213 89
imp 37214 89
imp 24800 37215
imp 37216 89
imp 37217 89
imp 1508 37218
imp 37219 89
imp 17778 1509
spec 37181 127 37182
spec 37221 17 37222
imp 206 1509
= 19220 5
imp 37225 89
imp 8206 37226
imp 37227 89
imp 37228 89
all 37229
imp 37230 89
= 2861 142
imp 37232 89
all 37233
imp 37234 89
imp 37235 89
imp 207 37236
imp 2511 37237
imp 37238 89
imp 37231 37239
imp 37240 89
imp 37241 89
imp 37224 37242
imp 37243 89
imp 37244 89
imp 8192 37245
imp 37246 89
subst 37247 142 0 4982 4982
mp 37220 37223 37248
subst 8034 0 5 37203 37249
mp 1610 4982 37250
intro 37251
mp 1553 37152 37252
intro 37253
dne 37254
mp 1610 4982 37255
intro 37256
imp 3032 2878
imp 16438 2654
all 37259
imp 12121 6445
all 37261
all 37262
spec 1501 255 4982
spec 37263 142 37264
spec 37260 5 37265
spec 37258 1 37266
mp 1609 37267 4982
mp 1507 37268 4982
subst 2025 5 0 37269 6752
imp 30713 8192
spec 37260 127 37265
spec 37271 17 37272
mp 1570 37273 4982
mp 1507 37274 4982
subst 8034 0 5 37270 37275
mp 1610 4982 37276
intro 37277
mp 24083 37257 37278
intro 37279
dne 37280
intro 37281
intro 37282
gen 37283
gen 37284
gen 37285
gen 37286
gen 37287
gen 37288
mp 1618 36954 37289
intro 37290
mp 1414 4982 4982
intro 37292
mp 1435 4982 4982
intro 37294
intro 37295
mp 1437 4982 37296
intro 37297
dne 37298
mp 1435 37293 37299
intro 37300
mp 1423 4982 4982
intro 37302
intro 37303
mp 1437 4982 37304
intro 37305
dne 37306
mp 1423 37301 37307
intro 37308
mp 1438 4982 4982
intro 37310
intro 37311
mp 1440 4982 37312
intro 37313
dne 37314
mp 1438 37309 37315
intro 37316
mp 1440 4982 28540
intro 37318
dne 37319
mp 1417 37317 37320
intro 37321
mp 1441 4982 4982
intro 37323
intro 37324
mp 1443 4982 37325
intro 37326
dne 37327
mp 1441 37322 37328
intro 37329
mp 1416 4982 4982
intro 37331
intro 37332
mp 1443 4982 37333
intro 37334
dne 37335
mp 1416 37330 37336
intro 37337
mp 1444 37338 4982
intro 37339
intro 37340
gen 37341
gen 37342
gen 37343
gen 37344
mp 1502 37291 37345
intro 37346
mp 1468 4982 9527
intro 37348
mp 1484 4982 4982
intro 37350
intro 37351
mp 1486 4982 37352
intro 37353
dne 37354
mp 1484 37349 37355
intro 37356
mp 1476 4982 4982
intro 37358
intro 37359
mp 1486 4982 37360
intro 37361
dne 37362
mp 1476 37357 37363
intro 37364
mp 1487 4982 4982
intro 37366
intro 37367
mp 1489 4982 37368
intro 37369
dne 37370
mp 1487 37365 37371
intro 37372
mp 1469 4982 4982
intro 37374
intro 37375
mp 1489 4982 37376
intro 37377
dne 37378
mp 1469 37373 37379
intro 37380
mp 1490 4982 4982
intro 37382
intro 37383
mp 1492 4982 37384
intro 37385
dne 37386
mp 1490 37381 37387
intro 37388
mp 1467 4982 4982
intro 37390
intro 37391
mp 1492 4982 37392
intro 37393
dne 37394
mp 1467 37389 37395
intro 37396
mp 1493 37397 4982
intro 37398
gen 37399
gen 37400
gen 37401
mp 1497 37347 37402
intro 37403
spec 656 5 4982
imp 1378 1380
imp 1570 37406
imp 8206 2855
imp 37408 89
imp 37409 89
all 37410
imp 37411 89
imp 37412 2869
imp 37413 89
imp 37414 89
imp 15990 37415
imp 37416 89
imp 37417 89
imp 8192 37418
imp 37419 89
imp 1541 1587
imp 37420 37421
all 37422
imp 2632 24689
imp 37424 89
imp 37425 89
all 37426
imp 37427 89
imp 37428 24702
imp 37429 89
imp 37430 89
imp 5541 37431
imp 37432 89
imp 37433 89
imp 2617 37434
imp 37435 89
imp 3050 2633
imp 37436 37437
all 37438
all 37439
imp 3342 1381
imp 37441 89
imp 37442 89
all 37443
imp 37444 89
imp 1387 24725
imp 3272 37446
imp 37447 89
imp 37445 37448
imp 37449 89
imp 37450 89
imp 1351 37451
imp 37452 89
imp 37453 89
imp 3328 37454
imp 37455 89
imp 37456 31625
all 37457
all 37458
all 37459
spec 1409 142 4982
spec 37460 127 37461
spec 37440 17 37462
spec 37423 5 37463
spec 37407 1 37464
mp 1403 37465 4982
mp 1224 37466 4982
mp 1280 37405 37467
intro 37468
intro 37469
gen 37470
intro 37471
gen 37472
gen 37473
gen 37474
gen 37475
mp 1462 37404 37476
intro 37477
mp 1427 4982 4982
mp 1234 37479 4982
intro 37480
mp 1435 37481 37299
intro 37482
mp 1423 37483 37307
intro 37484
mp 1438 37485 37315
intro 37486
mp 1417 37487 37320
intro 37488
mp 1441 37489 37328
intro 37490
mp 1416 37491 37336
intro 37492
mp 1444 37493 4982
intro 37494
intro 37495
intro 37496
gen 37497
gen 37498
gen 37499
gen 37500
mp 1455 37478 37501
intro 37502
intro 37467
gen 37504
intro 37505
gen 37506
gen 37507
gen 37508
gen 37509
mp 1450 37503 37510
intro 37511
= 1949 142
imp 1354 1199
imp 37514 89
imp 37515 89
imp 393 37516
imp 37517 89
imp 37518 89
all 37519
imp 37520 89
imp 37521 89
all 37522
imp 37523 89
imp 1541 119
imp 17112 37525
imp 8195 16782
imp 37527 89
imp 37528 89
imp 393 37529
imp 37530 89
imp 37531 89
all 37532
imp 37533 89
imp 37534 89
all 37535
imp 37536 89
imp 8206 119
imp 37537 37538
all 37539
spec 8007 127 8008
spec 37540 1 37541
spec 37526 5 37542
mp 1378 37543 4982
mp 37524 37544 4982
subst 1542 1 5 37545 4982
intro 37546
mp 1380 4982 4982
intro 37548
intro 37549
mp 1382 4982 37550
intro 37551
dne 37552
mp 1380 37547 37553
intro 37554
mp 1382 4982 24594
intro 37556
dne 37557
mp 1378 37555 37558
intro 37559
mp 1383 37560 4982
mp 37513 4982 37561
intro 37562
gen 37563
mp 1385 4982 37564
intro 37565
dne 37566
intro 37567
mp 1394 4982 4982
intro 37569
intro 37570
mp 1396 4982 37571
intro 37572
dne 37573
mp 1394 37568 37574
intro 37575
mp 1386 4982 4982
intro 37577
intro 37578
mp 1396 4982 37579
intro 37580
dne 37581
mp 1386 37576 37582
intro 37583
mp 1397 4982 4982
intro 37585
intro 37586
mp 1399 4982 37587
intro 37588
dne 37589
mp 1397 37584 37590
intro 37591
mp 1351 4982 4982
intro 37593
intro 37594
mp 1399 4982 37595
intro 37596
dne 37597
mp 1351 37592 37598
intro 37599
mp 1400 4982 4982
intro 37601
intro 37602
mp 1402 4982 37603
intro 37604
dne 37605
mp 1400 37600 37606
intro 37607
mp 1349 4982 4982
intro 37609
intro 37610
mp 1402 4982 37611
intro 37612
dne 37613
mp 1349 37608 37614
intro 37615
mp 1403 37616 4982
intro 37617
intro 37618
gen 37619
gen 37620
gen 37621
gen 37622
gen 37623
mp 1410 37512 37624
intro 37625
imp 8077 89
all 37627
imp 7877 89
all 37629
imp 37630 89
spec 922 255 4982
spec 37631 142 37632
= 27855 255
imp 37634 89
all 37635
imp 37636 89
= 27855 2745
imp 37638 89
all 37639
imp 37640 89
= 27770 163
imp 37642 89
all 37643
imp 37644 89
imp 37645 2601
imp 1234 37646
* 161 1
= 37648 2124
imp 37649 89
all 37650
imp 37651 89
imp 37652 927
imp 1387 37653
all 37654
spec 1243 5 4982
spec 37655 673 37656
spec 37647 17 37657
subst 4190 1949 142 4982 30593
subst 15386 1949 0 30591 37659
mp 1509 4982 37660
intro 37661
mp 1702 37658 37662
= 27770 5
imp 37664 89
all 37665
imp 37666 89
subst 37667 142 1949 37659 4982
mp 37641 37663 37668
mp 24672 4982 37669
intro 37670
= 27855 5
imp 37672 89
all 37673
imp 37674 89
= 27770 17
imp 37676 89
all 37677
imp 37678 89
imp 927 37667
imp 37679 37680
* 17242 1
= 37682 17
imp 37683 89
all 37684
imp 37685 89
= 37682 5
imp 37687 89
all 37688
imp 37689 89
imp 927 37690
imp 37686 37691
all 37692
spec 935 937 4982
spec 37693 1 37694
spec 37681 142 37695
imp 17928 1527
all 37697
all 37698
= 24996 17933
imp 37700 89
all 37701
imp 37702 89
+ 17938 17242
= 17 37704
imp 37705 89
all 37706
imp 37707 89
imp 37708 89
imp 37703 37709
imp 37710 89
imp 37711 89
imp 37699 37712
imp 37713 89
imp 37714 89
imp 393 37715
imp 37716 89
imp 37717 89
all 37718
imp 37719 89
imp 37720 89
all 37721
imp 37722 89
= 254 673
imp 37724 89
all 37725
imp 37726 89
= 3396 680
imp 37728 89
all 37729
imp 37730 89
imp 17598 2839
all 37732
all 37733
s 17286
+ 37735 1
= 37736 17603
imp 37737 89
all 37738
imp 37739 89
+ 17608 17286
= 17 37741
imp 37742 89
all 37743
imp 37744 89
imp 37745 89
imp 37740 37746
imp 37747 89
imp 37748 89
imp 37734 37749
imp 37750 89
imp 37751 89
imp 393 37752
imp 37753 89
imp 37754 89
all 37755
imp 37756 89
imp 37757 89
all 37758
imp 37759 89
imp 8169 37667
imp 37760 37761
imp 37731 37762
= 5976 777
imp 37764 89
all 37765
imp 37766 89
imp 17632 2570
all 37768
all 37769
imp 37770 25041
imp 37771 89
imp 37772 89
imp 393 37773
imp 37774 89
imp 37775 89
all 37776
imp 37777 89
imp 37778 89
all 37779
imp 37780 89
imp 8295 927
imp 37781 37782
imp 37767 37783
all 37784
imp 17669 3230
all 37786
all 37787
imp 37788 25074
imp 37789 89
imp 37790 89
imp 393 37791
imp 37792 89
imp 37793 89
all 37794
imp 37795 89
imp 37796 89
all 37797
imp 37798 89
imp 6459 927
imp 37799 37800
imp 25061 37801
all 37802
all 37803
imp 8527 1199
imp 37805 89
imp 37806 89
imp 393 37807
imp 37808 89
imp 37809 89
all 37810
imp 37811 89
imp 37812 89
all 37813
imp 37814 89
imp 6590 927
imp 37815 37816
imp 147 37817
all 37818
all 37819
all 37820
spec 1231 673 4982
spec 37821 276 37822
spec 37804 255 37823
spec 37785 937 37824
spec 37763 1 37825
= 1503 142
imp 37827 89
all 37828
imp 37829 89
imp 37830 89
spec 24089 127 24090
mp 37831 37832 4982
mp 37727 37826 37833
imp 2428 1199
imp 37835 89
imp 37836 89
imp 393 37837
imp 37838 89
imp 37839 89
all 37840
imp 37841 89
imp 37842 89
all 37843
imp 37844 89
= 25130 17603
imp 37846 89
all 37847
imp 37848 89
+ 17608 25128
= 17 37850
imp 37851 89
all 37852
imp 37853 89
imp 37854 89
imp 37849 37855
imp 37856 89
imp 37857 89
imp 37734 37858
imp 37859 89
imp 37860 89
imp 393 37861
imp 37862 89
imp 37863 89
all 37864
imp 37865 89
imp 37866 89
all 37867
imp 37868 89
imp 2853 37869
spec 36076 127 36077
spec 37870 5 37871
mp 37845 37872 4982
mp 37723 37834 37873
mp 8077 37874 4982
mp 37675 37696 37875
spec 31613 1 4982
mp 8077 37877 4982
mp 548 37876 37878
mp 37637 37671 37879
intro 37880
imp 2853 1542
spec 37882 5 4982
mp 37845 37883 4982
mp 37513 37881 37884
mp 89 4982 37885
intro 37886
gen 37887
mp 37628 37633 37888
intro 37889
dne 37890
mp 89 4982 37891
intro 37892
gen 37893
mp 23958 23959 37894
intro 37895
dne 37896
intro 37897
dne 37898
intro 37899
mp 1330 4982 37900
imp 2439 89
all 37902
spec 37631 17 37632
imp 927 1432
imp 1685 37905
all 37906
spec 935 5 4982
spec 37907 1 37908
spec 933 142 37909
= 2816 255
imp 37911 89
all 37912
imp 37913 89
imp 2853 931
imp 16548 37915
imp 37914 37916
= 2546 673
imp 37918 89
all 37919
imp 37920 89
= 254 8270
imp 37922 89
all 37923
imp 37924 89
+ 8275 142
= 17 37926
imp 37927 89
all 37928
imp 37929 89
imp 37930 89
imp 37925 37931
imp 37932 89
imp 37933 89
imp 8268 37934
imp 37935 89
imp 37936 89
imp 393 37937
imp 37938 89
imp 37939 89
all 37940
imp 37941 89
imp 37942 89
all 37943
imp 37944 89
imp 24119 927
imp 37945 37946
imp 37921 37947
all 37948
imp 23718 3230
all 37950
all 37951
= 254 23723
imp 37953 89
all 37954
imp 37955 89
+ 23728 142
= 17 37957
imp 37958 89
all 37959
imp 37960 89
imp 37961 89
imp 37956 37962
imp 37963 89
imp 37964 89
imp 37952 37965
imp 37966 89
imp 37967 89
imp 393 37968
imp 37969 89
imp 37970 89
all 37971
imp 37972 89
imp 37973 89
all 37974
imp 37975 89
imp 37976 37800
imp 12158 37977
all 37978
all 37979
spec 37821 255 37822
spec 37980 127 37981
spec 37949 5 37982
spec 37917 1 37983
mp 37830 37984 4982
mp 16793 37985 4982
mp 2439 37986 4982
mp 927 37910 37987
spec 546 17 4982
spec 37882 1 4982
mp 2439 37990 4982
mp 1380 37989 37991
intro 37992
mp 548 37988 37993
mp 32943 4982 37994
intro 37995
gen 37996
mp 37903 37904 37997
intro 37998
dne 37999
intro 38000
gen 38001
intro 38002
mp 1331 37901 38003
intro 38004
intro 38005
intro 38006
intro 38007
intro 38008
gen 38009
gen 38010
gen 38011
gen 38012
gen 38013
mp 1343 37626 38014
intro 38015
spec 452 1 4982
= 142 208
imp 38018 89
all 38019
spec 213 127 4982
mp 1387 38021 4982
* 163 208
= 38023 235
* 161 208
= 38025 27343
= 161 127
imp 38026 38027
* 1138 208
= 38029 236
= 1138 5
imp 38030 38031
all 38032
spec 244 163 4982
spec 38033 17 38034
spec 38028 1 38035
= 37648 450
* 2917 17
= 38038 1
spec 19249 17 19250
subst 38039 161 2740 38040 4982
= 1 38038
* 17026 17
= 38043 1
* 142 2735
= 38045 1
* 142 70
= 37648 38047
spec 29780 5 29781
spec 38048 142 38049
subst 27553 27544 30635 38050 27549
subst 38046 27544 27554 27560 38051
subst 38046 27554 27552 27559 38052
* 142 11066
= 38054 1428
refl 30655
law 38056
subst 38055 2124 1799 27580 38057
* 17026 1
* 142 1283
= 38059 38060
spec 29780 142 29781
spec 38061 5 38062
subst 38044 30655 30635 38058 38063
subst 38044 30635 27552 38053 38064
= 38038 1379
refl 30618
law 38067
subst 38066 2217 9416 27569 38068
subst 38039 30632 27552 38065 38069
subst 38042 30618 27552 38070 38068
subst 27546 27552 30618 38071 27561
subst 27546 30618 2740 38041 38072
subst 38037 142 208 4982 38073
mp 38024 38036 38074
mp 28160 4982 38075
intro 38076
gen 38077
mp 38020 38022 38078
intro 38079
dne 38080
mp 924 38017 38081
intro 38082
mp 454 4982 38083
intro 38084
gen 38085
mp 1238 4982 38086
intro 38087
dne 38088
intro 38089
intro 38090
gen 38091
gen 38092
gen 38093
mp 1244 38016 38094
intro 38095
spec 37631 1 37632
imp 1530 18696
imp 38098 89
imp 38099 89
imp 393 38100
imp 38101 89
imp 38102 89
all 38103
imp 38104 89
imp 38105 89
all 38106
imp 38107 89
= 29616 1298
imp 38109 89
all 38110
imp 38111 89
+ 1303 27531
= 17 38113
imp 38114 89
all 38115
imp 38116 89
imp 38117 89
imp 38112 38118
imp 38119 89
imp 38120 89
imp 1530 38121
imp 38122 89
imp 38123 89
imp 393 38124
imp 38125 89
imp 38126 89
all 38127
imp 38128 89
imp 38129 89
all 38130
imp 38131 89
s 26009
+ 38133 1
= 38134 3236
imp 38135 89
all 38136
imp 38137 89
+ 3241 26009
= 17 38139
imp 38140 89
all 38141
imp 38142 89
imp 38143 89
imp 38138 38144
imp 38145 89
imp 38146 89
imp 8195 38147
imp 38148 89
imp 38149 89
imp 393 38150
imp 38151 89
imp 38152 89
all 38153
imp 38154 89
imp 38155 89
all 38156
imp 38157 89
imp 8206 16421
imp 38158 38159
imp 17815 119
imp 17153 38161
all 38162
imp 6459 119
imp 17714 38164
all 38165
all 38166
spec 1098 673 4982
spec 38167 142 38168
spec 38163 450 38169
spec 38160 17 38170
imp 672 2839
all 38172
all 38173
= 38134 18758
imp 38175 89
all 38176
imp 38177 89
+ 18763 26009
= 17 38179
imp 38180 89
all 38181
imp 38182 89
imp 38183 89
imp 38178 38184
imp 38185 89
imp 38186 89
imp 38174 38187
imp 38188 89
imp 38189 89
imp 393 38190
imp 38191 89
imp 38192 89
all 38193
imp 38194 89
imp 38195 89
all 38196
imp 38197 89
+ 1511 680
= 184 38199
imp 38200 89
all 38201
imp 38202 89
imp 38203 2839
all 38204
all 38205
s 27347
+ 38207 1
s 18570
* 38209 5
s 38210
= 38208 38211
imp 38212 89
all 38213
imp 38214 89
* 1 38211
+ 38216 27347
= 17 38217
imp 38218 89
all 38219
imp 38220 89
imp 38221 89
imp 38215 38222
imp 38223 89
imp 38224 89
imp 38206 38225
imp 38226 89
imp 38227 89
imp 393 38228
imp 38229 89
imp 38230 89
all 38231
imp 38232 89
imp 38233 89
all 38234
imp 38235 89
imp 3050 38236
imp 18712 2570
all 38238
all 38239
s 27280
+ 38241 1
= 38242 18719
imp 38243 89
all 38244
imp 38245 89
+ 18724 27280
= 17 38247
imp 38248 89
all 38249
imp 38250 89
imp 38251 89
imp 38246 38252
imp 38253 89
imp 38254 89
imp 38240 38255
imp 38256 89
imp 38257 89
imp 393 38258
imp 38259 89
imp 38260 89
all 38261
imp 38262 89
imp 38263 89
all 38264
imp 38265 89
imp 9767 38266
all 38267
= 5976 3236
imp 38269 89
all 38270
imp 38271 89
+ 3241 673
= 17 38273
imp 38274 89
all 38275
imp 38276 89
imp 38277 89
imp 38272 38278
imp 38279 89
imp 38280 89
imp 8066 38281
imp 38282 89
imp 38283 89
imp 393 38284
imp 38285 89
imp 38286 89
all 38287
imp 38288 89
imp 38289 89
all 38290
imp 38291 89
imp 29647 3230
all 38293
all 38294
imp 38295 29668
imp 38296 89
imp 38297 89
imp 393 38298
imp 38299 89
imp 38300 89
all 38301
imp 38302 89
imp 38303 89
all 38304
imp 38305 89
imp 9818 38306
all 38307
all 38308
imp 8169 38309
imp 1134 6576
all 38311
all 38312
imp 38313 1158
imp 38314 89
imp 38315 89
imp 393 38316
imp 38317 89
imp 38318 89
all 38319
imp 38320 89
imp 38321 89
all 38322
imp 38323 89
imp 9870 38324
all 38325
all 38326
imp 9767 38327
all 38328
spec 1175 673 4982
spec 38329 255 38330
spec 38310 127 38331
mp 38292 38332 4982
spec 38268 5 38333
spec 38237 1 38334
mp 3659 38335 4982
subst 38198 636 142 4982 38336
mp 38132 38171 38337
mp 38108 38338 4982
= 450 450
= 1428 2124
imp 38341 89
spec 38342 1 4982
mp 38340 38343 16460
intro 38344
subst 1287 450 17 38339 38345
mp 2150 4982 38346
intro 38347
gen 38348
mp 17010 38097 38349
intro 38350
dne 38351
mp 454 4982 38352
intro 38353
gen 38354
mp 146 4982 38355
intro 38356
dne 38357
intro 38358
intro 38359
intro 38360
gen 38361
gen 38362
gen 38363
gen 38364
gen 38365
mp 1232 38096 38366
intro 38367
imp 18809 1115
all 38369
all 38370
= 1140 18816
imp 38372 89
all 38373
imp 38374 89
+ 18821 1138
= 17 38376
imp 38377 89
all 38378
imp 38379 89
imp 38380 89
imp 38375 38381
imp 38382 89
imp 38383 89
imp 38371 38384
imp 38385 89
imp 38386 89
imp 393 38387
imp 38388 89
imp 38389 89
all 38390
imp 38391 89
imp 38392 89
all 38393
imp 38394 89
imp 35520 38395
all 38396
imp 1171 38397
all 38398
imp 18850 1027
all 38400
all 38401
= 29556 18855
imp 38403 89
all 38404
imp 38405 89
+ 18860 2217
= 17 38407
imp 38408 89
all 38409
imp 38410 89
imp 38411 89
imp 38406 38412
imp 38413 89
imp 38414 89
imp 38402 38415
imp 38416 89
imp 38417 89
imp 393 38418
imp 38419 89
imp 38420 89
all 38421
imp 38422 89
imp 38423 89
all 38424
imp 38425 89
imp 34698 38426
all 38427
ind 1171
+ 777 0
= 184 38430
imp 38431 89
all 38432
imp 38433 89
imp 38434 1115
all 38435
all 38436
+ 673 0
s 38438
* 38439 5
s 38440
= 752 38441
imp 38442 89
all 38443
imp 38444 89
* 1 38441
+ 38446 127
= 17 38447
imp 38448 89
all 38449
imp 38450 89
imp 38451 89
imp 38445 38452
imp 38453 89
imp 38454 89
imp 38437 38455
imp 38456 89
imp 38457 89
imp 393 38458
imp 38459 89
imp 38460 89
all 38461
imp 38462 89
imp 38463 89
all 38464
imp 38465 89
spec 16995 1 16996
mp 34698 38467 4982
subst 3823 1 51 38468 5798
subst 10958 51 1 38469 7707
subst 9358 59 5 38470 9355
imp 672 1115
all 38472
all 38473
imp 38474 18772
imp 38475 89
imp 38476 89
imp 393 38477
imp 38478 89
imp 38479 89
all 38480
imp 38481 89
imp 38482 89
all 38483
imp 38484 89
= 1 17859
refl 8035
law 38487
subst 38486 8035 17 17863 38488
subst 38485 17 8035 38489 4982
subst 38466 5 59 38471 38490
intro 38491
gen 38492
mp 38428 38429 38493
imp 4082 1265
all 38495
all 38496
imp 38497 4102
imp 38498 89
imp 38499 89
imp 393 38500
imp 38501 89
imp 38502 89
all 38503
imp 38504 89
imp 38505 89
all 38506
imp 38507 89
= 5 17056
imp 38509 89
imp 2439 38510
imp 38511 89
imp 38512 89
all 38513
imp 38514 89
imp 38508 38515
imp 880 1527
all 38517
all 38518
imp 38519 996
imp 38520 89
imp 38521 89
imp 393 38522
imp 38523 89
imp 38524 89
all 38525
imp 38526 89
imp 38527 89
all 38528
imp 38529 89
= 5 27027
imp 38531 89
imp 3050 38532
imp 38533 89
imp 38534 89
all 38535
imp 38536 89
imp 38530 38537
all 38538
spec 1068 142 4982
spec 38539 5 38540
spec 38516 1 38541
mp 35520 38542 4982
+ 810 1296
= 184 38544
imp 38545 89
all 38546
imp 38547 89
imp 38548 1265
all 38549
all 38550
+ 680 256
s 38552
* 38553 5
s 38554
= 36317 38555
imp 38556 89
all 38557
imp 38558 89
* 1 38555
+ 38560 14533
= 17 38561
imp 38562 89
all 38563
imp 38564 89
imp 38565 89
imp 38559 38566
imp 38567 89
imp 38568 89
imp 38551 38569
imp 38570 89
imp 38571 89
imp 393 38572
imp 38573 89
imp 38574 89
all 38575
imp 38576 89
imp 38577 89
all 38578
imp 38579 89
+ 1249 3234
= 184 38581
imp 38582 89
all 38583
imp 38584 89
imp 38585 1527
all 38586
all 38587
s 18805
* 38589 5
s 38590
= 752 38591
imp 38592 89
all 38593
imp 38594 89
* 1 38591
+ 38596 127
= 17 38597
imp 38598 89
all 38599
imp 38600 89
imp 38601 89
imp 38595 38602
imp 38603 89
imp 38604 89
imp 38588 38605
imp 38606 89
imp 38607 89
imp 393 38608
imp 38609 89
imp 38610 89
all 38611
imp 38612 89
imp 38613 89
all 38614
imp 38615 89
* 450 255
* 2124 673
= 38618 1
* 127 19248
* 142 937
= 38621 1428
subst 2025 5 19248 4982 6752
refl 38620
law 38624
subst 38622 19248 5 38623 38625
* 1 884
= 1 38621
= 38621 1
* 1058 255
spec 29768 255 29769
= 38618 17056
refl 38617
law 38633
subst 38632 450 1058 28307 38634
= 1 38618
spec 27775 255 29782
subst 38636 38617 38620 38637 38634
subst 38629 38617 38630 38635 38638
subst 38629 38630 38627 38631 38639
subst 38628 38620 38627 38640 38625
subst 38619 38630 38627 38631 38635
subst 38619 38627 38620 38641 38642
subst 38619 38620 163 38626 38643
imp 672 1527
all 38645
all 38646
* 26009 810
s 38648
+ 38649 1
= 38650 18758
imp 38651 89
all 38652
imp 38653 89
+ 18763 38648
= 17 38655
imp 38656 89
all 38657
imp 38658 89
imp 38659 89
imp 38654 38660
imp 38661 89
imp 38662 89
imp 38647 38663
imp 38664 89
imp 38665 89
imp 393 38666
imp 38667 89
imp 38668 89
all 38669
imp 38670 89
imp 38671 89
all 38672
imp 38673 89
+ 255 276
= 1 38675
= 38675 1
+ 255 19113
= 38678 1
+ 51 19088
= 38680 371
refl 19175
law 38682
subst 38681 148 19110 19339 38683
+ 255 371
+ 51 1344
= 38685 38686
spec 33624 51 33625
spec 38687 17 38688
subst 38679 19175 19226 38684 38689
= 38675 1344
refl 19103
law 38692
subst 38691 183 17843 17873 38693
subst 38677 19172 19226 38690 38694
subst 38676 19103 19226 38695 38693
subst 19292 19226 19103 38696 19344
imp 18940 1265
all 38698
all 38699
= 29616 18947
imp 38701 89
all 38702
imp 38703 89
+ 18952 27531
= 17 38705
imp 38706 89
all 38707
imp 38708 89
imp 38709 89
imp 38704 38710
imp 38711 89
imp 38712 89
imp 38700 38713
imp 38714 89
imp 38715 89
imp 393 38716
imp 38717 89
imp 38718 89
all 38719
imp 38720 89
imp 38721 89
all 38722
imp 38723 89
imp 19057 1527
all 38725
all 38726
imp 38727 19076
imp 38728 89
imp 38729 89
imp 393 38730
imp 38731 89
imp 38732 89
all 38733
imp 38734 89
imp 38735 89
all 38736
imp 38737 89
s 19053
= 184 38739
imp 38740 89
all 38741
imp 38742 89
imp 38743 1527
all 38744
all 38745
s 18981
* 38747 5
s 38748
= 25099 38749
imp 38750 89
all 38751
imp 38752 89
* 1 38749
+ 38754 25097
= 17 38755
imp 38756 89
all 38757
imp 38758 89
imp 38759 89
imp 38753 38760
imp 38761 89
imp 38762 89
imp 38746 38763
imp 38764 89
imp 38765 89
imp 393 38766
imp 38767 89
imp 38768 89
all 38769
imp 38770 89
imp 38771 89
all 38772
imp 38773 89
imp 38738 38774
spec 25156 148 25157
spec 38775 450 38776
= 38208 19062
imp 38778 89
all 38779
imp 38780 89
+ 19067 27347
= 17 38782
imp 38783 89
all 38784
imp 38785 89
imp 38786 89
imp 38781 38787
imp 38788 89
imp 38789 89
imp 38727 38790
imp 38791 89
imp 38792 89
imp 393 38793
imp 38794 89
imp 38795 89
all 38796
imp 38797 89
imp 38798 89
all 38799
imp 38800 89
imp 2439 38801
spec 38802 1 4982
mp 1279 38803 4982
mp 38724 38777 38804
subst 38674 18973 19103 38697 38805
subst 38616 38617 163 38644 38806
intro 38807
mp 35521 4982 4982
intro 38809
intro 38810
mp 35523 4982 38811
intro 38812
dne 38813
mp 35521 38808 38814
intro 38815
mp 1279 4982 4982
intro 38817
intro 38818
mp 35523 4982 38819
intro 38820
dne 38821
mp 1279 38816 38822
intro 38823
mp 35524 38824 4982
mp 38580 4982 38825
intro 38826
gen 38827
mp 35526 38543 38828
intro 38829
dne 38830
intro 38831
gen 38832
intro 38833
gen 38834
mp 38399 38494 38835
intro 38836
gen 38837
gen 38838
gen 38839
mp 1176 38368 38840
intro 38841
imp 4085 16865
imp 38843 89
imp 38844 89
imp 393 38845
imp 38846 89
imp 38847 89
all 38848
imp 38849 89
imp 38850 89
all 38851
imp 38852 89
imp 4113 119
imp 38853 38854
all 38855
all 38856
imp 1097 38857
all 38858
imp 1746 16899
imp 38860 89
imp 38861 89
imp 393 38862
imp 38863 89
imp 38864 89
all 38865
imp 38866 89
imp 38867 89
all 38868
imp 38869 89
imp 1757 119
imp 38870 38871
all 38872
all 38873
ind 1097
imp 34698 980
spec 982 17 4982
spec 38876 1 38877
mp 1757 38878 4982
subst 3823 1 51 38879 5798
spec 38876 5 38877
mp 38870 38881 4982
subst 2232 51 1 38880 38882
intro 38883
intro 38884
gen 38885
gen 38886
mp 38874 38875 38887
= 17 19220
imp 38889 89
imp 4836 38890
imp 38891 89
imp 38892 89
all 38893
imp 1323 35522
imp 38895 89
imp 38896 89
all 38897
imp 38898 89
imp 18218 38899
imp 18325 996
imp 38901 89
imp 38902 89
imp 393 38903
imp 38904 89
imp 38905 89
all 38906
imp 38907 89
imp 38908 89
all 38909
imp 38910 89
imp 1586 38510
imp 38912 89
imp 38913 89
all 38914
imp 38915 89
imp 38911 38916
all 38917
spec 1068 127 4982
spec 38918 17 38919
spec 38900 5 38920
mp 38853 38921 4982
= 17 19248
imp 38923 89
imp 1323 38924
imp 38925 89
imp 38926 89
all 38927
imp 8077 38510
imp 38929 89
imp 38930 89
all 38931
imp 38932 89
imp 18271 38933
spec 38539 127 38540
spec 38934 5 38935
mp 18207 38936 4982
= 27459 1
mp 38923 4982 4982
intro 38939
intro 38940
mp 38925 4982 38941
intro 38942
dne 38943
subst 2006 17 19248 38944 7614
= 27459 17056
imp 1295 17101
imp 38947 89
imp 38948 89
imp 393 38949
imp 38950 89
imp 38951 89
all 38952
imp 38953 89
imp 38954 89
all 38955
imp 38956 89
imp 8066 17125
imp 38958 89
imp 38959 89
imp 393 38960
imp 38961 89
imp 38962 89
all 38963
imp 38964 89
imp 38965 89
all 38966
imp 38967 89
imp 8077 2232
imp 38968 38969
imp 8169 119
imp 25232 38971
all 38972
spec 38973 5 4982
spec 38970 1 38974
= 127 398
imp 38976 89
imp 38957 38977
mp 38957 4982 4982
intro 38979
intro 38980
mp 38978 4982 38981
intro 38982
dne 38983
mp 38957 38975 38984
mp 1323 4982 4982
intro 38986
intro 38987
mp 38925 4982 38988
intro 38989
dne 38990
mp 1323 38985 38991
refl 398
law 38993
subst 38946 5 1 38992 38994
subst 38938 19248 17 38945 38995
mp 38976 4982 4982
intro 38997
intro 38998
mp 38978 4982 38999
intro 39000
dne 39001
subst 8034 398 17 38996 39002
mp 19569 4982 39003
intro 39004
gen 39005
mp 38928 38937 39006
intro 39007
dne 39008
mp 37 4982 39009
intro 39010
gen 39011
mp 38894 38922 39012
intro 39013
dne 39014
intro 39015
intro 39016
gen 39017
gen 39018
intro 39019
gen 39020
mp 38859 38888 39021
gen 39022
mp 1099 38842 39023
intro 39024
imp 38894 89
= 127 19248
imp 39027 89
imp 1323 39028
imp 39029 89
imp 39030 89
all 39031
imp 39032 89
= 142 17056
imp 39034 89
imp 8077 39035
imp 39036 89
imp 39037 89
all 39038
imp 39039 89
spec 39038 1 4982
= 673 1107
imp 39042 89
all 39043
imp 39044 89
imp 39045 89
imp 1106 39046
imp 39047 89
imp 20050 39048
imp 1180 39049
all 39050
all 39051
imp 39052 20074
imp 39053 89
imp 39054 89
imp 20043 39055
imp 39056 89
imp 39057 89
all 39058
imp 39059 89
spec 1321 17 4982
= 1014 20098
imp 39062 89
all 39063
imp 39064 89
+ 20103 1012
= 255 39066
imp 39067 89
all 39068
imp 39069 89
imp 39070 89
imp 39065 39071
imp 39072 89
imp 834 39073
imp 1011 39074
all 39075
all 39076
imp 39077 20013
imp 39078 89
imp 39079 89
imp 20096 39080
imp 39081 89
spec 39058 5 4982
= 1102 20142
imp 39084 89
all 39085
imp 39086 89
+ 20147 1100
= 673 39088
imp 39089 89
all 39090
imp 39091 89
imp 39092 89
imp 39087 39093
imp 39094 89
imp 20139 39095
imp 20126 39096
= 1252 12173
imp 39098 89
all 39099
imp 39100 89
+ 12178 1250
= 680 39102
imp 39103 89
all 39104
imp 39105 89
imp 39106 89
imp 39101 39107
imp 39108 89
imp 689 39109
imp 17598 39110
all 39111
spec 39112 5 4982
spec 39097 1 39113
mp 4082 39114 20185
mp 834 39115 4982
intro 39116
intro 39117
gen 39118
gen 39119
mp 39077 4982 39120
mp 20012 39121 4982
intro 39122
mp 39079 20122 39123
intro 39124
mp 39082 39083 39125
intro 39126
mp 39060 39061 39127
intro 39128
mp 1323 4982 39129
= 939 20204
imp 39131 89
all 39132
imp 39133 89
+ 20209 937
= 127 39135
imp 39136 89
all 39137
imp 39138 89
imp 39139 89
imp 39134 39140
imp 39141 89
spec 20258 19248 20327
mp 20229 39143 4982
= 847 20231
imp 39145 89
all 39146
imp 39147 89
+ 20236 845
= 142 39149
imp 39150 89
all 39151
imp 39152 89
imp 39153 89
imp 39148 39154
imp 39155 89
imp 20352 39156
imp 20337 39157
imp 4082 39074
all 39159
spec 39160 142 4982
spec 39158 1 39161
mp 20333 39162 20372
mp 20012 39163 4982
mp 39142 39144 39164
mp 39027 39130 39165
intro 39166
mp 39030 39041 39167
intro 39168
mp 39040 4982 39169
intro 39170
gen 39171
mp 20014 20028 39172
intro 39173
dne 39174
intro 39175
mp 997 4982 20389
intro 39177
dne 39178
mp 995 39176 39179
intro 39180
mp 883 4982 4982
intro 39182
intro 39183
mp 997 4982 39184
intro 39185
dne 39186
mp 883 39181 39187
intro 39188
mp 998 4982 4982
intro 39190
intro 39191
mp 1000 4982 39192
intro 39193
dne 39194
mp 998 39189 39195
intro 39196
mp 1000 4982 20413
intro 39198
dne 39199
mp 393 39197 39200
intro 39201
mp 1001 39202 4982
mp 39033 4982 39203
intro 39204
gen 39205
mp 1003 4982 39206
intro 39207
dne 39208
mp 39026 4982 39209
intro 39210
gen 39211
mp 1006 4982 39212
intro 39213
dne 39214
intro 39215
gen 39216
gen 39217
gen 39218
mp 1069 39025 39219
intro 39220
mp 969 4982 20520
intro 39222
dne 39223
mp 967 20517 39224
intro 39225
mp 955 4982 4982
intro 39227
intro 39228
mp 969 4982 39229
intro 39230
dne 39231
mp 955 39226 39232
intro 39233
mp 970 4982 4982
intro 39235
intro 39236
mp 972 4982 39237
intro 39238
dne 39239
mp 970 39234 39240
intro 39241
mp 972 4982 20413
intro 39243
dne 39244
mp 393 39242 39245
intro 39246
mp 973 39247 4982
mp 11693 4982 39248
intro 39249
gen 39250
mp 975 4982 39251
intro 39252
dne 39253
mp 4603 4982 39254
intro 39255
gen 39256
mp 978 4982 39257
intro 39258
dne 39259
intro 39260
gen 39261
gen 39262
mp 983 39221 39263
intro 39264
= 27774 17
spec 27167 59 4982
* 255 69
= 39268 1
* 11066 5
= 39270 1
= 39270 64
refl 27773
law 39273
subst 39272 2124 127 4982 39274
subst 39271 450 17 4982 39275
= 1 39270
spec 28002 1 28008
subst 39277 27773 27774 39278 39274
subst 39269 27773 17 39276 39279
mp 39266 39267 39280
intro 39281
mp 27169 4982 39282
intro 39283
gen 39284
mp 453 4982 39285
intro 39286
dne 39287
mp 1685 4982 39288
intro 39289
gen 39290
mp 453 4982 39291
intro 39292
dne 39293
intro 39294
intro 39295
gen 39296
gen 39297
gen 39298
mp 936 39265 39299
intro 39300
imp 1007 89
all 39302
imp 39303 89
imp 921 39304
all 39305
imp 979 89
all 39307
imp 39308 89
ind 921
spec 39307 51 4982
mp 432 39311 9447
intro 39312
mp 39309 39310 39313
imp 4113 89
all 39315
imp 39316 89
spec 39315 1379 4982
= 35076 4088
imp 39319 89
all 39320
imp 39321 89
+ 4093 27744
= 17 39323
imp 39324 89
all 39325
imp 39326 89
imp 39327 89
imp 39322 39328
imp 39329 89
imp 39330 89
imp 4085 39331
imp 39332 89
imp 39333 89
imp 393 39334
imp 39335 89
imp 39336 89
all 39337
imp 39338 89
imp 39339 89
all 39340
imp 39341 89
imp 1057 39342
= 18297 889
imp 39344 89
all 39345
imp 39346 89
+ 894 18295
= 17 39348
imp 39349 89
all 39350
imp 39351 89
imp 39352 89
imp 39347 39353
imp 39354 89
imp 39355 89
imp 35509 39356
imp 39357 89
imp 39358 89
imp 393 39359
imp 39360 89
imp 39361 89
all 39362
imp 39363 89
imp 39364 89
all 39365
imp 39366 89
imp 1129 39367
all 39368
spec 917 17 4982
spec 39369 5 39370
spec 39343 1 39371
mp 875 39372 4982
mp 914 39318 39373
intro 39374
mp 39317 4982 39375
intro 39376
gen 39377
mp 920 4982 39378
intro 39379
dne 39380
intro 39381
gen 39382
mp 39306 39314 39383
gen 39384
mp 923 39301 39385
intro 39386
s 27753
+ 39388 1
= 39389 17933
imp 39390 89
all 39391
imp 39392 89
+ 17938 27753
= 17 39394
imp 39395 89
all 39396
imp 39397 89
imp 39398 89
imp 39393 39399
imp 39400 89
imp 39401 89
imp 18183 39402
imp 39403 89
imp 39404 89
imp 393 39405
imp 39406 89
imp 39407 89
all 39408
imp 39409 89
imp 39410 89
all 39411
imp 39412 89
imp 39401 20696
imp 39414 89
imp 39415 89
all 39416
imp 39417 89
imp 39418 89
all 39419
spec 20716 2740 20741
* 673 777
s 39422
+ 39423 1
= 39424 17603
imp 39425 89
all 39426
imp 39427 89
+ 17608 39422
= 17 39429
imp 39430 89
all 39431
imp 39432 89
imp 39433 89
imp 39428 39434
imp 39435 89
imp 39436 89
imp 18223 39437
imp 39438 89
imp 39439 89
imp 393 39440
imp 39441 89
imp 39442 89
all 39443
imp 39444 89
imp 39445 89
all 39446
imp 39447 89
imp 17632 1527
all 39449
all 39450
* 680 810
s 39452
+ 39453 1
= 39454 17637
imp 39455 89
all 39456
imp 39457 89
+ 17642 39452
= 17 39459
imp 39460 89
all 39461
imp 39462 89
imp 39463 89
imp 39458 39464
imp 39465 89
imp 39466 89
imp 39451 39467
imp 39468 89
imp 39469 89
imp 393 39470
imp 39471 89
imp 39472 89
all 39473
imp 39474 89
imp 39475 89
all 39476
imp 39477 89
= 255 1257
imp 39479 89
all 39480
imp 39481 89
imp 39482 89
imp 1256 39483
imp 39484 89
imp 20021 39485
imp 17598 39486
all 39487
all 39488
= 127 39429
imp 39490 89
all 39491
imp 39492 89
imp 39493 89
imp 39428 39494
imp 39495 89
imp 39496 89
imp 39489 39497
imp 39498 89
imp 39499 89
imp 20806 39500
imp 39501 89
imp 39502 89
all 39503
imp 39504 89
spec 39476 5 4982
spec 39503 1 4982
= 1102 20878
imp 39508 89
all 39509
imp 39510 89
+ 20883 1100
= 673 39512
imp 39513 89
all 39514
imp 39515 89
imp 39516 89
imp 39511 39517
imp 39518 89
spec 20931 27763 20935
mp 20895 39520 20944
= 1252 20901
imp 39522 89
all 39523
imp 39524 89
+ 20906 1250
= 680 39526
imp 39527 89
all 39528
imp 39529 89
imp 39530 89
imp 39525 39531
imp 39532 89
imp 4915 39533
imp 7277 39534
= 1514 20961
imp 39536 89
all 39537
imp 39538 89
+ 20966 1512
= 777 39540
imp 39541 89
all 39542
imp 39543 89
imp 39544 89
imp 39539 39545
imp 39546 89
imp 786 39547
imp 3213 39548
all 39549
spec 39550 5 4982
spec 39535 1 39551
mp 1180 39552 4982
mp 20691 39553 21143
mp 39519 39521 39554
intro 39555
mp 1180 39556 21158
mp 1114 4982 39557
intro 39558
s 27689
+ 39560 1
= 39561 21166
imp 39562 89
all 39563
imp 39564 89
+ 21171 27689
= 255 39566
imp 39567 89
all 39568
imp 39569 89
imp 39570 89
imp 39565 39571
imp 39572 89
= 1252 21183
imp 39574 89
all 39575
imp 39576 89
+ 21188 1250
= 255 39578
imp 39579 89
all 39580
imp 39581 89
imp 39582 89
imp 39577 39583
imp 39584 89
subst 39585 673 1 21383 4982
subst 39573 680 5 21180 39586
mp 1114 4982 39587
intro 39588
mp 20876 39559 39589
intro 39590
dne 39591
intro 39592
intro 39593
gen 39594
gen 39595
mp 18183 4982 39596
mp 39401 39597 4982
intro 39598
mp 39404 20875 39599
intro 39600
mp 39407 39507 39601
intro 39602
mp 39505 39506 39603
intro 39604
intro 39605
mp 39414 4982 21407
intro 39607
dne 39608
mp 20695 39606 39609
intro 39610
mp 39401 4982 4982
intro 39612
intro 39613
mp 39414 4982 39614
intro 39615
dne 39616
mp 39401 39611 39617
intro 39618
mp 39415 39619 4982
mp 39478 4982 39620
intro 39621
gen 39622
mp 39417 4982 39623
intro 39624
dne 39625
mp 39448 4982 39626
intro 39627
gen 39628
mp 39420 39421 39629
intro 39630
dne 39631
intro 39632
mp 865 4982 21437
intro 39634
dne 39635
mp 766 39633 39636
intro 39637
mp 863 4982 4982
intro 39639
intro 39640
mp 865 4982 39641
intro 39642
dne 39643
mp 863 39638 39644
intro 39645
mp 866 4982 4982
intro 39647
intro 39648
mp 868 4982 39649
intro 39650
dne 39651
mp 866 39646 39652
intro 39653
mp 868 4982 20413
intro 39655
dne 39656
mp 393 39654 39657
intro 39658
mp 869 39659 4982
mp 39413 4982 39660
intro 39661
gen 39662
mp 871 4982 39663
intro 39664
dne 39665
mp 18180 4982 39666
intro 39667
gen 39668
mp 874 4982 39669
intro 39670
dne 39671
intro 39672
gen 39673
gen 39674
gen 39675
mp 918 39387 39676
intro 39677
* 253 673
s 39679
= 184 39680
imp 39681 89
all 39682
imp 39683 89
* 1 39680
+ 39685 17
= 680 39686
imp 39687 89
all 39688
imp 39689 89
imp 39690 89
imp 39684 39691
imp 39692 89
= 7 39680
imp 39694 89
all 39695
imp 39696 89
+ 39685 5
= 680 39698
imp 39699 89
all 39700
imp 39701 89
imp 39702 89
imp 39697 39703
imp 39704 89
imp 39705 119
imp 39693 39706
* 256 680
s 39708
= 184 39709
imp 39710 89
all 39711
imp 39712 89
* 1 39709
+ 39714 17
= 777 39715
imp 39716 89
all 39717
imp 39718 89
imp 39719 89
imp 39713 39720
imp 39721 89
= 7 39709
imp 39723 89
all 39724
imp 39725 89
+ 39714 5
= 777 39727
imp 39728 89
all 39729
imp 39730 89
imp 39731 89
imp 39726 39732
imp 39733 89
imp 39734 119
imp 39722 39735
all 39736
spec 12312 17 12326
spec 39737 1 39738
spec 39707 5 39739
= 254 255
imp 39741 89
all 39742
imp 39743 89
imp 12941 39705
imp 39744 39745
imp 770 21011
all 39747
spec 39748 17 4982
spec 39746 1 39749
mp 11316 39750 4982
mp 12528 39751 4982
mp 20139 39740 39752
mp 20300 39753 4982
subst 12941 1 5 39754 4982
mp 3607 4982 39755
intro 39756
gen 39757
mp 12530 12547 39758
intro 39759
dne 39760
intro 39761
intro 39762
intro 39763
gen 39764
gen 39765
gen 39766
gen 39767
gen 39768
gen 39769
gen 39770
mp 844 39678 39771
intro 39772
+ 255 17
+ 39774 1
= 39775 5
imp 39776 89
all 39777
imp 39778 89
imp 39779 89
imp 3972 39780
imp 39781 89
imp 39782 89
imp 441 39783
imp 39784 89
imp 39785 89
all 39786
+ 673 127
+ 39788 1
= 39789 5
imp 39790 89
all 39791
imp 39792 89
imp 39793 89
imp 483 39794
imp 39795 89
imp 39796 89
imp 441 39797
imp 39798 89
imp 39799 89
all 39800
imp 39801 89
spec 493 128 4982
spec 39802 5 39803
imp 819 322
imp 1011 39805
all 39806
all 39807
imp 39808 89
imp 1081 39809
imp 39810 89
imp 39811 89
all 39812
imp 39813 89
imp 39814 89
all 39815
imp 39816 89
imp 786 737
imp 770 39818
all 39819
all 39820
imp 39821 89
all 39822
imp 819 737
imp 1011 39824
all 39825
all 39826
imp 39827 89
all 39828
imp 39829 89
imp 13086 39830
imp 18432 39831
imp 441 39832
imp 21010 737
imp 672 39834
all 39835
all 39836
imp 39837 89
all 39838
imp 39839 89
imp 13608 39840
imp 483 39841
imp 441 39842
all 39843
= 1511 682
imp 39845 89
all 39846
imp 39847 89
imp 39848 89
imp 679 39849
imp 39850 89
imp 39851 737
imp 672 39852
all 39853
all 39854
imp 39855 89
all 39856
imp 39857 89
imp 9923 39858
imp 483 39859
imp 441 39860
all 39861
all 39862
spec 750 142 4982
spec 39863 127 39864
spec 39844 17 39865
spec 39833 1 39866
mp 441 39867 4982
mp 3972 39868 4982
= 1344 39774
imp 39870 89
all 39871
imp 39872 89
= 1503 39788
imp 39874 89
all 39875
imp 39876 89
imp 39793 13086
imp 39877 39878
spec 13611 19267 13612
spec 39879 1 39880
= 19267 19267
spec 39871 5 4982
refl 19267
law 39884
mp 39882 39883 39885
intro 39886
mp 39873 39881 39887
mp 39779 39888 4982
mp 8894 39869 39889
imp 21010 322
imp 1180 39891
all 39892
all 39893
imp 39894 89
imp 4212 39895
imp 39896 89
imp 39897 89
all 39898
imp 39899 89
imp 39900 89
all 39901
imp 39902 89
= 254 20582
imp 39904 89
all 39905
imp 39906 89
* 1 20582
+ 39908 142
= 5 39909
imp 39910 89
all 39911
imp 39912 89
imp 39913 89
imp 39907 39914
imp 39915 89
= 142 20684
imp 39917 89
all 39918
imp 39919 89
imp 39920 89
imp 20682 39921
imp 39922 89
= 127 20684
imp 39924 89
all 39925
imp 39926 89
imp 39927 89
imp 20682 39928
imp 39929 89
imp 39923 39930
imp 1011 39931
all 39932
all 39933
imp 39934 89
imp 39916 39935
imp 39936 89
imp 39937 89
all 39938
imp 3395 592
imp 441 39940
all 39941
imp 7157 658
imp 441 39943
all 39944
* 876 142
s 39946
= 184 39947
imp 39948 89
all 39949
imp 39950 89
* 1 39947
+ 39952 17
= 5 39953
imp 39954 89
all 39955
imp 39956 89
imp 39957 89
imp 39951 39958
imp 39959 89
= 255 682
imp 39961 89
all 39962
imp 39963 89
imp 39964 89
imp 679 39965
imp 39966 89
imp 39967 696
imp 1180 39968
all 39969
all 39970
imp 39971 89
imp 39960 39972
imp 39973 89
imp 39974 89
all 39975
imp 39976 89
imp 476 39977
imp 39945 39978
imp 654 39979
imp 476 548
imp 441 39981
all 39982
= 5 20293
imp 39984 89
all 39985
imp 39986 89
imp 39987 89
imp 20292 39988
imp 39989 89
= 673 779
imp 39991 89
all 39992
imp 39993 89
imp 39994 89
imp 776 39995
imp 39996 89
= 127 779
imp 39998 89
all 39999
imp 40000 89
imp 40001 89
imp 776 40002
imp 40003 89
imp 39997 40004
imp 672 40005
all 40006
all 40007
imp 40008 89
imp 39990 40009
imp 40010 89
imp 40011 89
all 40012
imp 40013 89
imp 544 40014
imp 39983 40015
imp 540 40016
all 40017
spec 712 1 4982
spec 711 5 40019
spec 40018 127 40020
spec 39980 17 40021
mp 437 40022 4982
mp 39942 40023 4982
= 39789 17
imp 40025 89
all 40026
imp 40027 89
= 128 39788
imp 40029 89
all 40030
imp 40031 89
+ 680 142
= 143 40033
imp 40034 89
all 40035
imp 40036 89
+ 40033 1
= 40038 5
imp 40039 89
all 40040
imp 40041 89
imp 40042 722
imp 40037 40043
spec 12998 39774 12999
spec 40044 5 40045
= 25360 39774
spec 40030 255 4982
spec 17852 255 17853
mp 40047 40048 40049
intro 40050
mp 40032 40046 40051
mp 40028 40052 4982
mp 132 40024 40053
imp 21033 322
imp 1292 40055
all 40056
all 40057
imp 40058 89
imp 14175 40059
imp 40060 89
imp 40061 89
all 40062
imp 40063 89
imp 40064 89
all 40065
imp 40066 89
spec 40065 1 4982
imp 819 39930
imp 1011 40069
all 40070
all 40071
imp 40072 89
imp 39916 40073
imp 40074 89
spec 39898 17 4982
mp 39916 4982 4982
= 255 4908
imp 40078 89
all 40079
imp 40080 89
imp 40081 89
imp 4906 40082
imp 40083 89
= 142 4908
imp 40085 89
all 40086
imp 40087 89
imp 40088 89
imp 4906 40089
imp 40090 89
imp 40084 40091
imp 5091 40092
= 255 779
imp 40094 89
all 40095
imp 40096 89
imp 40097 89
imp 776 40098
imp 40099 89
imp 39997 40100
imp 1292 40101
all 40102
spec 40103 5 4982
spec 40093 1 40104
mp 1011 40105 4982
imp 5226 40084
imp 5091 40107
imp 21033 39997
imp 1292 40109
all 40110
spec 40111 5 4982
spec 40108 1 40112
mp 1011 40113 4982
mp 819 40114 4982
mp 39923 40106 40115
intro 40116
intro 40117
gen 40118
gen 40119
mp 40072 40077 40120
intro 40121
mp 40075 40076 40122
intro 40123
mp 39900 40068 40124
intro 40125
intro 40126
mp 39934 4982 4982
intro 40128
intro 40129
mp 39936 4982 40130
intro 40131
dne 40132
mp 39934 40127 40133
intro 40134
intro 40077
intro 40136
mp 39936 4982 40137
intro 40138
dne 40139
mp 39916 40135 40140
intro 40141
mp 39937 40142 4982
mp 40067 4982 40143
intro 40144
gen 40145
mp 39939 40054 40146
intro 40147
dne 40148
mp 39903 4982 40149
intro 40150
gen 40151
mp 39823 39890 40152
intro 40153
dne 40154
intro 40155
mp 39779 4982 4982
intro 40157
intro 40158
mp 39781 4982 40159
intro 40160
dne 40161
mp 39779 40156 40162
intro 40163
mp 3972 4982 4982
intro 40165
intro 40166
mp 39781 4982 40167
intro 40168
dne 40169
mp 3972 40164 40170
intro 40171
mp 39782 4982 4982
intro 40173
intro 40174
mp 39784 4982 40175
intro 40176
dne 40177
mp 39782 40172 40178
intro 40179
intro 35679
intro 40181
mp 39784 4982 40182
intro 40183
dne 40184
mp 441 40180 40185
intro 40186
mp 39785 40187 4982
mp 39817 4982 40188
intro 40189
gen 40190
mp 39787 39804 40191
intro 40192
dne 40193
gen 40194
gen 40195
gen 40196
gen 40197
mp 803 39773 40198
intro 40199
imp 786 39930
imp 2274 40201
all 40202
all 40203
imp 40204 89
all 40205
imp 40206 89
imp 476 40207
all 40208
spec 40208 5 4982
mp 11040 40210 11087
intro 40211
= 184 253
imp 40213 89
all 40214
imp 40215 89
imp 40216 40201
all 40217
all 40218
imp 40219 89
all 40220
imp 40221 89
imp 599 40222
imp 40208 40223
all 40224
imp 397 738
all 40226
all 40227
imp 40228 89
all 40229
imp 40230 89
imp 18371 40231
ind 40208
= 0 315
imp 40234 89
all 40235
imp 40236 89
imp 40237 89
imp 313 40238
imp 40239 89
imp 20691 40240
imp 397 40241
all 40242
all 40243
spec 40229 0 4982
mp 40244 40245 21629
intro 40246
intro 40247
mp 40232 40233 40248
imp 819 696
imp 19671 40250
all 40251
all 40252
imp 40253 89
all 40254
imp 40255 89
imp 4915 89
all 40257
imp 786 89
all 40259
imp 40260 89
= 810 315
imp 40262 89
all 40263
imp 40264 89
imp 40265 89
imp 313 40266
imp 40267 89
imp 40268 89
all 40269
imp 40270 89
all 40271
spec 516 255 4982
spec 40272 142 40273
spec 40261 5 40274
imp 21010 40004
imp 880 40276
all 40277
all 40278
imp 40279 89
all 40280
imp 40281 89
= 184 3748
imp 40283 89
all 40284
imp 40285 89
+ 3753 17
= 5 40287
imp 40288 89
all 40289
imp 40290 89
imp 40291 89
imp 40286 40292
imp 40293 89
imp 40100 40004
imp 770 40295
all 40296
all 40297
imp 40298 89
imp 40294 40299
imp 40300 89
imp 40301 89
all 40302
imp 3395 2416
imp 441 40304
all 40305
= 5 5179
imp 40307 89
all 40308
imp 40309 89
imp 40310 89
imp 5177 40311
imp 40312 89
= 673 812
imp 40314 89
all 40315
imp 40316 89
imp 40317 89
imp 809 40318
imp 40319 89
= 127 812
imp 40321 89
all 40322
imp 40323 89
imp 40324 89
imp 809 40325
imp 40326 89
imp 40320 40327
imp 1011 40328
all 40329
all 40330
imp 40331 89
imp 40313 40332
imp 40333 89
imp 40334 89
all 40335
imp 40336 89
imp 3395 40337
imp 40306 40338
imp 3382 40339
imp 476 2536
imp 441 40341
all 40342
= 5 3600
imp 40344 89
all 40345
imp 40346 89
imp 40347 89
imp 3598 40348
imp 40349 89
= 680 21003
imp 40351 89
all 40352
imp 40353 89
imp 40354 89
imp 21001 40355
imp 40356 89
= 127 21003
imp 40358 89
all 40359
imp 40360 89
imp 40361 89
imp 21001 40362
imp 40363 89
imp 40357 40364
imp 672 40365
all 40366
all 40367
imp 40368 89
imp 40350 40369
imp 40370 89
imp 40371 89
all 40372
imp 40373 89
imp 7157 40374
imp 40343 40375
imp 7233 40376
all 40377
= 777 682
imp 40379 89
all 40380
imp 40381 89
imp 40382 89
imp 679 40383
imp 40384 89
imp 40385 696
imp 672 40386
all 40387
all 40388
imp 40389 89
imp 668 40390
imp 40391 89
imp 40392 89
all 40393
imp 40394 89
imp 476 40395
imp 661 40396
imp 654 40397
all 40398
all 40399
spec 712 5 4982
spec 40400 127 40401
spec 40378 17 40402
spec 40340 1 40403
mp 540 40404 4982
imp 7237 2416
imp 441 40406
spec 40407 1 4982
mp 441 40408 4982
= 143 673
imp 40410 89
all 40411
imp 40412 89
imp 12135 22774
spec 139 127 24098
spec 40414 255 40415
mp 544 40416 4982
mp 40413 40417 4982
mp 7157 40409 40418
intro 40419
intro 40420
gen 40421
mp 551 40405 40422
imp 9923 123
imp 21150 40424
spec 139 673 24098
spec 40425 127 40426
imp 5014 5818
imp 819 4431
all 40429
imp 12540 4727
all 40431
all 40432
spec 717 673 4982
spec 40433 255 40434
spec 40430 17 40435
spec 40428 1 40436
mp 4915 40437 4982
mp 7237 40427 40438
mp 4514 40439 4982
mp 544 40423 40440
imp 21033 40327
imp 4082 40442
all 40443
all 40444
imp 40445 89
all 40446
imp 40447 89
spec 40446 1 4982
= 5 255
imp 40450 89
= 673 12301
imp 40452 89
all 40453
imp 40454 89
imp 40455 89
imp 12300 40456
imp 40457 89
= 142 12301
imp 40459 89
all 40460
imp 40461 89
imp 40462 89
imp 12300 40463
imp 40464 89
imp 40458 40465
imp 3765 40466
= 255 21003
imp 40468 89
all 40469
imp 40470 89
imp 40471 89
imp 21001 40472
imp 40473 89
imp 40357 40474
imp 1180 40475
all 40476
spec 40477 5 4982
spec 40467 1 40478
mp 770 40479 4982
imp 5303 40458
imp 3765 40481
imp 21057 40357
imp 1180 40483
all 40484
spec 40485 5 4982
spec 40482 1 40486
mp 770 40487 4982
mp 21010 40488 4982
mp 40100 40480 40489
intro 40490
spec 21152 255 21153
spec 9669 255 9670
mp 880 40493 4982
mp 22345 40492 40494
mp 40451 40495 4982
mp 770 40491 40496
mp 40004 4982 40497
intro 40498
* 6 777
s 40500
= 184 40501
imp 40502 89
all 40503
imp 40504 89
* 1 40501
+ 40506 17
= 142 40507
imp 40508 89
all 40509
imp 40510 89
imp 40511 89
imp 40505 40512
imp 40513 89
subst 2025 5 255 4982 6752
= 7 7260
imp 40516 89
all 40517
imp 40518 89
+ 7265 5
= 1249 40520
imp 40521 89
all 40522
imp 40523 89
imp 40524 89
imp 40519 40525
imp 40526 89
= 7 6761
imp 40528 89
all 40529
imp 40530 89
+ 6766 5
= 142 40532
imp 40533 89
all 40534
imp 40535 89
imp 40536 89
imp 40531 40537
imp 40538 89
= 254 7260
imp 40540 89
all 40541
imp 40542 89
+ 7265 142
= 1249 40544
imp 40545 89
all 40546
imp 40547 89
imp 40548 89
imp 40543 40549
imp 40550 89
= 7 5941
imp 40552 89
all 40553
imp 40554 89
+ 5946 5
= 1511 40556
imp 40557 89
all 40558
imp 40559 89
imp 40560 89
imp 40555 40561
imp 40562 89
imp 40563 8034
imp 5954 40564
= 184 5978
imp 40566 89
all 40567
imp 40568 89
+ 5983 17
= 2823 40570
imp 40571 89
all 40572
imp 40573 89
imp 40574 89
imp 40569 40575
imp 40576 89
= 7 5978
imp 40578 89
all 40579
imp 40580 89
+ 5983 5
= 2823 40582
imp 40583 89
all 40584
imp 40585 89
imp 40586 89
imp 40581 40587
imp 40588 89
imp 40589 119
imp 40577 40590
all 40591
= 7 5228
imp 40593 89
all 40594
imp 40595 89
+ 5233 5
= 2554 40597
imp 40598 89
all 40599
imp 40600 89
imp 40601 89
imp 40596 40602
imp 40603 89
imp 40604 119
imp 5241 40605
all 40606
all 40607
= 3214 344
imp 40609 89
all 40610
imp 40611 89
imp 40612 89
imp 342 40613
imp 40614 89
= 3214 356
imp 40616 89
all 40617
imp 40618 89
imp 40619 89
imp 355 40620
imp 40621 89
imp 40622 119
imp 40615 40623
all 40624
all 40625
all 40626
spec 369 810 4982
spec 40627 777 40628
spec 40608 255 40629
spec 40592 127 40630
spec 40565 1 40631
mp 40551 40632 4982
mp 40527 40633 4982
subst 40539 127 1 40634 4982
intro 40635
* 6 1249
s 40637
= 184 40638
imp 40639 89
all 40640
imp 40641 89
* 1 40638
+ 40643 17
= 1511 40644
imp 40645 89
all 40646
imp 40647 89
imp 40648 89
imp 40642 40649
imp 40650 89
refl 255
law 40652
subst 3567 255 5 40515 40653
subst 40651 5 255 40654 4982
mp 40527 40636 40655
subst 40514 255 5 40515 40656
mp 40004 4982 40657
intro 40658
mp 40451 40499 40659
intro 40660
dne 40661
intro 40662
intro 40663
gen 40664
gen 40665
mp 40279 40449 40666
intro 40667
intro 40668
mp 40298 4982 4982
intro 40670
intro 40671
mp 40300 4982 40672
intro 40673
dne 40674
mp 40298 40669 40675
intro 40676
mp 40294 4982 4982
intro 40678
intro 40679
mp 40300 4982 40680
intro 40681
dne 40682
mp 40294 40677 40683
intro 40684
mp 40301 40685 4982
mp 40448 4982 40686
intro 40687
gen 40688
mp 40303 40441 40689
intro 40690
dne 40691
mp 40282 4982 40692
intro 40693
gen 40694
mp 40258 40275 40695
intro 40696
dne 40697
mp 40256 4982 40698
intro 40699
gen 40700
mp 40206 35597 40701
intro 40702
dne 40703
intro 40704
imp 201 123
imp 11860 40706
spec 139 208 24098
spec 40707 17 40708
spec 117 1 4982
mp 117 40709 40710
mp 599 40711 4982
mp 476 40705 40712
intro 40713
intro 40714
gen 40715
mp 40225 40249 40716
mp 40209 40212 40717
intro 40718
intro 40719
intro 40720
gen 40721
gen 40722
gen 40723
gen 40724
mp 751 40200 40725
intro 40726
mp 319 4982 4982
intro 40728
intro 40729
mp 321 4982 40730
intro 40731
dne 40732
+ 5 314
= 40734 142
spec 12133 314 4982
* 5 338
+ 17 40737
= 40738 1
subst 2417 142 315 4982 26582
spec 19193 314 19194
subst 40739 315 142 40740 40741
mp 40735 40736 40742
intro 40743
mp 12135 4982 40744
intro 40745
gen 40746
mp 318 40733 40747
intro 40748
dne 40749
intro 40750
gen 40751
gen 40752
gen 40753
gen 40754
mp 718 40727 40755
intro 40756
s 32603
* 40758 1
* 3748 17
s 40760
= 40759 40761
imp 40762 89
all 40763
imp 40764 89
imp 2186 40765
all 40766
imp 40767 89
all 40768
imp 219 548
imp 441 40770
all 40771
* 6 673
s 40773
* 40774 1
* 4902 17
s 40776
= 40775 40777
imp 40778 89
all 40779
imp 40780 89
imp 599 40781
all 40782
imp 40783 89
all 40784
imp 40785 89
imp 40772 40786
imp 540 40787
spec 616 17 4982
spec 40788 5 40789
mp 654 40790 4982
mp 661 40791 4982
= 5 3754
imp 40793 89
all 40794
imp 40795 89
imp 40796 89
imp 3752 40797
imp 40798 89
imp 786 40004
imp 770 40800
all 40801
all 40802
imp 40803 89
imp 40799 40804
imp 40805 89
imp 40806 89
all 40807
imp 40808 89
* 338 5
s 40810
* 337 255
+ 40812 17
* 40811 40813
+ 255 40814
= 40815 344
imp 40816 89
all 40817
imp 40818 89
imp 40819 89
imp 342 40820
imp 40821 89
* 5173 127
s 40823
* 5172 680
+ 40825 142
* 40824 40826
+ 680 40827
= 40828 682
imp 40829 89
all 40830
imp 40831 89
imp 40832 89
imp 679 40833
imp 40834 89
imp 689 40835
imp 672 40836
all 40837
all 40838
imp 40839 89
imp 40822 40840
imp 40841 89
s 323
* 308 142
+ 40844 5
* 40843 40845
+ 142 40846
spec 40807 40847 4982
= 25 337
imp 40849 89
all 40850
imp 40851 89
spec 10880 308 10881
= 143 337
imp 40854 89
all 40855
imp 40856 89
imp 8894 136
imp 32539 40858
spec 23578 127 23579
spec 40859 308 40860
mp 22099 40861 4982
+ 3574 1
= 40863 337
imp 40864 89
all 40865
imp 40866 89
= 143 3574
imp 40868 89
all 40869
imp 40870 89
= 1344 3732
imp 40872 89
all 40873
imp 40874 89
+ 3732 1
= 40876 5
imp 40877 89
all 40878
imp 40879 89
imp 40880 8894
imp 40875 40881
spec 13089 11634 13090
spec 40882 308 40883
= 127 11634
spec 34206 11634 34207
= 1 3574
spec 56 127 4982
refl 11634
law 40889
subst 40887 11634 127 40888 40890
mp 40885 40886 40891
mp 40871 40884 40892
= 40876 261
imp 40894 89
all 40895
imp 40896 89
imp 8894 40897
imp 19946 40898
+ 11575 1
= 40900 1031
imp 40901 89
all 40902
imp 40903 89
imp 123 40904
imp 13637 40905
all 40906
= 40900 163
imp 40908 89
all 40909
imp 40910 89
imp 123 40911
imp 654 40912
all 40913
all 40914
spec 172 51 4982
spec 40915 183 40916
spec 40907 127 40917
spec 40899 127 40918
mp 19879 40919 19883
mp 11153 40920 31452
mp 40867 40893 40921
mp 40857 40862 40922
mp 40852 40853 40923
mp 342 4982 40924
* 1 40845
+ 40926 142
* 40927 309
+ 40928 5
= 40847 40929
spec 40817 40927 4982
s 631
* 40932 40813
+ 255 40933
* 1 40813
+ 40935 255
* 40936 338
+ 40937 17
= 40934 40938
* 3748 1
s 40940
* 3747 673
+ 40942 5
* 40941 40943
+ 673 40944
* 1 40943
+ 40946 673
* 40947 3748
+ 40948 5
= 40945 40949
all 40950
* 5173 1
s 40952
* 5172 17
+ 40954 5
* 40953 40955
+ 17 40956
* 1 40955
+ 40958 17
* 40959 5173
+ 40960 5
= 40957 40961
all 40962
all 40963
spec 629 308 4982
spec 40964 142 40965
spec 40951 5 40966
spec 40939 1 40967
mp 40930 40931 40968
intro 40969
mp 40819 40925 40970
intro 40971
mp 40822 4982 40972
* 675 1
= 40974 40827
imp 40975 89
all 40976
imp 40977 89
* 3594 1
= 40979 5
imp 40980 89
all 40981
imp 40982 89
+ 777 5
= 40984 3600
imp 40985 89
all 40986
imp 40987 89
imp 40988 89
imp 3598 40989
imp 40990 89
imp 40983 40991
imp 3607 40992
+ 40942 127
* 40761 40994
* 12596 1
= 40996 5
imp 40997 89
all 40998
imp 40999 89
+ 810 5
= 41001 12602
imp 41002 89
all 41003
imp 41004 89
imp 41005 89
imp 12600 41006
imp 41007 89
imp 41000 41008
imp 12609 41009
all 41010
* 4917 1
= 41012 5
imp 41013 89
all 41014
imp 41015 89
+ 1249 5
= 41017 4923
imp 41018 89
all 41019
imp 41020 89
imp 41021 89
imp 4921 41022
imp 41023 89
imp 41016 41024
imp 4930 41025
all 41026
all 41027
+ 1511 5
= 41029 344
imp 41030 89
all 41031
imp 41032 89
imp 41033 89
imp 342 41034
imp 41035 89
imp 635 41036
imp 12484 41037
all 41038
all 41039
all 41040
spec 649 673 4982
spec 41041 255 41042
spec 41028 5 41043
spec 41011 1 41044
spec 40993 40995 41045
mp 689 41046 4982
= 40974 40824
imp 41048 89
all 41049
imp 41050 89
* 7517 142
s 41052
= 40979 41053
imp 41054 89
all 41055
imp 41056 89
* 41053 5
= 40979 41058
imp 41059 89
all 41060
imp 41061 89
imp 41057 41062
= 40996 17
imp 41064 89
all 41065
imp 41066 89
= 40996 69
imp 41068 89
all 41069
imp 41070 89
imp 41067 41071
all 41072
spec 461 40758 4982
spec 41073 40761 41074
spec 41063 40994 41075
* 6 680
s 41077
* 41078 1
= 41079 41053
imp 41080 89
all 41081
imp 41082 89
imp 24375 41083
spec 41084 5 4982
mp 672 41085 4982
mp 41051 41076 41086
mp 40978 41047 41087
intro 41088
intro 41089
gen 41090
gen 41091
mp 40839 40973 41092
intro 41093
mp 40842 40848 41094
intro 41095
mp 40809 4982 41096
intro 41097
gen 41098
mp 40769 40792 41099
intro 41100
dne 41101
intro 41102
intro 41103
intro 41104
gen 41105
gen 41106
gen 41107
gen 41108
mp 713 40757 41109
intro 41110
mp 342 4982 4982
intro 41112
intro 41113
mp 350 4982 41114
intro 41115
dne 41116
mp 342 4982 41117
mp 348 4982 4982
intro 41119
intro 41120
mp 350 4982 41121
intro 41122
dne 41123
= 29042 3754
imp 41125 89
all 41126
imp 41127 89
= 40940 17
imp 41129 89
all 41130
= 18578 7490
imp 41132 89
all 41133
imp 41134 89
* 8 3748
+ 41136 127
= 29042 41137
spec 41133 8 4982
* 18 5173
+ 41140 142
= 17851 41141
* 5 3748
+ 41143 127
refl 673
law 41145
subst 2516 673 41144 4982 41146
* 17 5173
+ 41148 142
+ 41149 1
= 41150 41141
* 5173 5
= 1 41152
refl 40940
law 41154
subst 41153 40940 17 4982 41155
subst 2006 17 40940 41156 7614
+ 41149 41152
= 41158 1
* 1 17026
+ 398 127
+ 27985 41161
+ 5 41162
+ 19248 41163
+ 41160 41164
+ 1 41165
= 1 41141
= 41141 1
+ 27985 398
+ 5 41169
+ 19248 41170
+ 41160 41171
+ 1 41172
+ 41173 127
* 5 17041
* 17 17041
+ 41176 27459
+ 17 41177
+ 937 41178
+ 41175 41179
+ 5 41180
+ 41181 142
= 41182 1
+ 41172 127
+ 1 41184
+ 41180 142
+ 5 41186
= 41187 8
= 41186 1
+ 41171 127
+ 41160 41190
+ 41179 142
+ 41175 41192
+ 41175 1
= 41193 41194
= 41192 1
+ 41170 127
+ 19248 41197
+ 41178 142
+ 937 41199
= 41200 24937
= 41199 1
+ 41169 127
+ 5 41203
+ 41177 142
+ 17 41205
= 41206 25
+ 41177 1
+ 27459 1
+ 41176 41209
= 41208 41210
* 127 17154
+ 41212 5
+ 41213 1
+ 41212 8
= 41214 41215
all 41216
spec 23 27985 4982
spec 41217 398 41218
spec 41211 127 41219
refl 41204
law 41221
subst 41207 41203 41162 41220 41222
+ 41178 1
+ 17 41208
= 41224 41225
spec 19139 41169 19140
spec 41226 127 41227
subst 41202 41204 41163 41223 41228
refl 41198
law 41230
subst 41201 41197 41163 41229 41231
+ 41179 1
+ 937 41224
= 41233 41234
+ 17199 5
+ 41236 1
+ 17199 8
= 41237 41238
all 41239
spec 23 19248 4982
spec 41240 41170 41241
spec 41235 127 41242
subst 41196 41198 41164 41232 41243
refl 41191
law 41245
subst 41195 41190 41164 41244 41246
+ 41180 1
+ 41175 41233
= 41248 41249
* 17 17154
+ 41251 5
+ 41252 1
+ 41251 8
= 41253 41254
all 41255
spec 23 41160 4982
spec 41256 41171 41257
spec 41250 127 41258
subst 41189 41191 41165 41247 41259
refl 41185
law 41261
subst 41188 41184 41165 41260 41262
+ 41181 1
+ 5 41248
= 41264 41265
spec 23 1 4982
spec 22 41172 41267
spec 41266 127 41268
subst 41183 41185 41166 41263 41269
= 41141 19128
= 41140 1
+ 51 17027
* 13 41273
+ 17041 673
+ 51 41275
* 34052 41276
= 41277 1
+ 41160 19248
+ 1 41279
+ 41280 41170
+ 41175 937
+ 5 41282
+ 41283 41178
= 41284 1
+ 41279 41170
+ 1 41286
+ 41282 41178
+ 5 41288
= 41289 8
+ 41282 1
+ 41175 24937
= 41291 41292
spec 41256 19248 41257
spec 41293 41170 41294
refl 41287
law 41296
subst 41290 41286 41172 41295 41297
+ 41283 1
+ 5 41291
= 41299 41300
spec 22 41279 41267
spec 41301 41170 41302
subst 41285 41287 41173 41298 41303
* 1 41273
* 5 41273
+ 41305 41306
* 5 41276
* 17 41276
+ 41308 41309
= 41310 1
+ 41280 41306
+ 41283 41309
= 41313 41299
= 41309 1
* 5 17027
+ 7697 41316
* 17 41275
+ 7698 41318
= 41319 1
+ 5 41316
+ 17 41318
= 41322 25
+ 17041 1
* 17 41324
+ 41176 70
= 41325 41326
* 127 8
+ 163 450
= 41328 41329
all 41330
spec 74 5 4982
spec 41331 17026 41332
spec 41327 255 41333
refl 41321
law 41335
subst 41323 41316 41169 41334 41336
+ 1 41318
= 41319 41338
refl 41317
law 41340
subst 41339 7697 5 7707 41341
subst 41320 41321 41170 41337 41342
* 17 371
+ 7698 70
= 41344 41345
spec 41331 51 41332
spec 41346 17027 41347
subst 41315 41317 41170 41343 41348
refl 41312
law 41350
subst 41314 41306 41170 41349 41351
+ 1 41309
= 41310 41353
= 41308 1
* 1 17027
+ 52 41356
* 5 41275
+ 7697 41358
= 41359 1
+ 1 41356
+ 5 41358
= 41362 8
* 5 41324
+ 41175 59
= 41364 41365
spec 73 17026 11938
spec 41366 255 41367
refl 41361
law 41369
subst 41363 41356 41279 41368 41370
+ 1 41358
= 41359 41372
refl 41357
law 41374
subst 41373 52 1 11931 41375
subst 41360 41361 41280 41371 41376
spec 11937 17027 11939
subst 41355 41357 41280 41377 41378
refl 41307
law 41380
subst 41354 41305 41280 41379 41381
subst 41311 41312 41281 41352 41382
* 34052 1
+ 59 70
= 41384 41385
spec 80 1 4982
spec 79 5 41387
spec 41386 41273 41388
subst 41278 41307 41281 41383 41389
subst 41278 41281 41173 41304 41390
* 13 3748
* 34052 5173
= 41393 41384
= 5173 1
+ 17027 51
+ 41275 51
= 41397 1
+ 17026 17032
+ 17041 371
+ 51 41324
= 41400 41401
+ 17154 8
+ 17154 1
+ 5 41404
= 41403 41405
all 41406
spec 34 17026 4982
spec 41407 51 41408
spec 41402 255 41409
+ 17026 17063
+ 673 51
+ 17041 41412
= 41413 41324
spec 17037 51 17038
refl 41411
law 41416
subst 41414 17063 17032 41415 41417
+ 41275 1
+ 17041 1503
= 41419 41420
+ 17154 5
+ 41422 1
= 41423 41403
all 41424
spec 23 17026 4982
spec 41425 255 41426
spec 41421 51 41427
subst 41398 41411 41399 41418 41428
subst 41398 41399 41273 41410 41429
s 17027
= 1 41397
+ 17027 0
s 41433
+ 41275 0
s 41435
= 41436 208
add0 17027
law 41438
refl 41434
law 41440
subst 41437 41433 17027 41439 41441
addS 17027 0
law 41443
subst 41398 41434 41431 41442 41444
refl 41396
law 41446
subst 41432 41396 41431 41445 41447
= 5173 208
refl 3748
law 41450
subst 41449 3747 17027 17086 41451
subst 41395 41431 41396 41448 41452
subst 41395 41396 41273 41430 41453
refl 41392
law 41455
subst 41394 3748 41273 41454 41456
= 41140 5178
refl 41136
law 41459
subst 41458 8 13 34074 41460
subst 41272 41392 41274 41457 41461
subst 41272 41274 41173 41391 41462
refl 41137
law 41464
subst 41271 41136 41173 41463 41465
subst 41168 41174 41166 41270 41466
subst 41167 41137 41166 41467 41465
+ 41163 41280
+ 27459 142
+ 41176 41470
+ 17 41471
+ 41472 41283
= 41473 1
+ 19248 41162
+ 41160 41475
+ 1 41476
+ 5 41477
+ 937 41471
+ 41175 41479
+ 5 41480
+ 17 41481
= 41482 1
+ 5 41476
+ 1 41484
+ 17 41480
+ 5 41486
= 41487 8
= 41486 1
+ 5 41475
+ 41160 41490
+ 17 41479
+ 41175 41492
= 41493 41194
+ 17 24937
+ 937 25
= 41495 41496
spec 19121 19248 19122
spec 41497 41162 41498
refl 41491
law 41500
subst 41494 41490 41164 41499 41501
+ 17 41194
+ 41175 25
= 41503 41504
spec 19121 41160 19122
spec 41505 41475 41506
subst 41489 41491 41165 41502 41507
refl 41485
law 41509
subst 41488 41484 41165 41508 41510
spec 19121 1 19122
spec 32 41476 41512
subst 41483 41485 41166 41511 41513
+ 41162 41280
+ 5 41515
+ 41471 41283
+ 17 41517
= 41518 25
= 41517 1
+ 19248 41161
+ 41160 41521
+ 1 41522
+ 27985 41523
+ 937 41470
+ 41175 41525
+ 5 41526
+ 41176 41527
= 41528 1
+ 27985 41522
+ 1 41530
+ 41176 41526
+ 5 41532
= 41533 8
= 41532 1
+ 27985 41521
+ 41160 41536
+ 41176 41525
+ 41175 41538
= 41539 41194
+ 41176 24937
+ 41176 1
+ 937 41542
= 41541 41543
+ 41212 1
+ 5 41545
= 41215 41546
all 41547
spec 34 27985 4982
spec 41548 19248 41549
spec 41544 41161 41550
refl 41537
law 41552
subst 41540 41536 41475 41551 41553
+ 41176 41194
+ 41175 41542
= 41555 41556
spec 41548 41160 41549
spec 41557 41521 41558
subst 41535 41537 41476 41554 41559
refl 41531
law 41561
subst 41534 41530 41476 41560 41562
+ 41176 8
+ 5 41542
= 41564 41565
spec 41548 1 41549
spec 41566 41522 41567
subst 41529 41531 41477 41563 41568
+ 41161 41280
+ 27985 41570
+ 41470 41283
+ 41176 41572
= 41573 41542
= 41572 1
+ 19248 127
+ 41160 41576
+ 1 41577
+ 398 41578
+ 937 142
+ 41175 41580
+ 5 41581
+ 27459 41582
= 41583 1
+ 398 41577
+ 1 41585
+ 27459 41581
+ 5 41587
= 41588 8
= 41587 1
+ 398 41576
+ 41160 41591
+ 27459 41580
+ 41175 41593
= 41594 41194
+ 27459 24937
+ 937 41209
= 41596 41597
+ 18295 8
+ 18295 1
+ 5 41600
= 41599 41601
all 41602
spec 34 398 4982
spec 41603 19248 41604
spec 41598 127 41605
refl 41592
law 41607
subst 41595 41591 41521 41606 41608
+ 27459 41194
+ 41175 41209
= 41610 41611
spec 41603 41160 41604
spec 41612 41576 41613
subst 41590 41592 41522 41609 41614
refl 41586
law 41616
subst 41589 41585 41522 41615 41617
+ 27459 8
+ 5 41209
= 41619 41620
spec 41603 1 41604
spec 41621 41577 41622
subst 41584 41586 41523 41618 41623
+ 127 41280
+ 398 41625
+ 142 41283
+ 27459 41627
= 41628 41209
= 41627 1
+ 127 41279
+ 1 41631
+ 142 41282
+ 5 41633
= 41634 8
= 41633 1
+ 127 19248
+ 41160 41637
+ 142 937
+ 41175 41639
= 41640 41194
spec 19129 19248 19130
refl 41638
law 41643
subst 41641 41637 41576 41642 41644
+ 142 41194
+ 41175 143
= 41646 41647
spec 19186 41160 19187
spec 41648 19248 41649
subst 41636 41638 41577 41645 41650
refl 41632
law 41652
subst 41635 41631 41577 41651 41653
spec 19186 1 19187
spec 19301 41279 41655
subst 41630 41632 41578 41654 41656
refl 41626
law 41658
subst 41629 41625 41578 41657 41659
+ 41470 1
+ 27459 143
= 41661 41662
+ 18295 5
+ 41664 1
= 41665 41599
all 41666
spec 23 398 4982
spec 41667 127 41668
spec 41663 41280 41669
subst 41575 41626 41579 41660 41670
subst 41575 41579 41523 41624 41671
refl 41571
law 41673
subst 41574 41570 41523 41672 41674
+ 41471 1
+ 41176 41661
= 41676 41677
spec 41217 41161 41218
spec 41678 41280 41679
subst 41520 41571 41524 41675 41680
subst 41520 41524 41477 41569 41681
refl 41516
law 41683
subst 41519 41515 41477 41682 41684
+ 41472 1
+ 17 41676
= 41686 41687
spec 19139 41162 19140
spec 41688 41280 41689
subst 41474 41516 41478 41685 41690
subst 41474 41478 41166 41514 41691
+ 41163 40940
+ 41472 41152
= 41694 41686
= 41152 1
* 41273 1
* 41276 5
= 41698 1
* 17027 1
+ 55 41700
* 41275 5
+ 379 41702
= 41703 1
+ 1 41700
+ 5 41702
= 41706 8
= 41702 1
+ 38059 1283
* 17041 5
+ 41710 27128
= 41711 1
+ 41160 1283
+ 41175 27128
= 41714 41194
refl 41713
law 41716
subst 41715 1283 19248 27705 41717
= 41711 34344
= 41710 1
* 142 19248
* 255 937
= 41722 1
* 19220 255
* 398 1
* 5 1283
= 41725 41726
spec 85 142 29739
spec 41727 255 41728
* 1428 255
* 2092 673
= 41731 17056
refl 41730
law 41733
subst 41732 1428 19220 19251 41734
= 1 41731
spec 28006 1 28007
spec 29779 255 41737
subst 41736 41730 41721 41738 41734
subst 41723 41730 41724 41735 41739
subst 41723 41724 41160 41729 41740
* 255 27128
= 41742 1283
refl 38060
law 41744
subst 41743 1283 19248 27705 41745
spec 28021 1 28022
subst 41720 38060 41721 41746 41747
subst 41720 41721 41160 41741 41748
refl 41709
law 41750
subst 41719 38059 41160 41749 41751
subst 41712 41713 41279 41718 41752
* 41275 1
+ 28019 1554
= 41754 41755
* 41422 1
* 17154 1
+ 41758 59
= 41757 41759
all 41760
spec 80 17026 4982
spec 41761 255 41762
spec 41756 1 41763
subst 41708 41709 41279 41753 41764
refl 41705
law 41766
subst 41707 41700 41279 41765 41767
+ 1 41702
= 41703 41769
refl 41701
law 41771
subst 41770 55 1 9415 41772
subst 41704 41705 41280 41768 41773
* 41276 1
+ 55 41754
= 41775 41776
spec 10547 17027 10548
spec 41777 1 41778
subst 41699 41701 41280 41774 41779
= 41152 64
subst 41781 3748 41273 41454 41155
subst 41696 41697 41280 41780 41782
refl 41693
law 41784
subst 41695 40940 41280 41783 41785
+ 1 41152
= 41158 41787
= 41149 1
= 41149 19128
= 41148 1
= 41148 70
refl 41143
law 41793
subst 41792 3748 41273 41454 41794
subst 41791 41306 41170 41349 41795
refl 41144
law 41797
subst 41790 41143 41170 41796 41798
subst 41789 41197 41163 41229 41799
+ 41144 40940
refl 41801
law 41802
subst 41788 41144 41163 41800 41803
subst 41159 41693 41469 41786 41804
subst 41159 41469 41166 41692 41805
subst 41159 41166 41137 41468 41806
subst 41151 40940 17 41157 41807
subst 41142 41144 673 41147 41808
mp 41138 41139 41809
intro 41810
mp 41135 4982 41811
intro 41812
gen 41813
mp 41131 4982 41814
intro 41815
dne 41816
mp 41128 4982 41817
intro 41818
gen 41819
mp 347 41124 41820
intro 41821
dne 41822
mp 640 41118 41823
intro 41824
intro 41825
intro 41826
gen 41827
gen 41828
gen 41829
gen 41830
gen 41831
mp 650 41111 41832
intro 41833
* 753 2218
+ 127 41835
= 41836 1
* 17 10972
* 1 41838
+ 17 2745
+ 5 41840
+ 41839 41841
+ 29731 41842
+ 29722 41843
+ 64 41844
* 5 2218
+ 41846 127
* 41847 253
+ 41848 17
= 1 41849
= 41849 1
+ 41839 41840
+ 29731 41852
+ 29722 41853
+ 64 41854
+ 41855 5
* 5 2740
* 127 11021
* 5 41858
+ 127 9416
+ 41859 41860
+ 27552 41861
+ 41857 41862
+ 1949 41863
+ 41864 17
= 41865 1
+ 41854 5
+ 64 41867
+ 41863 17
+ 1949 41869
= 41870 28089
= 41869 1
+ 41853 5
+ 29722 41873
+ 41862 17
+ 41857 41875
+ 41857 1
= 41876 41877
= 41875 1
+ 41852 5
+ 29731 41880
+ 41861 17
+ 27552 41882
+ 27552 1
= 41883 41884
= 41882 1
+ 41840 5
+ 41839 41887
+ 41860 17
+ 41859 41889
+ 41859 1
= 41890 41891
= 41889 1
+ 5 2745
+ 17 41894
+ 127 25
+ 17 128
= 41896 41897
spec 19302 5 19303
spec 41898 2745 41899
+ 2745 5
+ 17 41901
+ 9416 17
+ 127 41903
= 41904 128
+ 9416 1
+ 1 9416
= 41906 41907
spec 15 2745 4982
spec 41908 5 41909
refl 41902
law 41911
subst 41905 41901 41894 41910 41912
+ 41860 1
+ 127 41906
= 41914 41915
spec 19316 2745 19317
spec 41916 5 41917
subst 41893 41902 41895 41913 41918
subst 41893 41895 41841 41900 41919
refl 41888
law 41921
subst 41892 41887 41841 41920 41922
+ 41861 1
+ 41859 41914
= 41924 41925
* 142 11130
* 17 41927
+ 41928 5
+ 41929 1
+ 41928 8
= 41930 41931
all 41932
spec 23 41839 4982
spec 41933 41840 41934
spec 41926 5 41935
subst 41886 41888 41842 41923 41936
refl 41881
law 41938
subst 41885 41880 41842 41937 41939
+ 41862 1
+ 27552 41924
= 41941 41942
* 17 17026
+ 41944 5
+ 41945 1
+ 41944 8
= 41946 41947
all 41948
spec 23 29731 4982
spec 41949 41852 41950
spec 41943 5 41951
subst 41879 41881 41843 41940 41952
refl 41874
law 41954
subst 41878 41873 41843 41953 41955
+ 41863 1
+ 41857 41941
= 41957 41958
* 17 884
+ 41960 5
+ 41961 1
+ 41960 8
= 41962 41963
all 41964
spec 23 29722 4982
spec 41965 41853 41966
spec 41959 5 41967
subst 41872 41874 41844 41956 41968
refl 41868
law 41970
subst 41871 41867 41844 41969 41971
+ 41864 1
+ 1949 41957
= 41973 41974
+ 41901 1
+ 2745 8
= 41976 41977
all 41978
spec 23 64 4982
spec 41979 41854 41980
spec 41975 5 41981
subst 41866 41868 41845 41972 41982
= 41849 42
= 41848 1
+ 29731 17
+ 64 41986
* 41987 19113
+ 27552 127
+ 1949 41989
* 41990 17030
= 41991 1
+ 64 29722
+ 41993 41853
+ 1949 41857
+ 41995 1
+ 1949 41877
= 41996 41997
spec 41979 29722 41980
spec 41998 41853 41999
* 64 19113
* 41986 19113
+ 42001 42002
* 1949 17030
* 41989 17030
+ 42004 42005
= 42006 1
+ 41993 42002
+ 41995 42005
= 42009 41996
= 42005 1
+ 29731 41839
+ 42012 41840
+ 27552 41859
+ 42014 1
+ 27552 41891
= 42015 42016
spec 41949 41839 41950
spec 42017 41840 42018
* 29731 19113
* 17 19113
+ 42020 42021
* 27552 17030
* 127 17030
+ 42023 42024
= 42025 1
+ 42012 42021
+ 42014 42024
= 42028 42015
= 42024 1
+ 7698 2745
* 127 51
+ 42032 9416
= 42033 41907
refl 42031
law 42035
subst 42034 7698 17 30229 42036
* 127 371
+ 42032 450
= 42038 42039
* 142 8
+ 2124 1428
= 42041 42042
all 42043
spec 74 17 4982
spec 42044 51 42045
spec 42040 127 42046
subst 42030 42031 41840 42037 42047
refl 42027
law 42049
subst 42029 42021 41840 42048 42050
+ 1 42024
= 42025 42052
= 42023 1
* 29731 51
* 29731 127
+ 42055 42056
* 27552 51
* 27552 142
+ 42058 42059
= 42060 1
+ 29731 42056
+ 27552 42059
= 42063 41884
= 42059 1
* 2745 127
* 1 42066
* 9416 142
* 5 42068
= 42069 59
spec 30662 127 30663
refl 42067
law 42072
subst 42070 42066 41838 42071 42073
* 27552 1
* 5 30660
= 42075 42076
spec 85 2745 29739
spec 42077 127 42078
subst 42065 42067 41839 42074 42079
refl 42062
law 42081
subst 42064 42056 41839 42080 42082
+ 1 42059
= 42060 42084
spec 53 29731 4982
refl 42057
law 42087
subst 42085 42055 29731 42086 42088
subst 42061 42062 42012 42083 42089
* 27552 371
+ 42058 42075
= 42091 42092
* 41944 8
* 41944 5
* 41944 1
+ 42095 42096
= 42094 42097
all 42098
spec 74 29731 4982
spec 42099 51 42100
spec 42093 127 42101
subst 42054 42057 42012 42090 42102
refl 42022
law 42104
subst 42053 42020 42012 42103 42105
subst 42026 42027 42013 42051 42106
* 41989 1
+ 42075 450
= 42108 42109
* 41945 1
+ 42096 59
= 42111 42112
all 42113
spec 80 29731 4982
spec 42114 17 42115
spec 42110 19113 42116
subst 42011 42022 42013 42107 42117
subst 42011 42013 41853 42019 42118
refl 42008
law 42120
subst 42010 42002 41853 42119 42121
+ 1 42005
= 42006 42123
= 42004 1
* 64 51
* 64 127
+ 42126 42127
* 1949 51
* 1949 142
+ 42129 42130
= 42131 1
+ 64 42127
+ 1949 42130
= 42134 28089
spec 29738 127 29740
refl 42133
law 42137
subst 42135 42127 29722 42136 42138
+ 1 42130
= 42131 42140
spec 53 64 4982
refl 42128
law 42143
subst 42141 42126 64 42142 42144
subst 42132 42133 41993 42139 42145
* 1949 371
+ 42129 29736
= 42147 42148
* 2745 8
* 2745 5
+ 42151 30631
= 42150 42152
all 42153
spec 74 64 4982
spec 42154 51 42155
spec 42149 127 42156
subst 42125 42128 41993 42146 42157
refl 42003
law 42159
subst 42124 42001 41993 42158 42160
subst 42007 42008 41994 42122 42161
* 41990 1
+ 29736 42108
= 42163 42164
* 41901 1
+ 30631 59
= 42166 42167
all 42168
spec 80 64 4982
spec 42169 41986 42170
spec 42165 19113 42171
subst 41992 42003 41994 42162 42172
subst 41992 41994 41855 42000 42173
* 41987 276
* 41990 253
= 42176 42163
refl 42175
law 42178
subst 42177 276 19113 36545 42179
* 1 253
= 41848 42181
= 41847 1
+ 64 29731
+ 42184 17
+ 1949 27552
+ 42186 1
+ 1949 41884
= 42187 42188
spec 41979 29731 41980
spec 42189 17 42190
= 41847 17851
= 41846 1
* 1 41894
* 5 25
+ 1949 59
= 42195 42196
spec 73 5 11938
spec 42197 2745 42198
= 41846 59
= 2218 1
= 2218 42
refl 619
law 42203
subst 42202 529 2745 27366 42204
subst 42201 41901 41894 41910 42205
refl 622
law 42207
subst 42200 619 41894 42206 42208
subst 42193 42194 42184 42199 42209
refl 623
law 42211
subst 42192 622 42184 42210 42212
subst 42183 42185 41987 42191 42213
refl 624
law 42215
subst 42182 623 41987 42214 42216
subst 41985 42175 41988 42180 42217
subst 41985 41988 41855 42174 42218
refl 625
law 42220
subst 41984 624 41855 42219 42221
subst 41851 41856 41845 41983 42222
subst 41850 625 41845 42223 42221
+ 41839 41894
+ 29731 42225
+ 29722 42226
+ 64 42227
+ 17 42228
+ 17 9416
+ 41859 42230
+ 27552 42231
+ 41857 42232
+ 1949 42233
+ 127 42234
= 42235 1
+ 17 42227
+ 64 42237
+ 127 42233
+ 1949 42239
= 42240 28089
= 42239 1
+ 17 42226
+ 29722 42243
+ 127 42232
+ 41857 42245
= 42246 41877
= 42245 1
+ 17 42225
+ 29731 42249
+ 127 42231
+ 27552 42251
= 42252 41884
= 42251 1
+ 41839 41895
+ 127 42230
+ 41859 42256
= 42257 41891
refl 42255
law 42259
subst 42258 41895 41841 41900 42260
+ 127 41891
+ 41859 128
= 42262 42263
spec 19302 41839 19303
spec 42264 41894 42265
subst 42254 42255 41842 42261 42266
refl 42250
law 42268
subst 42253 42249 41842 42267 42269
+ 127 41884
+ 27552 128
= 42271 42272
spec 19302 29731 19303
spec 42273 42225 42274
subst 42248 42250 41843 42270 42275
refl 42244
law 42277
subst 42247 42243 41843 42276 42278
+ 127 41877
+ 41857 128
= 42280 42281
spec 19302 29722 19303
spec 42282 42226 42283
subst 42242 42244 41844 42279 42284
refl 42238
law 42286
subst 42241 42237 41844 42285 42287
+ 127 28089
+ 1949 128
= 42289 42290
spec 19302 64 19303
spec 42291 42227 42292
subst 42236 42238 41845 42288 42293
= 41836 128
= 41835 1
+ 1 1058
+ 51 42297
* 42298 41894
+ 5 1799
+ 51 42300
* 42301 42230
= 42302 1
+ 29722 42012
+ 64 42304
+ 41894 42305
+ 41857 42014
+ 1949 42307
+ 42230 42308
= 42309 1
+ 41839 2745
+ 29731 42311
+ 29722 42312
+ 64 42313
+ 5 42314
+ 41859 9416
+ 27552 42316
+ 41857 42317
+ 1949 42318
+ 17 42319
= 42320 1
+ 5 42313
+ 64 42322
+ 17 42318
+ 1949 42324
= 42325 28089
= 42324 1
+ 5 42312
+ 29722 42328
+ 17 42317
+ 41857 42330
= 42331 41877
= 42330 1
+ 5 42311
+ 29731 42334
+ 17 42316
+ 27552 42336
= 42337 41884
+ 17 41891
+ 41859 25
= 42339 42340
spec 19121 41839 19122
spec 42341 2745 42342
refl 42335
law 42344
subst 42338 42334 42225 42343 42345
+ 17 41884
+ 27552 25
= 42347 42348
spec 19121 29731 19122
spec 42349 42311 42350
subst 42333 42335 42226 42346 42351
refl 42329
law 42353
subst 42332 42328 42226 42352 42354
+ 17 41877
+ 41857 25
= 42356 42357
spec 19121 29722 19122
spec 42358 42312 42359
subst 42327 42329 42227 42355 42360
refl 42323
law 42362
subst 42326 42322 42227 42361 42363
+ 17 28089
+ 1949 25
= 42365 42366
spec 19121 64 19122
spec 42367 42313 42368
subst 42321 42323 42228 42364 42369
+ 2745 42305
+ 5 42371
+ 9416 42308
+ 17 42373
= 42374 25
= 42373 1
+ 2745 42304
+ 64 42377
+ 9416 42307
+ 1949 42379
= 42380 28089
= 42379 1
+ 2745 42012
+ 29722 42383
+ 9416 42014
+ 41857 42385
= 42386 41877
= 42385 1
+ 2745 41839
+ 29731 42389
+ 9416 41859
+ 27552 42391
= 42392 41884
spec 41908 41839 41909
refl 42390
law 42395
subst 42393 42389 42311 42394 42396
+ 9416 41884
+ 27552 41906
= 42398 42399
+ 17026 8
+ 17026 1
+ 5 42402
= 42401 42403
all 42404
spec 34 2745 4982
spec 42405 29731 42406
spec 42400 41839 42407
subst 42388 42390 42312 42397 42408
refl 42384
law 42410
subst 42387 42383 42312 42409 42411
+ 9416 41877
+ 41857 41906
= 42413 42414
spec 42405 29722 42406
spec 42415 42012 42416
subst 42382 42384 42313 42412 42417
refl 42378
law 42419
subst 42381 42377 42313 42418 42420
+ 9416 28089
+ 1949 41906
= 42422 42423
spec 42405 64 42406
spec 42424 42304 42425
subst 42376 42378 42314 42421 42426
refl 42372
law 42428
subst 42375 42371 42314 42427 42429
+ 42230 1
+ 17 41906
= 42431 42432
spec 19139 2745 19140
spec 42433 42305 42434
subst 42310 42372 42315 42430 42435
subst 42310 42315 42228 42370 42436
* 51 41894
* 42297 41894
+ 42438 42439
* 51 42230
* 42300 42230
+ 42441 42442
= 42443 1
+ 41894 42439
+ 42230 42442
= 42446 42431
= 42442 1
+ 29722 41839
+ 42184 42449
+ 41857 41859
+ 42186 42451
= 42452 1
+ 29731 42449
+ 64 42454
+ 27552 42451
+ 1949 42456
= 42457 28089
+ 27552 41877
+ 41857 41884
= 42459 42460
+ 41944 1
+ 5 42462
= 41947 42463
all 42464
spec 34 29731 4982
spec 42465 29722 42466
spec 42461 41839 42467
refl 42455
law 42469
subst 42458 42454 42304 42468 42470
spec 42189 42449 42190
subst 42453 42455 42305 42471 42472
* 1058 41894
+ 42194 42474
* 5 42230
* 1799 42230
+ 42476 42477
= 42478 1
+ 42184 42474
+ 42186 42477
= 42481 42187
= 42477 1
* 1058 5
* 1058 2745
+ 42484 42485
* 1799 17
* 1799 9416
+ 42487 42488
= 42489 1
+ 29722 42485
+ 41857 42488
= 42492 41877
= 42488 1
* 127 2745
* 1 42495
* 142 9416
* 5 42497
= 42498 59
= 42497 1
* 529 127
* 2217 142
= 42502 19220
refl 42501
law 42504
subst 42503 529 2745 27366 42505
= 1 42502
* 142 450
= 30612 42508
spec 29780 17 29781
spec 42509 127 42510
subst 42507 42501 42495 42511 42505
subst 42500 42501 42066 42506 42512
subst 42500 42066 41838 42071 42513
refl 42496
law 42515
subst 42499 42495 41838 42514 42516
spec 29768 2745 29769
subst 42494 42496 41839 42517 42518
refl 42491
law 42520
subst 42493 42485 41839 42519 42521
+ 1 42488
= 42489 42523
= 42487 1
* 5 161
= 42526 59
refl 28842
law 42528
subst 42527 163 1758 27490 42529
spec 29768 5 29769
subst 42525 28842 29722 42530 42531
refl 42486
law 42533
subst 42524 42484 29722 42532 42534
subst 42490 42491 42449 42522 42535
* 1799 25
+ 42487 29766
= 42537 42538
* 2735 8
* 2735 5
+ 42541 27573
= 42540 42542
all 42543
spec 74 1058 4982
spec 42544 5 42545
spec 42539 2745 42546
subst 42483 42486 42449 42536 42547
refl 42480
law 42549
subst 42482 42474 42449 42548 42550
+ 1 42477
= 42478 42552
refl 42475
law 42554
subst 42553 42194 42184 42199 42555
subst 42479 42480 42450 42551 42556
* 42300 1
+ 59 29766
= 42558 42559
spec 79 1058 41387
spec 42560 41894 42561
subst 42448 42475 42450 42557 42562
subst 42448 42450 42305 42473 42563
refl 42445
law 42565
subst 42447 42439 42305 42564 42566
+ 1 42442
= 42443 42568
= 42441 1
* 51 2745
+ 379 42571
* 51 9416
+ 11575 42573
= 42574 1
+ 5 42571
+ 17 42573
= 42577 25
spec 56 2745 4982
refl 42576
law 42580
subst 42578 42571 2745 42579 42581
+ 1 42573
= 42574 42583
refl 42572
law 42585
subst 42584 379 5 35681 42586
subst 42575 42576 41894 42582 42587
* 51 25
+ 11575 55
= 42589 42590
spec 10527 5 10528
spec 42591 2745 42592
subst 42570 42572 41894 42588 42593
refl 42440
law 42595
subst 42569 42438 41894 42594 42596
subst 42444 42445 42306 42567 42597
* 42301 1
+ 55 42558
= 42599 42600
spec 10547 42297 10548
spec 42601 41894 42602
subst 42303 42440 42306 42598 42603
subst 42303 42306 42228 42437 42604
* 42298 619
* 42301 2218
= 42607 42599
refl 42606
law 42609
subst 42608 619 41894 42206 42610
* 1 2218
= 41835 42612
= 753 1
+ 42297 51
+ 42300 51
= 42616 1
+ 51 1058
+ 1 42618
+ 5 371
= 42620 10495
spec 34 1 4982
spec 33 51 42622
spec 42621 1058 42623
+ 1058 51
+ 1 42625
+ 1799 51
+ 5 42627
= 42628 8
+ 1 1799
= 35042 42630
spec 15 1058 4982
spec 42631 51 42632
refl 42626
law 42634
subst 42629 42625 42618 42633 42635
+ 42300 1
+ 5 35042
= 42637 42638
spec 22 1058 41267
spec 42639 51 42640
subst 42617 42626 42619 42636 42641
subst 42617 42619 42298 42624 42642
s 42297
= 1 42616
+ 42297 0
s 42646
+ 42300 0
s 42648
= 42649 208
add0 42297
law 42651
refl 42647
law 42653
subst 42650 42646 42297 42652 42654
addS 42297 0
law 42656
subst 42617 42647 42644 42655 42657
refl 42615
law 42659
subst 42645 42615 42644 42658 42660
= 753 208
= 261 1
* 19113 1
* 17030 5
= 42665 1
+ 55 450
+ 379 2124
= 42668 1
+ 1 450
+ 5 2124
= 42671 8
refl 42670
law 42673
subst 42672 450 1058 28307 42674
+ 1 2124
= 42668 42676
refl 42667
law 42678
subst 42677 55 1 9415 42679
subst 42669 42670 42297 42675 42680
spec 36527 1 36528
subst 42666 42667 42297 42681 42682
= 261 64
refl 281
law 42685
subst 42684 276 19113 36545 42686
subst 42663 42664 42297 42683 42687
refl 618
law 42689
subst 42662 281 42297 42688 42690
subst 42614 42644 42615 42661 42691
subst 42614 42615 42298 42643 42692
refl 620
law 42694
subst 42613 618 42298 42693 42695
subst 42296 42606 42299 42611 42696
subst 42296 42299 42228 42605 42697
refl 621
law 42699
subst 42295 620 42228 42698 42700
subst 41837 42229 41845 42294 42701
subst 41837 41845 625 42224 42702
gen 42703
gen 42704
gen 42705
gen 42706
mp 630 41834 42707
intro 42708
imp 599 40765
all 42710
imp 42711 89
all 42712
imp 42713 89
imp 219 42714
all 42715
spec 42715 1 4982
mp 107 42717 11676
intro 42718
imp 293 40765
all 42720
imp 42721 89
all 42722
imp 42723 89
imp 249 42724
imp 42715 42725
all 42726
imp 3134 608
all 42728
imp 42729 89
all 42730
imp 42731 89
imp 112 42732
ind 42715
s 32544
* 42735 1
* 309 0
s 42737
= 42736 42738
imp 42739 89
all 42740
imp 42741 89
imp 3134 42742
all 42743
spec 42730 0 4982
mp 42744 42745 9512
intro 42746
intro 42747
mp 42733 42734 42748
spec 40707 5 40708
mp 117 42750 40710
mp 249 42751 4982
mp 219 4982 42752
* 5173 17
s 42754
= 40775 42755
imp 42756 89
all 42757
imp 42758 89
imp 31855 42759
all 42760
imp 42761 89
all 42762
imp 42763 89
* 560 5
= 42765 40941
imp 42766 89
all 42767
imp 42768 89
imp 42769 89
all 42770
* 675 5
= 42772 40953
imp 42773 89
all 42774
imp 42775 89
imp 42776 89
all 42777
imp 42778 89
imp 2186 42779
imp 11153 42780
imp 40306 42781
imp 3382 42782
imp 7157 2536
imp 441 42784
all 42785
* 772 5
s 40979
= 42787 42788
imp 42789 89
all 42790
imp 42791 89
imp 42792 89
all 42793
imp 42794 89
imp 249 42795
imp 12135 42796
imp 42786 42797
imp 7233 42798
all 42799
imp 544 2515
imp 441 42801
all 42802
* 805 5
* 3767 1
s 42805
= 42804 42806
imp 42807 89
all 42808
imp 42809 89
imp 42810 89
all 42811
imp 42812 89
imp 249 42813
imp 555 42814
imp 42803 42815
imp 5814 42816
all 42817
all 42818
spec 576 127 4982
spec 42819 17 42820
spec 42800 17 42821
spec 42783 5 42822
mp 540 42823 4982
mp 551 42824 4982
mp 11149 42825 11189
mp 827 42826 4982
* 7517 17
s 42828
= 41079 42829
imp 42830 89
all 42831
imp 42832 89
imp 34555 42833
all 42834
imp 42835 89
all 42836
imp 42837 89
= 7 876
imp 42839 89
all 42840
imp 42841 89
* 40501 1
* 6761 17
s 42844
= 42843 42845
imp 42846 89
all 42847
imp 42848 89
imp 42842 42849
all 42850
imp 42851 89
all 42852
imp 42853 89
* 142 42829
+ 42855 17
* 7517 42856
s 42857
= 41079 42858
imp 42859 89
all 42860
imp 42861 89
imp 34555 42862
all 42863
* 17 40941
+ 42865 1
spec 42852 42866 4982
* 805 1
= 42868 5
imp 42869 89
all 42870
imp 42871 89
s 41152
* 40824 42873
* 127 42873
+ 42875 5
* 5173 42876
s 42877
= 1 42858
* 7517 1
s 42880
* 142 42881
+ 42882 1
* 7517 42883
s 42884
* 41053 42881
= 42885 42886
* 6761 1
s 42888
* 5 42889
+ 42890 1
* 6761 42891
s 42892
* 6761 5
s 42894
* 42895 42889
= 42893 42896
all 42897
spec 587 5173 4982
spec 42898 127 42899
spec 42887 5 42900
refl 42878
law 42902
subst 42879 42878 42874 42901 42903
imp 5576 89
* 41053 42829
= 41079 42906
imp 42907 89
all 42908
imp 42909 89
* 6761 255
s 42911
= 42868 42912
imp 42913 89
all 42914
imp 42915 89
* 42912 5
= 42868 42917
imp 42918 89
all 42919
imp 42920 89
imp 42916 42921
= 41012 17
imp 42923 89
all 42924
imp 42925 89
= 41012 69
imp 42927 89
all 42928
imp 42929 89
imp 42926 42930
all 42931
* 208 673
s 42933
spec 461 42934 4982
spec 42932 40824 42935
spec 42922 42873 42936
= 42843 42912
imp 42938 89
all 42939
imp 42940 89
imp 24375 42941
spec 42942 1 4982
spec 224 142 11386
spec 463 142 31856
mp 34555 42945 4982
mp 3395 42944 42946
mp 42905 42947 4982
mp 2226 42943 42948
mp 41083 42937 42949
mp 42910 4982 42950
intro 42951
* 6761 127
s 42953
* 42912 42954
= 42843 42955
imp 42956 89
all 42957
imp 42958 89
subst 3823 1 142 4982 5798
* 876 777
s 42961
* 42962 1
= 42963 5
imp 42964 89
all 42965
imp 42966 89
* 42873 40824
= 1 42906
* 41053 1
* 1 41053
= 42970 42971
spec 66 40824 4982
spec 42972 42873 42973
refl 42874
law 42975
subst 42969 42874 42968 42974 42976
* 39709 1
= 42978 42829
imp 42979 89
all 42980
imp 42981 89
= 42963 42954
imp 42983 89
all 42984
imp 42985 89
* 42954 5
= 42963 42987
imp 42988 89
all 42989
imp 42990 89
imp 42986 42991
* 1296 810
s 42993
* 42994 1
= 42995 17
imp 42996 89
all 42997
imp 42998 89
= 42995 69
imp 43000 89
all 43001
imp 43002 89
imp 42999 43003
all 43004
spec 461 39680 4982
spec 43005 42873 43006
spec 42992 40824 43007
* 39680 17
= 43009 42873
spec 42980 17 4982
mp 43010 43011 4982
intro 43012
mp 42982 43008 43013
subst 42967 42968 42874 42977 43014
subst 42959 142 1 42960 43015
mp 42910 4982 43016
intro 43017
mp 42905 42952 43018
intro 43019
dne 43020
subst 42872 42874 42878 42904 43021
intro 43022
gen 43023
mp 42864 42867 43024
intro 43025
mp 42854 4982 43026
intro 43027
gen 43028
mp 42768 4982 43029
intro 43030
dne 43031
mp 42838 4982 43032
intro 43033
gen 43034
mp 42771 42827 43035
intro 43036
dne 43037
mp 42764 4982 43038
intro 43039
gen 43040
mp 42713 42753 43041
intro 43042
dne 43043
intro 43044
intro 43045
gen 43046
mp 42727 42749 43047
mp 42716 42719 43048
intro 43049
intro 43050
gen 43051
gen 43052
mp 617 42709 43053
intro 43054
* 17 36329
+ 43056 5
* 127 43057
s 43058
= 43059 1
* 5 4658
* 1 43061
+ 1379 1949
+ 43062 43063
+ 51 43064
s 529
* 43066 36329
= 1 43067
= 43067 1
+ 51 1949
+ 51 1379
* 43070 43071
+ 51 2745
* 43073 36363
= 43074 1
+ 43062 1949
+ 43071 43076
* 5 41838
+ 43078 2745
+ 36363 43079
= 43080 1
+ 1379 43076
+ 51 43082
+ 1758 43079
+ 51 43084
= 43085 371
+ 43078 1
+ 1758 43087
+ 43078 19246
= 43088 43089
+ 2740 8
+ 5 36367
= 43091 43092
all 43093
spec 34 1379 4982
spec 43094 43062 43095
spec 43090 1949 43096
refl 43083
law 43098
subst 43086 43082 43064 43097 43099
+ 36363 1
+ 51 19246
= 43101 43102
spec 10497 1379 10498
spec 43103 43076 43104
subst 43081 43083 43065 43100 43105
* 51 43071
* 1949 43071
+ 43107 43108
* 51 36363
* 2745 36363
+ 43110 43111
= 43112 1
+ 43071 43108
+ 36363 43111
= 43115 43101
= 43111 1
+ 1949 43062
+ 2745 1
+ 1 2745
= 43119 43120
spec 15 1949 4982
spec 43121 43062 43122
* 1949 1379
+ 42129 43124
* 2745 51
* 2745 1758
+ 43126 43127
= 43128 1
+ 1949 43124
+ 2745 43127
= 43131 43119
= 43127 1
* 1 4658
* 5 43134
* 5 10972
* 17 43136
= 43137 1
* 64 4658
spec 29738 4658 29740
* 59 4658
* 69 10972
* 1 10972
= 43142 43143
refl 43141
law 43145
subst 43144 59 64 10929 43146
= 1 43142
spec 84 4658 29750
subst 43148 43141 43135 43149 43146
subst 43138 43141 43139 43147 43150
subst 43138 43139 43062 43140 43151
* 17 1379
* 5 43153
* 127 1758
* 17 43155
= 43156 70
= 43155 1
* 1379 17
spec 30640 17 30641
* 70 17
* 163 127
= 43162 1058
refl 43161
law 43164
subst 43163 70 1379 19259 43165
= 1 43162
spec 27465 17 30649
subst 43167 43161 43153 43168 43165
subst 43158 43161 43159 43166 43169
subst 43158 43159 43134 43160 43170
refl 43154
law 43172
subst 43157 43153 43134 43171 43173
spec 33404 1379 33405
subst 43133 43154 43135 43174 43175
subst 43133 43135 43062 43152 43176
refl 43130
law 43178
subst 43132 43124 43062 43177 43179
+ 1 43127
= 43128 43181
spec 53 1949 4982
refl 43125
law 43184
subst 43182 42129 1949 43183 43185
subst 43129 43130 43118 43180 43186
* 2745 371
+ 43126 30631
= 43188 43189
* 9416 8
+ 30632 30660
= 43191 43192
all 43193
spec 74 1949 4982
spec 43194 51 43195
spec 43190 1379 43196
subst 43117 43125 43118 43187 43197
subst 43117 43118 43076 43123 43198
refl 43114
law 43200
subst 43116 43108 43076 43199 43201
+ 1 43111
= 43112 43203
= 43110 1
* 51 1379
+ 4546 43206
* 51 1758
+ 4546 43208
= 43209 1
+ 51 43206
+ 51 43208
= 43212 371
spec 56 1379 4982
refl 43211
law 43215
subst 43213 43206 1379 43214 43216
+ 1 43208
= 43209 43218
refl 43207
law 43220
subst 43219 4546 51 10511 43221
subst 43210 43211 43071 43217 43222
spec 10523 1379 10529
subst 43205 43207 43071 43223 43224
refl 43109
law 43226
subst 43204 43107 43071 43225 43227
subst 43113 43114 43077 43202 43228
* 43073 1
+ 55 30631
= 43230 43231
spec 10547 1949 10548
spec 43232 43071 43233
subst 43075 43109 43077 43229 43234
subst 43075 43077 43065 43106 43235
* 43070 578
* 43073 36329
= 43238 43230
= 36329 1
+ 1379 51
+ 1 1758
= 19246 43242
spec 15 1379 4982
spec 43243 51 43244
s 1379
= 1 36366
= 36366 1
+ 1379 0
s 43249
= 36383 208
add0 1379
law 43252
refl 43250
law 43254
subst 43251 43249 1379 43253 43255
addS 1379 0
law 43257
subst 43248 43250 43246 43256 43258
refl 43241
law 43260
subst 43247 43241 43246 43259 43261
= 36329 208
refl 578
law 43264
subst 43263 70 1379 19259 43265
subst 43240 43246 43241 43262 43266
subst 43240 43241 43071 43245 43267
refl 43237
law 43269
subst 43239 578 43071 43268 43270
* 1 36329
= 43067 43272
= 43066 1
+ 1949 51
spec 43121 51 43122
s 1949
+ 2745 51
= 1 43278
= 43278 1
+ 1949 0
s 43281
+ 2745 0
s 43283
= 43284 208
add0 1949
law 43286
refl 43282
law 43288
subst 43285 43281 1949 43287 43289
addS 1949 0
law 43291
subst 43280 43282 43277 43290 43292
refl 43275
law 43294
subst 43279 43275 43277 43293 43295
= 43066 208
refl 583
law 43298
subst 43297 69 1949 30203 43299
subst 43274 43277 43275 43296 43300
subst 43274 43275 43070 43276 43301
refl 584
law 43303
subst 43273 583 43070 43302 43304
subst 43069 43237 43072 43271 43305
subst 43069 43072 43065 43236 43306
subst 43068 584 43065 43307 43304
+ 43064 51
+ 1758 2745
+ 43078 43310
+ 43311 51
= 43312 1
+ 51 43063
+ 43062 43314
+ 43078 371
+ 51 43087
= 43316 43317
* 17 41858
+ 43319 8
+ 43319 1
+ 5 43321
= 43320 43322
all 43323
spec 34 43062 4982
spec 43324 51 43325
spec 43318 43063 43326
+ 43063 51
+ 43062 43328
+ 43310 51
+ 43078 43330
= 43331 43087
= 43330 1
+ 1379 43070
+ 1758 371
= 43335 43102
spec 43094 51 43095
spec 43336 1949 43337
+ 1379 43275
+ 1758 43278
= 43340 19246
refl 43339
law 43342
subst 43341 43275 43070 43276 43343
+ 43310 1
+ 1758 43119
= 43345 43346
+ 2740 5
+ 43348 1
= 43349 43091
all 43350
spec 23 1379 4982
spec 43351 1949 43352
spec 43347 51 43353
subst 43333 43339 43334 43344 43354
subst 43333 43334 43314 43338 43355
refl 43329
law 43357
subst 43332 43328 43314 43356 43358
+ 43311 1
+ 43078 43345
= 43360 43361
+ 43319 5
+ 43363 1
= 43364 43320
all 43365
spec 23 43062 4982
spec 43366 43063 43367
spec 43362 51 43368
subst 43313 43329 43315 43359 43369
subst 43313 43315 43065 43327 43370
s 43064
= 1 43312
+ 43064 0
s 43374
+ 43311 0
s 43376
= 43377 208
add0 43064
law 43379
refl 43375
law 43381
subst 43378 43374 43064 43380 43382
addS 43064 0
law 43384
subst 43313 43375 43372 43383 43385
refl 43309
law 43387
subst 43373 43309 43372 43386 43388
= 43059 208
= 43058 1
* 1 1949
+ 43392 5
+ 1 43393
* 17 43394
+ 29728 17
+ 5 43396
* 127 43397
= 43398 1
* 17 43393
+ 70 43400
* 127 43396
+ 163 43402
= 43403 1
+ 1379 43400
+ 1758 43402
= 43406 19246
= 43402 1
* 17 43392
+ 43409 69
* 127 29728
+ 43411 529
= 43412 1
+ 43062 69
+ 43078 529
= 43415 43087
refl 43414
law 43417
subst 43416 69 1949 30203 43418
+ 1 529
= 43412 43420
= 43411 1
* 17 1949
* 1 43423
* 5 42495
= 43425 59
= 42495 1
* 1949 17
spec 33404 17 33405
* 69 17
= 42501 1058
refl 43430
law 43432
subst 43431 69 1949 30203 43433
= 1 42501
spec 33414 17 33415
subst 43435 43430 43423 43436 43433
subst 43427 43430 43428 43434 43437
subst 43427 43428 43061 43429 43438
refl 43424
law 43440
subst 43426 43423 43061 43439 43441
* 1379 1949
spec 30640 1949 30641
* 70 1949
* 163 2745
= 43446 29731
refl 43445
law 43448
subst 43447 70 1379 19259 43449
= 1 43446
spec 27465 1949 30649
subst 43451 43445 43409 43452 43449
subst 43422 43445 43443 43450 43453
subst 43422 43443 43424 43444 43454
subst 43422 43424 43062 43442 43455
refl 43410
law 43457
subst 43421 43409 43062 43456 43458
subst 43413 43414 43076 43419 43459
+ 29728 1
* 127 43461
+ 43411 450
= 43462 43463
spec 42044 43392 42045
spec 43464 5 43465
subst 43408 43410 43076 43460 43466
refl 43405
law 43468
subst 43407 43400 43076 43467 43469
+ 1 43402
= 43403 43471
refl 43401
law 43473
subst 43472 70 1379 19259 43474
subst 43404 43405 43082 43470 43475
spec 42044 1 42045
spec 41330 43393 43477
subst 43399 43401 43082 43476 43478
subst 43399 43082 43064 43097 43479
= 43058 450
= 43057 1
+ 43393 1
+ 43396 5
= 43484 1
+ 43392 13
+ 29728 8
+ 5 43461
= 43487 43488
* 17 9416
+ 43490 8
+ 43490 1
+ 5 43492
= 43491 43493
all 43494
spec 34 43392 4982
spec 43495 1 43496
spec 43489 5 43497
+ 43392 8
+ 29728 18
= 43500 43461
refl 43499
law 43502
subst 43501 8 13 34074 43503
+ 43396 1
+ 29728 25
= 43505 43506
+ 43490 5
+ 43508 1
= 43509 43491
all 43510
spec 23 43392 4982
spec 43511 5 43512
spec 43507 1 43513
subst 43485 43499 43486 43504 43514
subst 43485 43486 43394 43498 43515
= 43057 13
= 43056 1
* 5 43071
* 17 36363
= 43520 1
+ 5 43392
spec 19193 43392 19194
* 5 1379
+ 7697 43524
* 17 1758
+ 7698 43526
= 43527 1
+ 5 43524
+ 17 43526
= 43530 25
= 43526 1
* 64 17
spec 29738 17 29740
* 59 17
* 69 127
= 43536 1058
refl 43535
law 43538
subst 43537 59 64 10929 43539
= 1 43536
spec 84 17 29750
subst 43541 43535 43524 43542 43539
subst 43532 43535 43533 43540 43543
subst 43532 43533 43392 43534 43544
refl 43529
law 43546
subst 43531 43524 43392 43545 43547
+ 1 43526
= 43527 43549
refl 43525
law 43551
subst 43550 7697 5 7707 43552
subst 43528 43529 43522 43548 43553
spec 41346 1379 41347
subst 43521 43525 43522 43554 43555
subst 43521 43522 43393 43523 43556
= 43056 70
refl 579
law 43559
subst 43558 578 43071 43268 43560
subst 43518 43519 43393 43557 43561
refl 580
law 43563
subst 43517 579 43393 43562 43564
subst 43482 43483 43394 43516 43565
refl 581
law 43567
subst 43481 580 43394 43566 43568
subst 43391 43395 43064 43480 43569
refl 582
law 43571
subst 43390 581 43064 43570 43572
subst 43060 43372 43309 43389 43573
subst 43060 43309 43065 43371 43574
subst 43060 43065 584 43308 43575
gen 43576
gen 43577
gen 43578
mp 588 43055 43579
intro 43580
* 4902 5
* 39680 1
s 43583
= 43582 43584
imp 43585 89
all 43586
imp 43587 89
imp 43588 89
all 43589
imp 43590 89
= 58 255
imp 43592 89
all 43593
spec 40305 208 4982
spec 375 1 4982
mp 375 43595 43596
spec 31863 127 31864
+ 208 5
= 43599 17
spec 597 5 4982
+ 6 17
= 43602 1
+ 51 13
+ 183 5
= 1 43605
= 43605 1
+ 17843 5
= 43608 1
+ 51 18
= 43610 371
refl 10495
law 43612
subst 43611 8 13 34074 43613
+ 17843 1
= 43615 19116
spec 10497 5 10498
spec 43616 1 43617
subst 43609 10495 43604 43614 43618
= 43605 13
refl 7
law 43621
subst 43620 6 10493 19208 43622
subst 43607 10494 43604 43619 43623
subst 43606 7 43604 43624 43622
+ 371 5
spec 10496 5 11915
= 43602 42
refl 43599
law 43629
subst 43628 208 371 11624 43630
subst 43603 43626 43604 43627 43631
subst 43603 43604 7 43625 43632
subst 43603 7 17 4982 43633
mp 43600 43601 43634
intro 43635
mp 599 43598 43636
mp 11044 43637 4982
mp 2186 43597 43638
* 5001 5
s 42978
= 43640 43641
imp 43642 89
all 43643
imp 43644 89
imp 43645 89
all 43646
imp 43647 89
* 4902 1
* 4901 4901
* 4901 43650
s 43651
= 43649 43652
imp 43653 89
all 43654
= 371 4901
imp 43656 89
all 43657
imp 43658 89
spec 527 556 4982
spec 19952 255 19953
mp 19879 43661 19883
mp 7233 43662 4982
mp 43659 43660 43663
* 5074 5
s 42963
= 43665 43666
imp 43667 89
all 43668
imp 43669 89
imp 43670 89
all 43671
imp 43672 89
* 253 5000
* 11326 43674
+ 43675 5
* 5001 43676
= 43677 43641
imp 43678 89
all 43679
imp 43680 89
* 276 4901
* 18757 43682
+ 43683 1
spec 43671 43684 4982
* 4902 43684
* 39680 43683
s 43687
= 43686 43688
spec 43679 43683 4982
= 43677 1
* 4902 43683
+ 43692 43649
* 5001 43675
+ 43694 43640
= 43695 1
+ 43692 43652
* 5000 5000
* 5000 43698
s 43699
+ 43694 43700
= 43701 1
* 674 43683
s 43703
+ 43692 43704
* 3593 43675
s 43706
+ 43694 43707
= 43708 1
+ 4902 674
* 43710 43683
s 43711
+ 5001 3593
* 43713 43675
s 43714
* 1 43675
s 43716
= 43715 43717
= 1 39709
= 39709 1
+ 276 183
* 43721 673
s 43722
+ 253 276
* 43724 680
s 43725
= 43726 1
+ 4901 674
s 43728
= 1 43713
+ 5001 1
+ 5000 1
s 43732
= 43731 43733
spec 11 4901 4982
spec 43734 674 43735
refl 43710
law 43737
subst 43730 43710 43729 43736 43738
= 43726 208
* 43724 1
+ 264 281
= 43741 43742
+ 256 5
* 43744 1
+ 19557 59
= 43745 43746
all 43747
spec 80 276 4982
spec 43748 183 43749
spec 43743 673 43750
refl 43723
law 43752
subst 43740 43722 43728 43751 43753
subst 43727 43729 43710 43739 43754
s 27027
= 39709 43756
+ 276 17
s 43758
= 1 43724
addS 276 17
law 43761
refl 43721
law 43763
subst 43760 43721 43759 43762 43764
= 256 208
+ 253 127
= 1 43767
refl 43758
law 43769
subst 43768 43758 142 4982 43770
refl 253
law 43772
subst 43766 142 43758 43771 43773
subst 17058 43759 43721 43765 43774
refl 39680
law 43776
subst 43757 253 43721 43775 43777
subst 43720 43723 43710 43755 43778
subst 43719 39680 43710 43779 43777
refl 43712
law 43781
subst 43718 43710 39680 43780 43782
+ 43692 43703
s 43784
+ 43694 43706
s 43786
= 43787 208
= 1 43714
* 43713 1
* 5001 1
* 3593 1
+ 43791 43792
= 43790 43793
+ 5074 5
* 43795 1
* 5074 1
+ 43797 59
= 43796 43798
all 43799
spec 80 4902 4982
spec 43800 674 43801
spec 43794 43683 43802
refl 43711
law 43804
subst 43789 43711 43784 43803 43805
refl 43785
law 43807
subst 43788 43784 43711 43806 43808
addS 43692 43703
law 43810
subst 43709 43785 43712 43809 43811
subst 43709 43712 43688 43783 43812
+ 43694 208
= 43701 43814
= 1 43706
= 43706 1
* 183 18757
* 673 43682
* 43818 43819
* 680 43674
* 1 43821
= 43822 43699
* 276 11326
= 1 43824
= 43824 1
* 276 3837
* 253 11317
= 43828 264
refl 43827
law 43830
subst 43829 3837 673 4982 43831
+ 29728 1758
+ 1949 43833
+ 5 43834
= 1 43828
= 43828 1
+ 5 1949
* 19113 43838
* 17030 41840
= 43840 1
+ 43838 43833
+ 41840 1
+ 17 43119
= 43843 43844
spec 19139 1949 19140
spec 43845 43833 43846
* 51 43838
* 127 43838
+ 43848 43849
* 51 41840
* 142 41840
+ 43851 43852
= 43853 1
+ 43838 43849
+ 41840 43852
= 43856 43843
= 43852 1
+ 1758 29728
spec 36369 29728 36370
* 127 1949
+ 163 43861
* 142 2745
+ 161 43863
= 43864 1
+ 1758 43861
+ 2740 43863
= 43867 36367
= 43863 1
* 5 529
* 17 2217
= 43871 70
refl 43870
law 43873
subst 43872 529 2745 27366 43874
* 1758 17
spec 27557 17 27558
* 163 17
* 161 127
= 43879 1058
refl 43878
law 43881
subst 43880 163 1758 27490 43882
= 1 43879
spec 38048 17 38049
subst 43884 43878 43861 43885 43882
subst 43869 43878 43876 43883 43886
subst 43869 43876 43870 43877 43887
subst 43869 43870 29728 43875 43888
refl 43866
law 43890
subst 43868 43861 29728 43889 43891
+ 1 43863
= 43864 43893
refl 43862
law 43895
subst 43894 163 1758 27490 43896
subst 43865 43866 43859 43892 43897
* 142 25
+ 161 1428
= 43899 43900
* 255 8
+ 2092 1283
= 43902 43903
all 43904
spec 74 127 4982
spec 43905 5 43906
spec 43901 1949 43907
subst 43858 43862 43859 43898 43908
subst 43858 43859 43833 43860 43909
refl 43855
law 43911
subst 43857 43849 43833 43910 43912
+ 1 43852
= 43853 43914
= 43851 1
* 51 1949
+ 379 43917
+ 11575 42571
= 43919 1
+ 5 43917
+ 17 42571
= 43922 25
spec 56 1949 4982
refl 43921
law 43925
subst 43923 43917 1949 43924 43926
+ 1 42571
= 43919 43928
refl 43918
law 43930
subst 43929 379 5 35681 43931
subst 43920 43921 43838 43927 43932
spec 42591 1949 42592
subst 43916 43918 43838 43933 43934
refl 43850
law 43936
subst 43915 43848 43838 43935 43937
subst 43854 43855 43842 43913 43938
spec 36527 43838 36528
subst 43841 43850 43842 43939 43940
subst 43841 43842 43835 43847 43941
* 19113 3837
* 17030 11317
= 43944 36525
= 11317 1
* 17843 5
* 19113 17
= 43948 1
+ 379 69
+ 11575 529
= 43951 1
+ 5 69
+ 17 529
= 43954 25
refl 43953
law 43956
subst 43955 69 1949 30203 43957
= 43951 43420
refl 43950
law 43960
subst 43959 379 5 35681 43961
subst 43952 43953 43838 43958 43962
= 42664 42667
spec 10547 17 10548
spec 43964 5 43965
subst 43949 43950 43838 43963 43966
= 11317 1379
refl 3837
law 43969
subst 43968 183 17843 17873 43970
subst 43946 43947 43838 43967 43971
refl 43943
law 43973
subst 43945 3837 43838 43972 43974
* 1 11317
= 43828 43976
subst 43977 276 19113 36545 43831
subst 43837 43943 43839 43975 43978
subst 43837 43839 43835 43942 43979
subst 43836 43827 43835 43980 43831
* 17843 36504
+ 17 2740
* 19113 43983
= 43984 1
+ 1949 29728
+ 36504 43986
+ 2745 43490
+ 43983 43988
= 43989 1
+ 1758 43986
+ 5 43991
+ 2740 43988
+ 17 43993
= 43994 25
= 43993 1
+ 1949 43859
+ 2740 43490
+ 2745 43998
= 43999 43119
refl 43997
law 44001
subst 44000 43859 43833 43860 44002
+ 2740 43119
+ 2745 36367
= 44004 44005
+ 884 8
+ 884 1
+ 5 44008
= 44007 44009
all 44010
spec 34 1758 4982
spec 44011 1949 44012
spec 44006 29728 44013
subst 43996 43997 43834 44003 44014
refl 43992
law 44016
subst 43995 43991 43834 44015 44017
+ 43983 1
+ 17 36367
= 44019 44020
spec 19139 1758 19140
spec 44021 43986 44022
subst 43990 43992 43835 44018 44023
* 51 36504
* 17 36504
+ 44025 44026
* 51 43983
* 127 43983
+ 44028 44029
= 44030 1
+ 36504 44026
+ 43983 44029
= 44033 44019
= 44029 1
+ 69 43526
* 127 2740
+ 529 44037
= 44038 1
+ 1949 43526
+ 2745 44037
= 44041 43119
= 44037 1
* 1949 127
spec 33404 127 33405
* 529 142
= 44046 19220
refl 43536
law 44048
subst 44047 69 1949 30203 44049
= 1 44046
spec 33414 127 33415
subst 44051 43536 43526 44052 44049
subst 44043 43536 44044 44050 44053
subst 44043 44044 29728 44045 44054
refl 44040
law 44056
subst 44042 43526 29728 44055 44057
+ 1 44037
= 44038 44059
refl 44036
law 44061
subst 44060 69 1949 30203 44062
subst 44039 44040 43986 44058 44063
* 127 25
+ 529 450
= 44065 44066
spec 42044 5 42045
spec 44067 1758 44068
subst 44035 44036 43986 44064 44069
refl 44032
law 44071
subst 44034 44026 43986 44070 44072
+ 1 44029
= 44030 44074
= 44028 1
+ 379 43208
* 51 2740
+ 11575 44078
= 44079 1
+ 5 43208
+ 17 44078
= 44082 25
spec 56 1758 4982
refl 44081
law 44085
subst 44083 43208 1758 44084 44086
+ 1 44078
= 44079 44088
refl 44077
law 44090
subst 44089 379 5 35681 44091
subst 44080 44081 36504 44087 44092
spec 42591 1758 42592
subst 44076 44077 36504 44093 44094
refl 44027
law 44096
subst 44075 44025 36504 44095 44097
subst 44031 44032 43987 44073 44098
spec 43964 36504 43965
subst 43985 44027 43987 44099 44100
subst 43985 43987 43835 44024 44101
* 17843 18757
* 19113 11326
= 44104 42664
refl 44103
law 44106
subst 44105 18757 36504 36549 44107
* 1 11326
= 43824 44109
refl 43818
law 44111
subst 44110 183 17843 17873 44112
subst 43826 44103 43982 44108 44113
subst 43826 43982 43835 44102 44114
subst 43826 43835 43827 43981 44115
subst 43826 43827 4901 43832 44116
subst 43825 43818 4901 44117 44112
* 5000 1
= 44119 43699
= 1 43821
= 43821 1
* 673 276
* 44123 4901
* 680 253
* 44125 5000
* 1 5000
= 44126 44127
spec 27028 276 27029
refl 44124
law 44130
subst 44128 44123 4901 44129 44131
= 1 44126
* 44125 1
* 680 264
= 44134 44135
spec 27873 276 27874
spec 44136 4901 44137
subst 44133 44124 43819 44138 44131
subst 44122 44124 43650 44132 44139
refl 43819
law 44141
subst 44121 43819 43650 44140 44142
refl 43651
law 44144
subst 44120 43650 43819 44143 44145
subst 43823 4901 43818 44118 44146
* 11326 1
* 3593 44148
* 43824 2861
= 44149 44150
* 12595 59
* 261 2597
= 44152 44153
all 44154
* 10763 59
* 1031 70
= 44156 44157
all 44158
all 44159
spec 535 183 4982
spec 44160 673 44161
spec 44155 18757 44162
spec 44151 43682 44163
subst 43817 43820 43651 44147 44164
refl 43703
law 44166
subst 43816 43703 43651 44165 44167
refl 43697
law 44169
subst 43815 43651 43703 44168 44170
subst 43702 43705 43688 43813 44171
+ 43694 1
= 43695 44173
refl 43693
law 44175
subst 44174 43649 43652 4982 44176
subst 43696 43697 43688 44172 44177
+ 43675 1
* 5001 44179
+ 43694 43791
= 44180 44181
* 5074 8
+ 43665 43797
= 44183 44184
all 44185
spec 74 4902 4982
spec 44186 43683 44187
spec 44182 1 44188
subst 43691 43693 43688 44178 44189
mp 43689 43690 44190
intro 44191
mp 43681 43685 44192
intro 44193
mp 43673 4982 44194
intro 44195
gen 44196
mp 43655 43664 44197
intro 44198
dne 44199
mp 43648 4982 44200
intro 44201
gen 44202
mp 43594 43639 44203
intro 44204
dne 44205
mp 43591 4982 44206
intro 44207
gen 44208
mp 248 4982 44209
intro 44210
dne 44211
intro 44212
intro 44213
intro 44214
intro 44215
gen 44216
gen 44217
gen 44218
gen 44219
mp 577 43581 44220
intro 44221
* 2217 69
= 44223 1
* 127 83
* 127 69
* 142 44226
= 44227 1
* 127 29737
* 161 163
= 1 44230
spec 38048 70 38049
refl 531
law 44233
subst 44231 531 44229 44232 44234
= 44227 1428
= 44226 1
* 17 163
= 1 44238
= 44238 1
= 44238 70
refl 29737
law 44242
subst 44241 70 1379 19259 44243
subst 44240 43524 43392 43545 44244
subst 44239 29737 43392 44245 44243
* 17 64
= 43861 1
= 43870 59
refl 2957
law 44250
subst 44249 69 1949 30203 44251
* 1379 5
spec 30640 5 30641
* 70 5
= 43878 1379
refl 44255
law 44257
subst 44256 70 1379 19259 44258
= 1 43878
spec 27465 5 30649
subst 44260 44255 44247 44261 44258
subst 44248 44255 44253 44259 44262
subst 44248 44253 2957 44254 44263
subst 44248 2957 43392 44252 44264
= 44226 450
refl 83
law 44267
subst 44266 59 64 10929 44268
subst 44237 44247 43392 44265 44269
subst 44237 43392 29737 44246 44270
refl 44225
law 44272
subst 44236 83 29737 44271 44273
subst 44228 44229 531 44235 44274
spec 42509 59 42510
subst 44224 44225 531 44275 44276
gen 44277
gen 44278
gen 44279
gen 44280
mp 536 44222 44281
intro 44282
* 17 4658
s 44284
= 3956 44285
imp 44286 89
all 44287
imp 44288 89
s 59
* 6 44290
= 44291 522
spec 44287 44290 4982
s 64
* 208 44294
* 1 10745
s 44296
= 44295 44297
* 6 5
s 44299
* 11806 44300
= 44301 1
+ 10745 44296
+ 10745 44303
+ 10745 44304
+ 1 44305
+ 1 44306
+ 1 44307
+ 51 44308
+ 51 44309
* 208 11273
s 44311
* 6 4556
s 44313
= 1 44314
= 44314 1
+ 44309 51
+ 520 521
+ 520 44318
+ 520 44319
+ 5 44320
+ 5 44321
+ 5 44322
+ 51 44323
+ 44324 51
= 44325 1
+ 44308 51
+ 51 44327
+ 44323 51
+ 51 44329
= 44330 371
= 44329 1
+ 51 44307
+ 1 44333
spec 42621 44307 42623
+ 44307 51
+ 1 44336
+ 44322 51
+ 5 44338
= 44339 8
= 44338 1
+ 51 44306
+ 1 44342
spec 42621 44306 42623
+ 44306 51
+ 1 44345
+ 44321 51
+ 5 44347
= 44348 8
= 44347 1
+ 51 44305
+ 1 44351
spec 42621 44305 42623
+ 44305 51
+ 1 44354
+ 44320 51
+ 5 44356
= 44357 8
= 44356 1
+ 51 44304
+ 10745 44360
+ 520 371
= 44362 12023
spec 12014 51 12015
spec 44363 44304 44364
+ 44304 51
+ 10745 44366
+ 44319 51
+ 520 44368
= 44369 4562
= 44368 1
+ 51 44303
+ 10745 44372
spec 44363 44303 44364
+ 44303 51
+ 10745 44375
+ 44318 51
+ 520 44377
= 44378 4562
= 44377 1
+ 51 44296
+ 10745 44381
spec 44363 44296 44364
+ 44296 51
+ 10745 44384
+ 521 51
+ 520 44386
= 44387 4562
+ 521 1
+ 1 521
= 44389 44390
spec 15 44296 4982
spec 44391 51 44392
refl 44385
law 44394
subst 44388 44384 44381 44393 44395
+ 44318 1
+ 520 44389
= 44397 44398
+ 4658 5
+ 44400 1
= 44401 12011
all 44402
spec 23 10745 4982
spec 44403 44296 44404
spec 44399 51 44405
subst 44380 44385 44382 44396 44406
subst 44380 44382 44372 44383 44407
refl 44376
law 44409
subst 44379 44375 44372 44408 44410
+ 44319 1
+ 520 44397
= 44412 44413
spec 44403 44303 44404
spec 44414 51 44415
subst 44371 44376 44373 44411 44416
subst 44371 44373 44360 44374 44417
refl 44367
law 44419
subst 44370 44366 44360 44418 44420
+ 44320 1
+ 520 44412
= 44422 44423
spec 44403 44304 44404
spec 44424 51 44425
subst 44359 44367 44361 44421 44426
subst 44359 44361 44351 44365 44427
refl 44355
law 44429
subst 44358 44354 44351 44428 44430
+ 44321 1
+ 5 44422
= 44432 44433
spec 22 44305 41267
spec 44434 51 44435
subst 44350 44355 44352 44431 44436
subst 44350 44352 44342 44353 44437
refl 44346
law 44439
subst 44349 44345 44342 44438 44440
+ 44322 1
+ 5 44432
= 44442 44443
spec 22 44306 41267
spec 44444 51 44445
subst 44341 44346 44343 44441 44446
subst 44341 44343 44333 44344 44447
refl 44337
law 44449
subst 44340 44336 44333 44448 44450
+ 44323 1
+ 5 44442
= 44452 44453
spec 22 44307 41267
spec 44454 51 44455
subst 44332 44337 44334 44451 44456
subst 44332 44334 44309 44335 44457
refl 44328
law 44459
subst 44331 44327 44309 44458 44460
+ 44324 1
+ 51 44452
= 44462 44463
spec 10497 44308 10498
spec 44464 51 44465
subst 44326 44328 44310 44461 44466
s 44309
= 1 44325
+ 44309 0
s 44470
+ 44324 0
s 44472
= 44473 208
add0 44309
law 44475
refl 44471
law 44477
subst 44474 44470 44309 44476 44478
addS 44309 0
law 44480
subst 44326 44471 44468 44479 44481
refl 44317
law 44483
subst 44469 44317 44468 44482 44484
= 44314 208
= 44313 1
* 371 11909
+ 5 520
+ 5 44489
+ 51 44490
* 10493 44491
= 44492 1
+ 1 44304
+ 11909 44494
+ 5 44319
+ 44491 44496
= 44497 1
+ 11908 44494
+ 51 44499
+ 44490 44496
+ 51 44501
= 44502 371
= 44501 1
+ 11907 44494
+ 1 44505
+ 44489 44496
+ 5 44507
= 44508 8
= 44507 1
+ 10745 44494
+ 1 44511
+ 520 44496
+ 5 44513
= 44514 8
spec 12010 44304 12016
refl 44512
law 44517
subst 44515 44511 44306 44516 44518
+ 44489 1
= 44520 12009
spec 22 10745 41267
spec 44521 44494 44522
subst 44510 44512 44307 44519 44523
refl 44506
law 44525
subst 44509 44505 44307 44524 44526
+ 44490 1
+ 5 44520
= 44528 44529
spec 22 11907 41267
spec 44530 44494 44531
subst 44504 44506 44308 44527 44532
refl 44500
law 44534
subst 44503 44499 44308 44533 44535
+ 44491 1
+ 51 44528
= 44537 44538
spec 10497 11908 10498
spec 44539 44494 44540
subst 44498 44500 44309 44536 44541
* 51 11909
* 1 11909
+ 44543 44544
* 51 44491
* 5 44491
+ 44546 44547
= 44548 1
+ 11909 44544
+ 44491 44547
= 44551 44537
= 44547 1
* 1 11908
+ 52 44554
* 5 44490
+ 7697 44556
= 44557 1
+ 1 44554
+ 5 44556
= 44560 8
= 44556 1
* 1 11907
+ 10745 44563
* 5 44489
+ 520 44565
= 44566 4562
* 5 8
+ 520 59
= 44568 44569
spec 73 1 11938
spec 44570 10745 44571
refl 44564
law 44573
subst 44567 44563 44303 44572 44574
spec 44570 11907 44571
subst 44562 44564 44304 44575 44576
refl 44559
law 44578
subst 44561 44554 44304 44577 44579
+ 1 44556
= 44557 44581
refl 44555
law 44583
subst 44582 52 1 11931 44584
subst 44558 44559 44494 44580 44585
spec 11937 11908 11939
subst 44553 44555 44494 44586 44587
refl 44550
law 44589
subst 44552 44544 44494 44588 44590
+ 1 44547
= 44548 44592
= 44546 1
* 51 11908
+ 4546 44595
* 51 44490
+ 4546 44597
= 44598 1
+ 51 44595
+ 51 44597
= 44601 371
= 44597 1
* 51 11907
+ 55 44604
* 51 44489
+ 379 44606
= 44607 1
+ 1 44604
+ 5 44606
= 44610 8
= 44606 1
* 51 10745
+ 55 44613
* 51 520
+ 379 44615
= 44616 1
+ 1 44613
+ 5 44615
= 44619 8
spec 56 10745 4982
refl 44618
law 44622
subst 44620 44613 10745 44621 44623
+ 1 44615
= 44616 44625
refl 44614
law 44627
subst 44626 55 1 9415 44628
subst 44617 44618 11907 44624 44629
spec 10527 1 10528
spec 10526 10745 44631
subst 44612 44614 11907 44630 44632
refl 44609
law 44634
subst 44611 44604 11907 44633 44635
+ 1 44606
= 44607 44637
refl 44605
law 44639
subst 44638 55 1 9415 44640
subst 44608 44609 11908 44636 44641
spec 10526 11907 44631
subst 44603 44605 11908 44642 44643
refl 44600
law 44645
subst 44602 44595 11908 44644 44646
+ 1 44597
= 44598 44648
refl 44596
law 44650
subst 44649 4546 51 10511 44651
subst 44599 44600 11909 44647 44652
spec 10523 11908 10529
subst 44594 44596 11909 44653 44654
refl 44545
law 44656
subst 44593 44543 11909 44655 44657
subst 44549 44550 44495 44591 44658
spec 10546 11909 11968
subst 44493 44545 44495 44659 44660
subst 44493 44495 44309 44542 44661
* 371 11273
* 10493 4556
= 44664 10544
refl 44663
law 44666
subst 44665 11273 11909 11984 44667
* 1 4556
= 44313 44669
refl 44311
law 44671
subst 44670 208 371 11624 44672
subst 44487 44663 44488 44668 44673
subst 44487 44488 44309 44662 44674
refl 44312
law 44676
subst 44486 44311 44309 44675 44677
subst 44316 44468 44317 44485 44678
subst 44316 44317 44310 44467 44679
subst 44315 44312 44310 44680 44677
+ 51 11907
* 10491 44682
+ 51 10493
+ 51 44489
* 44684 44685
= 44686 1
+ 1 44494
+ 51 44688
+ 44682 44689
+ 5 44496
+ 51 44691
+ 44685 44692
= 44693 1
+ 11907 44689
+ 51 44695
+ 44489 44692
+ 51 44697
= 44698 371
= 44697 1
+ 10745 44689
+ 1 44701
+ 520 44692
+ 5 44703
= 44704 8
= 44703 1
+ 10745 44688
+ 51 44707
+ 520 44691
+ 51 44709
= 44710 371
= 44709 1
spec 12010 44494 12016
subst 44712 44512 44307 44519 44713
refl 44708
law 44715
subst 44711 44707 44307 44714 44716
spec 44363 44688 44364
subst 44706 44708 44333 44717 44718
refl 44702
law 44720
subst 44705 44701 44333 44719 44721
spec 44521 44689 44522
subst 44700 44702 44334 44722 44723
subst 44700 44334 44309 44335 44724
refl 44696
law 44726
subst 44699 44695 44309 44725 44727
+ 44685 1
+ 51 44520
= 44729 44730
spec 10497 11907 10498
spec 44731 44689 44732
subst 44694 44696 44310 44728 44733
* 51 44682
* 371 44682
+ 44735 44736
* 51 44685
* 10493 44685
+ 44738 44739
= 44740 1
+ 44682 44736
+ 44685 44739
= 44743 44729
= 44739 1
+ 1 44303
+ 44682 44746
+ 5 44318
+ 44685 44748
= 44749 1
+ 11907 44746
+ 51 44751
+ 44489 44748
+ 51 44753
= 44754 371
= 44753 1
+ 10745 44746
+ 1 44757
+ 520 44748
+ 5 44759
= 44760 8
spec 12010 44303 12016
refl 44758
law 44763
subst 44761 44757 44494 44762 44764
spec 44521 44746 44522
subst 44756 44758 44688 44765 44766
refl 44752
law 44768
subst 44755 44751 44688 44767 44769
spec 44731 44746 44732
subst 44750 44752 44689 44770 44771
* 1 44682
+ 44735 44773
* 5 44685
+ 44738 44775
= 44776 1
+ 44682 44773
+ 44685 44775
= 44779 44729
= 44775 1
+ 52 44563
+ 7697 44565
= 44783 1
+ 1 44563
+ 5 44565
= 44786 8
refl 44785
law 44788
subst 44787 44563 44303 44572 44789
+ 1 44565
= 44783 44791
refl 44782
law 44793
subst 44792 52 1 11931 44794
subst 44784 44785 44746 44790 44795
spec 11937 11907 11939
subst 44781 44782 44746 44796 44797
refl 44778
law 44799
subst 44780 44773 44746 44798 44800
+ 1 44775
= 44776 44802
= 44738 1
+ 4546 44604
+ 4546 44606
= 44806 1
+ 51 44604
+ 51 44606
= 44809 371
refl 44808
law 44811
subst 44810 44604 11907 44633 44812
= 44806 44637
refl 44805
law 44815
subst 44814 4546 51 10511 44816
subst 44807 44808 44682 44813 44817
spec 10523 11907 10529
subst 44804 44805 44682 44818 44819
refl 44774
law 44821
subst 44803 44735 44682 44820 44822
subst 44777 44778 44747 44801 44823
spec 10546 44682 11968
subst 44745 44774 44747 44824 44825
subst 44745 44747 44689 44772 44826
refl 44742
law 44828
subst 44744 44736 44689 44827 44829
+ 1 44739
= 44740 44831
refl 44737
law 44833
subst 44832 44735 44682 44820 44834
subst 44741 44742 44690 44830 44835
* 44684 1
+ 55 10544
= 44837 44838
spec 10547 371 10548
spec 44839 44682 44840
subst 44687 44737 44690 44836 44841
subst 44687 44690 44310 44734 44842
* 208 1
s 44844
* 10491 44845
* 44684 44300
= 44847 44837
= 44300 1
+ 11907 51
+ 44489 51
= 44851 1
+ 1 11986
spec 42621 10745 42623
+ 1 12031
+ 5 12033
= 44856 8
refl 44855
law 44858
subst 44857 12031 11986 12032 44859
spec 44521 51 44522
subst 44852 44855 44853 44860 44861
subst 44852 44853 44682 44854 44862
s 11907
= 1 44851
+ 11907 0
s 44866
+ 44489 0
s 44868
= 44869 208
add0 11907
law 44871
refl 44867
law 44873
subst 44870 44866 11907 44872 44874
addS 11907 0
law 44876
subst 44852 44867 44864 44875 44877
refl 44850
law 44879
subst 44865 44850 44864 44878 44880
= 44300 208
= 44299 1
* 371 1
* 10493 5
= 44885 1
+ 55 10745
+ 379 520
= 44888 11929
refl 44887
law 44890
subst 44889 55 1 9415 44891
spec 10546 1 11968
subst 44886 44887 11907 44892 44893
= 44299 64
refl 44844
law 44896
subst 44895 208 371 11624 44897
subst 44883 44884 11907 44894 44898
refl 44845
law 44900
subst 44882 44844 11907 44899 44901
subst 44849 44864 44850 44881 44902
subst 44849 44850 44682 44863 44903
refl 44846
law 44905
subst 44848 44845 44682 44904 44906
* 1 44300
= 44301 44908
s 208
= 11806 1
+ 371 51
+ 10493 51
= 44913 1
+ 51 10581
+ 51 11600
= 44916 371
refl 44915
law 44918
subst 44917 10581 371 11599 44919
spec 10496 51 11915
subst 44914 44915 10491 44920 44921
s 371
= 1 44913
+ 371 0
s 44925
+ 10493 0
s 44927
= 44928 208
add0 371
law 44930
refl 44926
law 44932
subst 44929 44925 371 44931 44933
addS 371 0
law 44935
subst 44914 44926 44923 44934 44936
refl 44912
law 44938
subst 44924 44912 44923 44937 44939
= 11806 208
refl 44910
law 44942
subst 44941 208 371 11624 44943
subst 44911 44923 44912 44940 44944
subst 44911 44912 10491 44922 44945
* 44910 44845
refl 44947
law 44948
subst 44909 44910 10491 44946 44949
subst 44302 44846 44683 44907 44950
subst 44302 44683 44310 44843 44951
subst 44302 44310 44312 44681 44952
subst 44298 208 5 34528 44953
mp 44292 44293 44954
intro 44955
mp 44289 4982 44956
intro 44957
gen 44958
mp 211 34521 44959
intro 44960
dne 44961
intro 44962
gen 44963
mp 528 44283 44964
intro 44965
mp 207 34640 32799
intro 44967
gen 44968
mp 519 44966 44969
intro 44970
imp 331 89
all 44972
+ 631 5
= 44974 17
imp 44975 89
all 44976
imp 44977 89
imp 44978 89
imp 355 44979
imp 44980 89
imp 44981 89
all 44982
imp 44983 89
* 208 5
spec 505 44985 4982
spec 44984 17 44986
imp 363 89
all 44988
imp 44989 89
spec 44988 1 4982
= 44974 255
imp 44992 89
all 44993
imp 44994 89
imp 44995 89
imp 355 44996
imp 44997 89
imp 44998 363
* 557 1
+ 45000 5
= 45001 673
imp 45002 89
all 45003
imp 45004 89
imp 45005 89
imp 20682 45006
imp 45007 89
imp 45008 20691
all 45009
= 324 680
imp 45011 89
all 45012
imp 45013 89
imp 45014 89
imp 313 45015
imp 45016 89
= 680 315
imp 45018 89
all 45019
imp 45020 89
imp 45021 89
imp 313 45022
imp 45023 89
imp 45017 45024
all 45025
all 45026
spec 510 127 4982
spec 45027 17 45028
spec 45010 5 45029
spec 44999 1 45030
mp 331 45031 4982
mp 322 44991 45032
intro 45033
mp 44990 4982 45034
intro 45035
gen 45036
mp 44973 44987 45037
intro 45038
dne 45039
gen 45040
gen 45041
gen 45042
mp 517 44971 45043
intro 45044
mp 313 4982 4982
intro 45046
intro 45047
mp 330 4982 45048
intro 45049
dne 45050
mp 313 4982 45051
mp 328 4982 4982
intro 45053
intro 45054
mp 330 4982 45055
intro 45056
dne 45057
spec 346 1 4982
+ 40810 17
= 45060 42
= 631 343
spec 66 309 4982
spec 45062 1 45063
refl 324
law 45065
subst 45061 323 314 45064 45066
= 1 45060
subst 45068 324 142 4982 45066
subst 15386 324 315 45067 45069
mp 316 45059 45070
intro 45071
mp 348 4982 45072
intro 45073
gen 45074
mp 327 45058 45075
intro 45076
dne 45077
mp 319 45052 45078
intro 45079
intro 45080
gen 45081
gen 45082
gen 45083
gen 45084
mp 511 45045 45085
intro 45086
= 294 183
imp 45088 89
all 45089
imp 45090 89
imp 45091 89
imp 293 45092
imp 45093 89
imp 45094 89
all 45095
imp 45096 89
imp 504 45097
all 45098
= 34529 0
imp 45100 89
all 45101
imp 45102 89
imp 45103 89
imp 9478 45104
imp 45105 89
imp 45106 89
all 45107
imp 45108 89
ind 504
+ 58 0
= 45111 0
imp 45112 89
all 45113
imp 45114 89
imp 45115 89
imp 375 45116
imp 45117 89
spec 45107 0 4982
mp 375 4982 43596
* 208 0
+ 45121 0
= 45122 0
spec 45113 0 4982
* 6 0
+ 45125 0
= 45126 1
mul0 208
law 45128
add0 45121
law 45130
subst 45127 45121 0 45129 45131
mp 45123 45124 45132
intro 45133
mp 45115 45120 45134
intro 45135
mp 45118 45119 45136
intro 45137
mp 45109 45110 45138
+ 264 5
= 45140 276
imp 45141 89
all 45142
imp 45143 89
imp 45144 89
imp 31855 45145
imp 45146 89
imp 45147 89
all 45148
imp 45149 89
mp 498 4982 4982
intro 45151
intro 45152
mp 500 4982 45153
intro 45154
dne 45155
+ 19557 5
= 45157 253
imp 45158 89
all 45159
imp 45160 89
imp 45161 89
imp 34555 45162
imp 45163 89
imp 45164 89
all 45165
imp 45166 89
= 6 276
imp 45168 89
= 11740 253
imp 45170 89
all 45171
imp 45172 89
+ 264 183
= 45174 276
imp 45175 89
all 45176
imp 45177 89
imp 45178 89
imp 45173 45179
imp 45180 89
spec 45165 6 4982
imp 19192 89
imp 45183 11836
imp 9498 45184
spec 225 6 4982
spec 45185 276 45186
mp 40216 45187 4982
mp 45169 45188 4982
mp 45173 4982 45189
+ 281 6
= 45191 183
spec 45176 1 4982
+ 261 183
= 45194 1
s 294
+ 261 17
s 45197
= 45198 208
refl 45196
law 45200
subst 45199 294 17 4982 45201
addS 281 5
law 45203
subst 45195 45196 183 45202 45204
mp 45192 45193 45205
intro 45206
mp 45178 45190 45207
intro 45208
mp 45181 45182 45209
intro 45210
mp 45167 4982 45211
intro 45212
+ 264 0
= 45214 276
imp 45215 89
all 45216
imp 45217 89
imp 45218 89
imp 19946 45219
imp 45220 89
spec 45165 0 4982
spec 375 127 4982
mp 19946 4982 45223
* 276 208
+ 45225 0
= 45226 183
spec 45216 208 4982
* 253 6
+ 45229 0
= 45230 1
+ 281 276
+ 261 253
= 45233 1
+ 64 1
+ 64 183
= 45235 45236
= 1 183
refl 6
law 45239
subst 45238 6 276 4982 45240
refl 276
law 45242
subst 12633 276 6 45241 45243
+ 58 6
refl 45245
law 45246
subst 45237 6 276 45244 45247
subst 45234 45191 183 45205 45248
mulS 276 1
law 45250
add0 45225
law 45252
subst 45231 45225 45232 45251 45253
subst 45231 45232 183 45249 45254
mp 45227 45228 45255
intro 45256
mp 45218 45224 45257
intro 45258
mp 45221 45222 45259
intro 45260
mp 45167 4982 45261
intro 45262
mp 45169 45213 45263
intro 45264
dne 45265
mp 45167 4982 45266
intro 45267
gen 45268
mp 497 45156 45269
intro 45270
dne 45271
intro 45272
mp 293 4982 4982
intro 45274
intro 45275
mp 500 4982 45276
intro 45277
dne 45278
mp 293 45273 45279
mp 45150 4982 45280
intro 45281
gen 45282
mp 503 4982 45283
intro 45284
dne 45285
intro 45286
gen 45287
mp 45099 45139 45288
gen 45289
mp 506 45087 45290
intro 45291
imp 1906 480
imp 441 45293
all 45294
imp 45295 484
imp 45296 89
imp 45297 89
imp 441 45298
imp 45299 89
imp 45300 89
all 45301
imp 45302 89
imp 492 45303
all 45304
imp 1948 480
imp 441 45306
all 45307
imp 45308 215
imp 45309 89
imp 45310 89
imp 441 45311
imp 45312 89
imp 45313 89
all 45314
imp 45315 89
ind 492
= 59 183
imp 45318 89
all 45319
imp 45320 89
imp 1948 45321
imp 441 45322
all 45323
imp 117 89
imp 45324 45325
imp 45326 89
imp 45327 89
imp 375 45328
imp 45329 89
spec 45314 208 4982
mp 441 7811 4982
mp 1948 45332 4982
mp 1945 7805 45333
intro 45334
dne 45335
intro 45336
intro 45337
gen 45338
mp 45324 4982 45339
mp 117 45340 40710
intro 45341
mp 45327 45120 45342
intro 45343
mp 45330 45331 45344
intro 45345
mp 45316 45317 45346
imp 34917 480
imp 441 45348
all 45349
imp 45350 11081
imp 45351 89
imp 45352 89
imp 441 45353
imp 45354 89
imp 45355 89
all 45356
imp 45357 89
* 5 183
= 371 45359
imp 45360 89
all 45361
imp 45362 89
* 17 276
= 59 45364
imp 45365 89
all 45366
imp 45367 89
imp 1906 45368
imp 441 45369
all 45370
= 128 45359
imp 45372 89
all 45373
imp 45374 89
imp 45375 89
imp 45371 45376
imp 45377 89
imp 45378 89
imp 45363 45379
imp 45380 89
spec 45356 11978 4982
spec 447 6 35541
mp 441 45383 4982
mp 1902 45384 34950
mp 45363 4982 45385
imp 45238 89
spec 30214 183 30216
imp 544 592
imp 441 45389
spec 45390 1 4982
mp 441 45391 4982
spec 463 17 31856
spec 224 183 11386
mp 1906 45394 4982
mp 45387 45395 4982
mp 293 45393 45396
mp 476 45392 45397
mp 480 45388 45398
mp 45368 4982 45399
intro 45400
= 64 45359
spec 45366 5 4982
= 1379 45364
subst 3823 1 183 4982 5798
* 1 276
= 281 45406
spec 66 183 4982
spec 45407 5 45408
subst 45404 183 1 45405 45409
mp 45402 45403 45410
intro 45411
mp 45368 4982 45412
intro 45413
mp 45387 45401 45414
intro 45415
dne 45416
intro 45417
intro 45418
gen 45419
mp 45371 4982 45420
= 8 45359
imp 45422 89
all 45423
imp 45424 89
spec 12998 1 12999
spec 23577 11978 45426
mp 136 45427 4982
spec 471 1 4982
spec 470 6 45429
mp 1902 45430 34950
mp 45425 45428 45431
mp 45375 45421 45432
intro 45433
mp 45378 45386 45434
intro 45435
mp 45381 45382 45436
intro 45437
intro 45438
mp 136 4982 4982
intro 45440
intro 45441
mp 485 4982 45442
intro 45443
dne 45444
mp 136 45439 45445
intro 45446
mp 483 4982 4982
intro 45448
intro 45449
mp 485 4982 45450
intro 45451
dne 45452
mp 483 45447 45453
intro 45454
mp 486 4982 4982
intro 45456
intro 45457
mp 488 4982 45458
intro 45459
dne 45460
mp 486 45455 45461
intro 45462
mp 488 4982 40182
intro 45464
dne 45465
mp 441 45463 45466
intro 45467
mp 489 45468 4982
mp 45358 4982 45469
intro 45470
gen 45471
mp 491 4982 45472
intro 45473
dne 45474
intro 45475
gen 45476
mp 45305 45347 45477
gen 45478
mp 494 45292 45479
intro 45480
+ 7698 1
= 45482 69
imp 45483 89
all 45484
imp 45485 89
= 25 7698
imp 45487 89
all 45488
imp 45489 89
= 128 42032
imp 45491 89
all 45492
imp 45493 89
+ 42032 1
= 45495 5
imp 45496 89
all 45497
imp 45498 89
imp 45499 136
imp 45494 45500
spec 23578 7697 23579
spec 45501 59 45502
= 5 7697
spec 5573 7697 5574
mp 45504 45505 7708
mp 45490 45503 45506
= 45495 163
imp 45508 89
all 45509
imp 45510 89
imp 441 45511
imp 11149 45512
= 162 2124
imp 45514 89
all 45515
imp 45516 89
imp 123 45517
imp 11153 45518
all 45519
spec 11075 5 11076
spec 45520 51 45521
spec 45513 1 45522
mp 11040 45523 11087
mp 441 45524 4982
mp 45486 45507 45525
intro 45526
gen 45527
gen 45528
mp 472 45481 45529
intro 45530
+ 17850 1
= 45532 11600
imp 45533 89
all 45534
imp 45535 89
= 19314 18
imp 45537 89
all 45538
imp 45539 89
imp 45540 1329
all 45541
spec 181 5 4982
spec 45542 1 45543
spec 179 51 45544
= 184 11600
imp 45546 89
all 45547
imp 45548 89
= 45532 183
imp 45550 89
all 45551
imp 45552 89
+ 17855 1
= 45554 276
imp 45555 89
all 45556
imp 45557 89
= 45554 5
imp 45559 89
all 45560
imp 45561 89
imp 9498 45562
imp 45558 45563
+ 17059 1
= 45565 17
imp 45566 89
all 45567
imp 45568 89
= 45565 5
imp 45570 89
all 45571
imp 45572 89
imp 123 45573
imp 45569 45574
all 45575
spec 140 11600 4982
spec 45576 6 45577
spec 45564 10581 45578
= 11600 6
imp 19197 45562
spec 125 11600 4982
spec 45581 6 45582
subst 45238 6 10493 19208 45240
subst 19197 10493 6 45584 19195
mp 45580 45583 45585
mp 45553 45579 45586
= 7 11600
imp 45588 89
all 45589
imp 45590 89
spec 10873 10581 10878
mp 188 45592 4982
= 208 10581
spec 11593 10581 11594
subst 11601 10581 371 11599 11615
subst 11592 371 10581 45596 11624
mp 45594 45595 45597
mp 45591 45593 45598
mp 45549 45587 45599
mp 45536 45545 45600
intro 45601
gen 45602
gen 45603
mp 465 45531 45604
intro 45605
= 1428 529
imp 45607 89
all 45608
imp 45609 89
* 127 64
= 45611 69
spec 45608 64 4982
* 142 1949
= 45614 1
* 450 5
* 2124 17
= 45617 1379
refl 45616
law 45619
subst 45618 450 17 4982 45620
= 1 45617
spec 27775 5 29782
subst 45622 45616 45611 45623 45620
subst 45615 45616 69 45621 45624
mp 45612 45613 45625
intro 45626
mp 45610 4982 45627
intro 45628
gen 45629
mp 453 4982 45630
intro 45631
dne 45632
intro 45633
gen 45634
gen 45635
gen 45636
mp 462 45606 45637
intro 45638
+ 4546 1
= 45640 69
imp 45641 89
all 45642
imp 45643 89
= 45640 5
imp 45645 89
all 45646
imp 45647 89
imp 45648 441
imp 4550 45649
spec 7808 4546 7809
spec 45650 59 45651
= 51 4546
imp 9515 441
spec 125 51 4982
spec 45654 4546 45655
mp 45653 45656 12086
mp 4550 45652 45657
= 45640 163
imp 45659 89
all 45660
imp 45661 89
imp 441 45662
imp 654 45663
= 40900 2124
imp 45665 89
all 45666
imp 45667 89
imp 123 45668
imp 540 45669
all 45670
spec 40915 5 40916
spec 45671 51 45672
spec 45664 1 45673
mp 437 45674 4982
mp 441 45675 4982
mp 45644 45658 45676
intro 45677
intro 45678
gen 45679
gen 45680
mp 449 45639 45681
intro 45682
s 1799
+ 45684 1
= 45685 403
imp 45686 89
all 45687
imp 45688 89
+ 408 1799
= 51 45690
imp 45691 89
all 45692
imp 45693 89
imp 45694 89
imp 45689 45695
imp 45696 89
imp 21495 45697
imp 397 45698
all 45699
all 45700
imp 45701 21507
imp 45702 89
imp 45703 89
imp 21488 45704
imp 45705 89
imp 45706 89
all 45707
imp 45708 89
spec 430 51 4982
+ 36378 1
= 45711 21547
imp 45712 89
all 45713
imp 45714 89
+ 21552 1758
= 51 45716
imp 45717 89
all 45718
imp 45719 89
imp 45720 89
imp 45715 45721
imp 45722 89
imp 21545 45723
imp 397 45724
all 45725
all 45726
imp 45727 21565
imp 45728 89
imp 45729 89
imp 21530 45730
imp 45731 89
spec 45707 51 4982
mp 45727 4982 21629
mp 21530 45734 21611
intro 45735
mp 45729 21612 45736
intro 45737
mp 45732 45733 45738
intro 45739
mp 45709 45710 45740
intro 45741
gen 45742
mp 433 45683 45743
intro 45744
gen 32820
mp 376 45745 45746
intro 45747
+ 631 17
= 45749 255
imp 45750 89
all 45751
imp 45752 89
imp 45753 89
imp 342 45754
imp 45755 89
+ 40940 127
= 45757 673
imp 45758 89
all 45759
imp 45760 89
imp 45761 89
imp 3752 45762
imp 45763 89
+ 40940 5
= 45765 673
imp 45766 89
all 45767
imp 45768 89
imp 45769 89
imp 12097 45770
imp 45771 89
imp 45772 2232
imp 45764 45773
+ 40952 17
= 45775 680
imp 45776 89
all 45777
imp 45778 89
imp 45779 89
imp 5177 45780
imp 45781 89
= 7 5173
imp 45783 89
all 45784
imp 45785 89
+ 40952 5
= 45787 680
imp 45788 89
all 45789
imp 45790 89
imp 45791 89
imp 45786 45792
imp 45793 89
imp 45794 119
imp 45782 45795
all 45796
= 282 777
imp 45798 89
all 45799
imp 45800 89
imp 45801 89
imp 280 45802
imp 45803 89
= 294 777
imp 45805 89
all 45806
imp 45807 89
imp 45808 89
imp 293 45809
imp 45810 89
imp 45811 119
imp 45804 45812
all 45813
all 45814
spec 306 142 4982
spec 45815 308 45816
spec 45797 5 45817
spec 45774 1 45818
imp 12105 45772
+ 40974 5
= 45821 680
imp 45822 89
all 45823
imp 45824 89
imp 45825 89
imp 679 45826
imp 45827 89
imp 689 45828
all 45829
= 777 315
imp 45831 89
all 45832
imp 45833 89
imp 45834 89
imp 313 45835
imp 45836 89
= 324 777
imp 45838 89
all 45839
imp 45840 89
imp 45841 89
imp 313 45842
imp 45843 89
imp 45837 45844
all 45845
all 45846
spec 335 142 4982
spec 45847 127 45848
spec 45830 17 45849
spec 45820 5 45850
mp 351 45851 4982
mp 45756 45819 45852
spec 45820 1 45850
mp 363 45854 4982
mp 44998 45853 45855
intro 45856
intro 45857
gen 45858
gen 45859
gen 45860
gen 45861
gen 45862
mp 370 45748 45863
intro 45864
mp 321 4982 45048
intro 45866
dne 45867
mp 313 4982 45868
spec 45751 1 4982
= 45060 1
subst 45871 315 142 40740 45067
mp 325 45870 45872
intro 45873
mp 45753 4982 45874
intro 45875
gen 45876
mp 318 40733 45877
intro 45878
dne 45879
mp 328 45869 45880
intro 45881
intro 45882
gen 45883
gen 45884
gen 45885
gen 45886
mp 336 45865 45887
intro 45888
imp 266 89
all 45890
= 262 45197
= 19128 17851
imp 45893 28402
spec 32648 17 32649
spec 45894 261 45895
+ 10763 142
= 45897 1
+ 19557 127
+ 10763 127
= 45899 45900
= 752 256
imp 45902 89
all 45903
imp 45904 89
= 254 876
imp 45906 89
all 45907
imp 45908 89
+ 1031 127
= 45910 673
+ 19557 142
= 45912 673
imp 45913 219
imp 45911 45914
imp 45909 45915
= 3396 1296
imp 45917 89
all 45918
imp 45919 89
+ 1184 142
= 45921 680
+ 19807 255
= 45923 680
imp 45924 219
imp 45922 45925
imp 45920 45926
all 45927
= 5976 3234
imp 45929 89
all 45930
imp 45931 89
+ 1297 255
= 45933 777
+ 19827 17
= 45935 777
imp 45936 219
imp 45934 45937
imp 45932 45938
all 45939
all 45940
= 254 4432
imp 45942 89
all 45943
imp 45944 89
+ 3235 127
= 45946 810
+ 22540 17
= 45948 810
imp 45949 219
imp 45947 45950
imp 45945 45951
all 45952
all 45953
all 45954
all 32579
spec 274 255 4982
spec 45956 142 45957
spec 45955 17 45958
spec 45941 127 45959
spec 45928 1 45960
spec 45916 5 45961
mp 45905 45962 4982
mp 266 45963 4982
mp 263 45964 4982
mp 123 15756 45965
= 3396 876
imp 45967 89
all 45968
imp 45969 89
= 45897 673
= 45899 673
imp 45972 476
imp 45971 45973
imp 45970 45974
= 5976 1296
imp 45976 89
all 45977
imp 45978 89
+ 1184 255
= 45980 680
+ 19807 142
= 45982 680
imp 45983 219
imp 45981 45984
imp 45979 45985
all 45986
= 6088 3234
imp 45988 89
all 45989
imp 45990 89
+ 1297 673
= 45992 777
imp 45993 45937
imp 45991 45994
all 45995
all 45996
spec 45955 127 45958
spec 45997 17 45998
spec 45987 5 45999
spec 45975 1 46000
mp 260 46001 4982
mp 263 46002 4982
mp 266 46003 4982
mp 219 45966 46004
subst 2025 5 1 46005 6752
subst 3823 1 5 46006 5798
refl 45197
law 46008
subst 45901 5 1 46007 46009
= 1 45910
refl 265
law 46012
subst 46011 265 255 4982 46013
subst 16445 265 45197 46010 46014
subst 45898 255 45197 46015 4982
mp 45892 45896 46016
mp 19569 4982 46017
intro 46018
gen 46019
mp 45891 4982 46020
intro 46021
dne 46022
mp 37 4982 46023
intro 46024
gen 46025
mp 285 4982 46026
intro 46027
dne 46028
intro 46029
mp 298 4982 4982
intro 46031
intro 46032
mp 300 4982 46033
intro 46034
dne 46035
mp 298 46030 46036
intro 46037
mp 300 4982 45276
intro 46039
dne 46040
mp 293 46038 46041
intro 46042
mp 301 46043 4982
intro 46044
mp 286 4982 4982
intro 46046
intro 46047
mp 288 4982 46048
intro 46049
dne 46050
mp 286 46045 46051
intro 46052
intro 34571
intro 46054
mp 288 4982 46055
intro 46056
dne 46057
mp 280 46053 46058
intro 46059
mp 289 46060 4982
intro 46061
intro 46062
gen 46063
gen 46064
gen 46065
gen 46066
mp 307 45889 46067
intro 46068
s 45897
+ 46070 1
= 46071 45897
imp 46072 89
all 46073
imp 46074 89
spec 196 262 4982
+ 45910 1
= 46077 45897
imp 46078 89
all 46079
imp 46080 89
= 46071 45910
imp 46082 89
all 46083
imp 46084 89
+ 20338 255
s 46086
+ 46087 1
+ 10776 142
= 46088 46089
imp 46090 89
all 46091
imp 46092 89
+ 46089 1
= 46094 5
imp 46095 89
all 46096
imp 46097 89
= 46088 5
imp 46099 89
all 46100
imp 46101 89
imp 46098 46102
imp 46093 46103
* 1296 142
+ 46105 673
s 46106
+ 46107 1
= 46108 17
imp 46109 89
all 46110
imp 46111 89
= 46108 5
imp 46113 89
all 46114
imp 46115 89
imp 123 46116
imp 46112 46117
all 46118
s 262
spec 140 46120 4982
spec 46119 265 46121
spec 46104 262 46122
+ 10763 256
+ 46124 1
= 46125 45910
imp 46126 89
all 46127
imp 46128 89
= 46071 46124
imp 46130 89
all 46131
imp 46132 89
+ 20338 876
= 46088 46134
imp 46135 89
all 46136
imp 46137 89
+ 46134 1
= 46139 5
imp 46140 89
all 46141
imp 46142 89
imp 46143 46102
imp 46138 46144
spec 46119 45233 46121
spec 46145 265 46146
+ 10763 253
+ 46148 1
= 46149 46124
imp 46150 89
all 46151
imp 46152 89
= 46071 46148
imp 46154 89
all 46155
imp 46156 89
+ 20338 256
= 46088 46158
imp 46159 89
all 46160
imp 46161 89
+ 46158 1
= 46163 5
imp 46164 89
all 46165
imp 46166 89
imp 46167 46102
imp 46162 46168
+ 261 276
spec 46119 46170 46121
spec 46169 45233 46171
= 46120 46170
= 46070 1
imp 46174 46102
spec 125 46120 4982
spec 46175 46170 46176
= 1 46148
addS 261 127
law 46179
refl 46170
law 46181
subst 46178 46170 46120 46180 46182
mp 46173 46177 46183
mp 46157 46172 46184
= 10764 10763
imp 46186 89
all 46187
imp 46188 89
+ 20338 1
= 46190 20338
imp 46191 89
all 46192
imp 46193 89
+ 20338 5
= 46163 46195
imp 46196 89
all 46197
imp 46198 89
imp 10699 46199
imp 46194 46200
+ 46105 1
= 46202 46105
imp 46203 89
all 46204
imp 46205 89
+ 46105 17
+ 46207 1
+ 46105 5
= 46208 46209
imp 46210 89
all 46211
imp 46212 89
imp 123 46213
imp 46206 46214
all 46215
+ 21324 1
= 46217 127
imp 46218 89
all 46219
imp 46220 89
+ 21324 17
+ 46222 1
= 46223 150
imp 46224 89
all 46225
imp 46226 89
imp 123 46227
imp 46221 46228
all 46229
all 46230
spec 159 261 4982
spec 46231 261 46232
spec 46216 276 46233
spec 46201 253 46234
spec 107 261 4982
mp 46189 46235 46236
mp 260 46237 4982
mp 46153 46185 46238
mp 46133 46147 46239
+ 1031 1
= 46241 45910
imp 46242 89
all 46243
imp 46244 89
= 46125 1031
imp 46246 89
all 46247
imp 46248 89
= 46139 10776
imp 46250 89
all 46251
imp 46252 89
= 10777 5
imp 46254 89
all 46255
imp 46256 89
imp 46257 46143
imp 46253 46258
+ 46105 1296
+ 46260 1
= 46261 17
imp 46262 89
all 46263
imp 46264 89
= 46261 5
imp 46266 89
all 46267
imp 46268 89
imp 123 46269
imp 46265 46270
all 46271
spec 140 45233 4982
spec 46272 264 46273
spec 46259 265 46274
* 256 183
+ 46276 1
= 46277 1031
imp 46278 89
all 46279
imp 46280 89
= 46125 46276
imp 46282 89
all 46283
imp 46284 89
* 876 276
= 46139 46286
imp 46287 89
all 46288
imp 46289 89
+ 46286 1
= 46291 5
imp 46292 89
all 46293
imp 46294 89
imp 46295 46143
imp 46290 46296
spec 46272 45229 46273
spec 46297 264 46298
= 45233 45229
= 46124 1
imp 46301 46143
spec 125 45233 4982
spec 46302 45229 46303
= 1 46276
mulS 253 5
law 46306
refl 45229
law 46308
subst 46305 45229 45233 46307 46309
mp 46300 46304 46310
mp 46285 46299 46311
= 46291 1184
imp 46313 89
all 46314
imp 46315 89
imp 9498 46316
imp 20337 46317
= 6088 1296
imp 46319 89
all 46320
imp 46321 89
= 36577 1297
imp 46323 89
all 46324
imp 46325 89
imp 123 46326
imp 46322 46327
all 46328
= 5819 127
imp 46330 89
all 46331
imp 46332 89
* 3234 17
+ 46334 1
= 46335 163
imp 46336 89
all 46337
imp 46338 89
imp 123 46339
imp 46333 46340
all 46341
all 46342
spec 172 253 4982
spec 46343 253 46344
spec 46329 6 46345
spec 46318 1 46346
mp 20333 46347 20372
mp 201 46348 4982
mp 46281 46312 46349
mp 46249 46275 46350
= 265 265
spec 46243 17 4982
mp 46352 46353 46013
intro 46354
mp 46245 46351 46355
mp 46129 46240 46356
mp 46085 46123 46357
= 265 262
= 45910 1
imp 46360 46098
spec 125 265 4982
spec 46361 262 46362
= 1 45897
refl 262
law 46365
subst 46364 262 255 4982 46366
subst 46360 255 262 46367 4982
mp 46359 46363 46368
mp 46081 46358 46369
mp 46075 46076 46370
intro 46371
mp 201 46372 35624
intro 46373
dne 46374
intro 46375
intro 46376
intro 46377
gen 46378
gen 46379
gen 46380
gen 46381
gen 46382
gen 46383
mp 275 46069 46384
intro 46385
mp 219 11387 34325
subst 3823 1 5 4982 5798
mp 119 5575 46388
mp 123 4982 46389
intro 46390
mp 4629 46387 46391
intro 46392
gen 46393
gen 46394
mp 252 46386 46395
intro 46396
= 236 235
= 235 27343
imp 46399 31887
imp 11044 46400
= 27343 236
imp 46402 1610
imp 1329 46403
all 46404
spec 241 5 4982
spec 46405 17 46406
spec 46401 1 46407
mp 555 46408 11085
* 127 6
= 1 46410
refl 235
law 46412
subst 46411 235 236 4982 46413
mp 46398 46409 46414
subst 2025 5 17 46415 6752
mp 37 4982 46416
intro 46417
= 27343 235
imp 46419 19569
imp 147 46420
= 27724 236
imp 46422 30741
imp 12995 46423
all 46424
spec 241 17 4982
spec 46425 5 46426
spec 46421 1 46427
mp 132 46428 4982
mp 237 46429 4982
mp 37 4982 46430
intro 46431
mp 11080 46418 46432
intro 46433
dne 46434
intro 46435
gen 46436
gen 46437
gen 46438
mp 245 46397 46439
intro 46440
= 11978 0
= 142 143
= 1 17066
refl 17859
law 46445
subst 46444 17859 127 32196 46446
subst 46443 0 1 9644 46447
subst 8034 128 17 4982 46448
intro 46449
= 45235 0
= 28089 0
imp 46452 206
spec 233 64 4982
spec 46453 1 46454
+ 1949 5
= 46456 1
= 1 45359
mulS 1 5
law 46459
refl 11978
law 46461
subst 46458 11978 45235 46460 46462
subst 46457 11978 0 4982 46463
mp 46451 46455 46464
mp 206 46450 46465
intro 46466
+ 46410 11978
+ 46410 0
= 46468 46469
+ 1 45359
= 46471 8027
= 45359 0
imp 46472 46473
+ 1 45364
= 46475 13
= 45364 5
imp 46476 46477
all 46478
spec 46 11978 4982
spec 46479 0 46480
spec 46474 46410 46481
* 142 183
+ 46483 45359
= 46484 1
* 128 6
* 19267 183
= 46487 1
* 17 6
* 127 183
= 46490 1
+ 46483 0
= 1 46492
add0 46410
law 46494
refl 46469
law 46496
subst 46493 46469 46410 46495 46497
= 1 46483
refl 46410
law 46500
subst 46499 46410 46489 4982 46501
subst 46491 46410 46469 46498 46502
* 1 183
= 46487 46504
refl 46486
law 46506
subst 46505 128 17 4982 46507
subst 46488 46489 46469 46503 46508
+ 1758 127
+ 64 46510
+ 1 46511
= 1 46487
* 17851 10493
* 25359 17843
= 46515 1
+ 1 64
+ 46517 46510
+ 43838 1
+ 5 28089
= 46519 46520
spec 22 64 41267
spec 46521 46510 46522
* 1 10493
* 127 10493
+ 46524 46525
* 5 17843
* 142 17843
+ 46527 46528
= 46529 1
+ 46517 46525
+ 43838 46528
= 46532 46519
= 46528 1
+ 127 1758
spec 19129 1758 19130
+ 42032 163
+ 30260 161
= 46538 1
+ 127 163
+ 142 161
= 46541 143
refl 46540
law 46543
subst 46542 163 1758 27490 46544
= 46538 36519
spec 53 127 4982
refl 46537
law 46548
subst 46546 42032 127 46547 46549
subst 46539 46540 46535 46545 46550
* 142 371
+ 30260 1428
= 46552 46553
spec 43905 51 43906
spec 46554 5 46555
subst 46534 46537 46535 46551 46556
subst 46534 46535 46510 46536 46557
refl 46531
law 46559
subst 46533 46525 46510 46558 46560
+ 1 46528
= 46529 46562
= 46527 1
+ 52 64
+ 7697 1949
+ 1 1949
= 46566 46567
refl 46565
law 46569
subst 46568 52 1 11931 46570
spec 11937 5 11939
subst 46564 46565 46517 46571 46572
refl 46526
law 46574
subst 46563 46524 46517 46573 46575
subst 46530 46531 46518 46561 46576
* 25359 1
+ 59 1428
= 46578 46579
spec 79 127 41387
spec 46580 10493 46581
subst 46516 46526 46518 46577 46582
subst 46516 46518 46512 46523 46583
* 17851 6
* 25359 183
= 46586 46578
refl 46585
law 46588
subst 46587 6 10493 19208 46589
spec 19129 1 19130
subst 46505 128 17851 46591 46507
subst 46488 46585 46514 46590 46592
subst 46488 46514 46512 46584 46593
subst 46513 46486 46512 46594 46507
+ 46510 46517
+ 2740 142
+ 46597 43838
= 46598 1
+ 64 127
+ 1 46600
+ 1758 46601
+ 1949 142
+ 5 46603
+ 2740 46604
= 46605 1
+ 1758 46600
+ 1 46607
+ 2740 46603
+ 5 46609
= 46610 8
+ 2740 28089
+ 1949 36367
= 46612 46613
spec 44011 64 44012
spec 46614 127 46615
refl 46608
law 46617
subst 46611 46607 46511 46616 46618
spec 44011 1 44012
spec 43093 46600 46620
subst 46606 46608 46512 46619 46621
+ 127 46517
+ 1758 46623
+ 142 43838
+ 2740 46625
= 46626 36367
= 46625 1
+ 127 64
+ 1 46629
+ 142 1949
+ 5 46631
= 46632 8
spec 19129 64 19130
refl 46630
law 46635
subst 46633 46629 46600 46634 46636
spec 19301 64 41655
subst 46628 46630 46601 46637 46638
refl 46624
law 46640
subst 46627 46623 46601 46639 46641
+ 46597 1
+ 2740 143
= 46643 46644
+ 884 5
+ 46646 1
= 46647 44007
all 46648
spec 23 1758 4982
spec 46649 127 46650
spec 46645 46517 46651
subst 46599 46624 46602 46642 46652
subst 46599 46602 46512 46622 46653
+ 46510 11978
+ 46597 45359
= 46656 46643
= 45359 1
= 45359 59
subst 46659 6 10493 19208 46462
subst 46658 46524 46517 46573 46660
refl 46655
law 46662
subst 46657 11978 46517 46661 46663
= 46484 46471
= 46483 1
= 46483 1428
subst 46667 6 10493 19208 46501
subst 46666 46525 46510 46558 46668
refl 46468
law 46670
subst 46665 46410 46510 46669 46671
subst 46485 46655 46596 46664 46672
subst 46485 46596 46512 46654 46673
subst 46485 46512 46486 46595 46674
subst 46485 46486 46469 46509 46675
mp 46470 46482 46676
mp 46442 46467 46677
mp 19569 4982 46678
intro 46679
gen 46680
mp 131 4982 46681
intro 46682
dne 46683
intro 46684
intro 46685
gen 46686
gen 46687
gen 46688
mp 242 46441 46689
intro 46690
+ 5 208
= 46692 0
= 208 0
imp 46693 46694
imp 232 46695
all 46696
= 8027 0
imp 46698 1468
ind 232
mp 46699 46700 32795
= 9 0
nz 8
law 46703
s 18
= 46705 1
+ 17 6
= 1 46707
addS 5 1
law 46709
refl 46692
law 46711
subst 46708 46692 9 46710 46712
subst 46706 46692 0 4982 46713
mp 46702 46704 46714
intro 46715
dne 46716
intro 46717
intro 46718
gen 46719
mp 46697 46701 46720
gen 46721
mp 234 46691 46722
intro 46723
spec 10876 1 10877
spec 9500 5 46725
spec 21152 1 21153
mp 123 46727 4982
mp 202 46728 4982
mp 201 46726 46729
mp 219 46730 4982
mp 11504 11505 46731
intro 46732
dne 46733
intro 46734
intro 46735
gen 46736
gen 46737
mp 230 46724 46738
intro 46739
spec 1717 1 4982
+ 253 5
= 46742 1
= 1 148
refl 150
law 46745
subst 46744 150 17 4982 46746
subst 2006 17 150 46747 7614
= 46742 143
+ 51 17851
+ 127 208
+ 142 6
= 1 46752
= 46752 1
+ 142 10493
= 46755 1
+ 51 19267
= 46757 371
refl 19297
law 46759
subst 46758 128 17851 46591 46760
spec 19182 1 19188
subst 46756 19297 46750 46761 46762
= 46752 143
refl 46751
law 46765
subst 46764 208 371 11624 46766
subst 46754 19296 46750 46763 46767
subst 46753 46751 46750 46768 46766
+ 19113 1
+ 17030 5
= 46771 1
+ 17030 1
= 46773 19181
spec 10497 127 10498
spec 46774 1 46775
subst 46772 19297 46750 46761 46776
= 46742 13
refl 752
law 46779
subst 46778 276 19113 36545 46780
subst 46743 46770 46750 46777 46781
subst 46743 46750 46751 46769 46782
subst 46749 208 5 34528 46783
subst 46743 150 17 46748 46784
mp 3418 46741 46785
intro 46786
mp 1719 4982 46787
intro 46788
gen 46789
mp 211 34641 46790
intro 46791
dne 46792
mp 3421 4982 46793
intro 46794
= 127 128
subst 46796 0 1 9644 38489
subst 5869 25 5 4982 46797
mp 37 4982 46798
intro 46799
dne 46800
mp 3421 4982 46801
intro 46802
mp 207 46795 46803
intro 46804
dne 46805
mp 3421 4982 46806
intro 46807
gen 46808
mp 122 4982 46809
intro 46810
dne 46811
intro 46812
intro 46813
gen 46814
gen 46815
mp 226 46740 46816
intro 46817
= 8 183
imp 46819 89
all 46820
imp 46821 89
imp 1827 46822
all 46823
imp 221 46824
all 46825
imp 112 89
imp 46827 1948
all 46828
ind 221
mp 112 4982 9506
intro 46831
dne 46832
intro 46833
gen 46834
mp 46829 46830 46835
spec 190 1 4982
spec 189 17 46837
spec 11082 1 4982
imp 722 32523
spec 190 17 4982
spec 46840 1 46841
mp 136 46842 4982
subst 3425 208 5 34528 46843
mp 3421 4982 46844
intro 46845
mp 484 46839 46846
mp 476 46838 46847
subst 34917 208 5 34528 46848
mp 31785 4982 46849
intro 46850
gen 46851
mp 211 34641 46852
intro 46853
dne 46854
mp 46822 4982 46855
intro 46856
spec 112 6 4982
subst 1906 0 1 9644 46858
mp 46822 4982 46859
intro 46860
mp 207 46857 46861
intro 46862
dne 46863
intro 46864
gen 46865
intro 46866
gen 46867
mp 46826 46836 46868
mp 222 46818 46869
intro 46870
imp 46694 89
= 6 208
imp 46873 89
all 46874
imp 46875 89
imp 46872 46876
imp 213 46877
all 46878
= 0 208
imp 46880 89
all 46881
imp 46882 89
imp 1481 46883
ind 213
dne 37349
intro 46886
mp 46884 46885 46887
= 208 208
spec 46874 1 4982
refl 208
law 46891
mp 46889 46890 46892
intro 46893
intro 46894
intro 46895
gen 46896
mp 46879 46888 46897
mp 214 46871 46898
intro 46899
mp 201 46726 4982
spec 124 5 8023
subst 2025 5 1 4982 6752
mp 3823 46902 46903
mp 219 46901 46904
mp 11504 11505 46905
intro 46906
intro 46907
gen 46908
gen 46909
mp 205 46900 46910
intro 46911
nz 1
law 46913
= 46692 8025
+ 1 6
= 46916 8027
imp 46917 1897
+ 1 183
= 46919 13
= 183 5
imp 46920 46921
all 46922
spec 46 208 4982
spec 46923 0 46924
spec 46918 5 46925
= 46707 1
subst 43607 5 8025 8041 4982
+ 17 10493
= 46929 1
spec 19117 1 19123
subst 46930 10495 43604 43614 46931
= 46707 25
subst 46933 208 371 11624 46712
subst 46927 42620 43604 46932 46934
subst 46927 43604 7 43625 46935
subst 46927 7 8025 46928 46936
mp 46915 46926 46937
mp 46694 46914 46938
mp 89 4982 46939
intro 46940
gen 46941
mp 194 4982 46942
intro 46943
dne 46944
intro 46945
gen 46946
mp 197 46912 46947
intro 46948
spec 10869 1 4982
+ 276 5
= 46951 208
= 1 150
refl 25
law 46954
subst 46953 25 5 4982 46955
subst 2025 5 25 46956 6752
= 46951 1
+ 51 42
s 25
= 1 19102
= 19102 1
+ 42 51
= 19109 1
+ 1 17843
spec 42621 17 42623
+ 1 17850
= 19125 8
refl 46967
law 46969
subst 46968 17850 17843 17854 46970
+ 19105 1
= 46972 19119
spec 22 17 41267
spec 46973 51 46974
subst 46964 46967 46965 46971 46975
subst 46964 46965 46959 46966 46976
s 42
= 1 19109
+ 42 0
s 46980
= 19148 208
add0 42
law 46983
refl 46981
law 46985
subst 46982 46980 42 46984 46986
addS 42 0
law 46988
subst 46964 46981 46978 46987 46989
refl 46963
law 46991
subst 46979 46963 46978 46990 46992
= 19102 208
refl 46960
law 46995
subst 46994 25 42 33662 46996
subst 46962 46978 46963 46993 46997
subst 46962 46963 46959 46977 46998
subst 46961 46960 46959 46999 46996
+ 19113 5
= 47001 1
= 19174 371
refl 19116
law 47004
subst 47003 25 42 33662 47005
= 46770 19297
spec 10497 17 10498
spec 47007 1 47008
subst 47002 19116 46959 47006 47009
= 46951 13
refl 184
law 47012
subst 47011 183 17843 17873 47013
subst 46958 43615 46959 47010 47014
subst 46958 46959 46960 47000 47015
subst 46952 25 5 46957 47016
mp 185 46950 47017
intro 47018
mp 10871 4982 47019
intro 47020
gen 47021
mp 122 4982 47022
intro 47023
dne 47024
intro 47025
gen 47026
gen 47027
mp 191 46949 47028
intro 47029
spec 145 1 4982
+ 128 5
= 47032 18
= 19314 128
= 19267 127
imp 47034 47035
= 39775 8
= 39774 5
imp 47037 47038
all 47039
spec 40 128 4982
spec 47040 17 47041
spec 47036 5 47042
+ 19267 17
= 47044 1
+ 1 19105
+ 148 5
= 1 47047
= 47047 1
+ 19110 5
= 47050 1
+ 5 17851
spec 32 127 41512
+ 17 19267
= 47054 25
refl 19119
law 47056
subst 47055 128 17851 46591 47057
spec 19137 1 19141
subst 47051 19119 47052 47058 47059
subst 47051 47052 47046 47053 47060
= 47047 13
refl 174
law 47063
subst 47062 150 19105 19164 47064
subst 47049 46972 47046 47061 47065
subst 47048 174 47046 47066 47064
+ 17851 5
+ 25359 17
= 47069 1
+ 1 150
+ 5 148
= 47072 8
refl 47071
law 47074
subst 47073 150 19105 19164 47075
+ 25359 1
= 47077 19300
spec 22 127 41267
spec 47078 5 47079
subst 47070 47071 47046 47076 47080
= 47044 42
refl 47032
law 47083
subst 47082 128 17851 46591 47084
subst 47045 47068 47046 47081 47085
subst 47045 47046 174 47067 47086
subst 47045 174 18 4982 47087
mp 47033 47043 47088
mp 129 47031 47089
intro 47090
mp 147 4982 47091
intro 47092
gen 47093
mp 177 4982 47094
intro 47095
dne 47096
intro 47097
gen 47098
gen 47099
gen 47100
mp 182 47030 47101
intro 47102
= 28185 161
imp 47104 89
all 47105
imp 47106 89
= 36461 1138
imp 47108 89
all 47109
imp 47110 89
+ 1758 1428
+ 1138 47112
= 47113 161
spec 47109 47112 4982
+ 2740 64
+ 14533 47116
= 47117 1058
= 1 29042
refl 636
law 47120
subst 47119 636 142 4982 47121
subst 2417 142 636 47122 26582
* 29042 5
+ 2740 47124
+ 14533 47125
* 29042 1
= 47126 47127
= 1 19267
refl 128
law 47130
subst 47129 128 17 4982 47131
subst 2006 17 128 47132 7614
= 47126 1
+ 1758 884
+ 19248 47135
+ 64 47136
* 636 128
* 29042 19267
= 1 47139
= 47139 1
+ 5 255
* 47142 17851
+ 17 673
* 47144 25359
= 47145 1
+ 64 1758
+ 19248 884
+ 47147 47148
+ 1949 2740
+ 937 18154
+ 47150 47151
= 47152 1
+ 1758 47148
+ 64 47154
+ 2740 47151
+ 1949 47156
= 47157 28089
+ 2740 24937
+ 937 36367
= 47159 47160
spec 44011 19248 44012
spec 47161 884 47162
refl 47155
law 47164
subst 47158 47154 47136 47163 47165
+ 47150 1
= 47167 46613
spec 41979 1758 41980
spec 47168 47148 47169
subst 47153 47155 47137 47166 47170
* 5 17851
* 255 17851
+ 47172 47173
* 17 25359
* 673 25359
+ 47175 47176
= 47177 1
+ 47147 47173
+ 47150 47176
= 47180 47167
= 47176 1
+ 1283 1138
+ 27128 14533
= 47184 1
+ 19248 1138
+ 937 14533
= 47187 24937
refl 47186
law 47189
subst 47188 1138 884 27454 47190
+ 1 14533
= 47184 47192
refl 47183
law 47194
subst 47193 1283 19248 27705 47195
subst 47185 47186 47148 47191 47196
* 673 8
+ 27128 1554
= 47198 47199
spec 34375 1 34376
spec 47200 127 47201
subst 47182 47183 47148 47197 47202
refl 47179
law 47204
subst 47181 47173 47148 47203 47205
+ 1 47176
= 47177 47207
= 47175 1
+ 59 1758
+ 69 2740
= 47211 36368
refl 47210
law 47213
subst 47212 59 64 10929 47214
spec 41331 1 41332
spec 72 127 47216
subst 47209 47210 47147 47215 47217
refl 47174
law 47219
subst 47208 47172 47147 47218 47220
subst 47178 47179 47149 47206 47221
* 47144 1
+ 70 1554
= 47223 47224
* 150 1
+ 450 59
= 47226 47227
all 47228
spec 80 5 4982
spec 47229 255 47230
spec 47225 17851 47231
subst 47146 47174 47149 47222 47232
subst 47146 47149 47137 47171 47233
* 47142 128
* 47144 19267
= 47236 47223
refl 47235
law 47238
subst 47237 128 17851 46591 47239
* 1 19267
= 47139 47241
spec 17037 5 17038
refl 47138
law 47244
subst 47242 636 47142 47243 47245
subst 47141 47235 47143 47240 47246
subst 47141 47143 47137 47234 47247
subst 47140 47138 47137 47248 47245
+ 19248 1758
+ 64 47250
+ 884 47251
+ 937 2740
+ 1949 47253
+ 18154 47254
= 47255 1
+ 884 47250
+ 64 47257
+ 18154 47253
+ 1949 47259
= 47260 28089
= 47259 1
+ 884 1758
+ 19248 47263
+ 18154 2740
+ 937 47265
= 47266 24937
+ 18154 1
+ 1 18154
= 47268 47269
spec 15 884 4982
spec 47270 1758 47271
refl 47264
law 47273
subst 47267 47263 47135 47272 47274
+ 18154 24937
+ 937 47268
= 47276 47277
+ 27753 8
+ 27753 1
+ 5 47280
= 47279 47281
all 47282
spec 34 884 4982
spec 47283 19248 47284
spec 47278 1758 47285
subst 47262 47264 47136 47275 47286
refl 47258
law 47288
subst 47261 47257 47136 47287 47289
+ 18154 28089
+ 1949 47268
= 47291 47292
spec 47283 64 47284
spec 47293 47250 47294
subst 47256 47258 47137 47290 47295
* 636 1
+ 1758 47297
+ 884 47298
+ 18154 47125
= 47300 47268
= 47125 1
+ 64 19248
+ 1758 47303
+ 1949 937
+ 2740 47305
= 47306 1
+ 1758 19248
+ 64 47308
+ 2740 937
+ 1949 47310
= 47311 28089
spec 36369 19248 36370
refl 47309
law 47314
subst 47312 47308 47250 47313 47315
spec 46614 19248 46615
subst 47307 47309 47251 47316 47317
= 47125 36367
= 47124 1
* 47142 1
* 47144 5
= 47322 1
+ 59 1283
+ 69 27128
= 47325 1
+ 64 1283
+ 1949 27128
= 47328 28089
refl 47327
law 47330
subst 47329 1283 19248 27705 47331
= 47325 34344
refl 47324
law 47334
subst 47333 59 64 10929 47335
subst 47326 47327 47303 47332 47336
spec 47225 1 47231
subst 47323 47324 47303 47337 47338
= 47124 64
refl 47297
law 47341
subst 47340 636 47142 47243 47342
subst 47320 47321 47303 47339 47343
refl 47298
law 47345
subst 47319 47297 47303 47344 47346
subst 47302 47304 47251 47318 47347
refl 47299
law 47349
subst 47301 47298 47251 47348 47350
+ 1 47125
= 47126 47352
+ 1138 47298
refl 47354
law 47355
subst 47353 1138 884 27454 47356
subst 47134 47299 47252 47351 47357
subst 47134 47252 47137 47296 47358
subst 47134 47137 47138 47249 47359
subst 47128 128 17 47133 47360
subst 47118 636 142 47123 47361
mp 47114 47115 47362
intro 47363
mp 47111 4982 47364
intro 47365
gen 47366
mp 131 4982 47367
intro 47368
dne 47369
mp 47107 4982 47370
intro 47371
gen 47372
mp 146 4982 47373
intro 47374
dne 47375
intro 47376
intro 47377
gen 47378
gen 47379
gen 47380
gen 47381
mp 173 47103 47382
intro 47383
+ 19088 1
= 47385 148
imp 47386 89
all 47387
imp 47388 89
+ 1141 1
= 47390 19088
imp 47391 89
all 47392
imp 47393 89
+ 19088 8
= 47395 148
spec 47392 8 4982
+ 1141 18
= 47398 17851
+ 29042 1
= 47398 47400
= 47398 1
+ 5 19228
+ 1 47403
+ 636 128
+ 29042 19267
= 1 47406
= 47406 1
+ 47142 17851
+ 47144 25359
= 47410 1
+ 1 19228
+ 5 47412
spec 32 19228 41512
+ 255 17851
+ 5 47415
+ 673 25359
+ 17 47417
= 47418 25
= 47417 1
+ 1 19088
+ 5 1141
= 47422 8
spec 17037 127 17038
refl 47421
law 47425
subst 47423 19088 19228 47424 47426
+ 680 8
+ 5 2816
= 47428 47429
all 47430
spec 34 255 4982
spec 47431 1 47432
spec 33623 127 47433
subst 47420 47421 47412 47427 47434
refl 47416
law 47436
subst 47419 47415 47412 47435 47437
+ 47144 1
+ 17 1503
= 47439 47440
spec 19139 255 19140
spec 47441 17851 47442
subst 47411 47416 47413 47438 47443
subst 47411 47413 47404 47414 47444
+ 47142 128
+ 47144 19267
= 47447 47439
refl 47446
law 47449
subst 47448 128 17851 46591 47450
+ 1 19267
= 47406 47452
refl 47405
law 47454
subst 47453 636 47142 47243 47455
subst 47408 47446 47409 47451 47456
subst 47408 47409 47404 47445 47457
subst 47407 47405 47404 47458 47455
+ 19228 13
+ 142 673
+ 47461 34052
= 47462 1
+ 1 47142
+ 127 47464
+ 5 47144
+ 142 47466
= 47467 1
+ 127 47142
+ 1 47469
+ 142 47144
+ 5 47471
= 47472 8
+ 142 25
= 47474 19136
spec 19186 5 19187
spec 47475 255 47476
refl 47470
law 47478
subst 47473 47469 47403 47477 47479
spec 19301 47142 41655
subst 47468 47470 47404 47480 47481
+ 255 13
+ 127 47483
+ 673 34052
+ 142 47485
= 47486 143
= 47485 1
+ 1 636
+ 5 29042
= 47490 8
refl 47489
law 47492
subst 47491 636 47142 47243 47493
spec 33623 5 47433
subst 47488 47489 47464 47494 47495
refl 47484
law 47497
subst 47487 47483 47464 47496 47498
+ 47461 1
+ 142 1503
= 47500 47501
= 34116 19183
all 47503
spec 23 127 4982
spec 47504 255 47505
spec 47502 13 47506
subst 47463 47484 47465 47499 47507
subst 47463 47465 47404 47482 47508
+ 19228 8
+ 47461 18
= 47511 47500
refl 47510
law 47513
subst 47512 8 13 34074 47514
+ 1 18
= 47398 47516
refl 47395
law 47518
subst 47517 19088 19228 47424 47519
subst 47402 47510 47460 47515 47520
subst 47402 47460 47404 47509 47521
subst 47402 47404 47405 47459 47522
subst 47401 128 17 47133 47523
subst 47399 636 142 47123 47524
mp 47396 47397 47525
intro 47526
mp 47394 4982 47527
intro 47528
gen 47529
mp 131 4982 47530
intro 47531
dne 47532
mp 47389 4982 47533
intro 47534
gen 47535
mp 146 4982 47536
intro 47537
dne 47538
intro 47539
intro 47540
gen 47541
gen 47542
gen 47543
gen 47544
mp 160 47384 47545
intro 47546
= 19299 17
spec 11063 8 4982
+ 255 18
= 47550 1
= 47550 13
= 1 39774
subst 47553 19267 127 4982 39885
subst 5576 127 19267 47554 9292
+ 1 25359
+ 39774 5
= 1 47557
= 47557 1
+ 25360 5
= 47560 1
+ 5 19128
spec 32 142 41512
+ 17 636
= 47564 25
spec 17060 1 17061
refl 19300
law 47567
subst 47565 143 19128 47566 47568
+ 25360 1
+ 17 1344
= 47570 47571
spec 19139 142 19140
spec 47572 1 47573
subst 47561 19300 47562 47569 47574
subst 47561 47562 47556 47563 47575
= 47557 13
spec 17060 5 17061
refl 19314
law 47579
subst 47577 19267 25359 47578 47580
subst 47559 47077 47556 47576 47581
subst 47558 19314 47556 47582 47580
+ 142 13
+ 255 34052
= 47585 1
+ 5 39774
= 47587 8
refl 47452
law 47589
subst 47588 19267 25359 47578 47590
spec 33624 1 33625
spec 19185 5 47592
subst 47586 47452 47556 47591 47593
= 47550 1344
refl 19299
law 47596
subst 47595 8 13 34074 47597
subst 47551 47584 47556 47594 47598
subst 47551 47556 19314 47583 47599
subst 47552 19267 127 47555 47600
subst 47551 128 17 47133 47601
mp 47548 47549 47602
intro 47603
mp 11065 4982 47604
intro 47605
gen 47606
mp 131 4982 47607
intro 47608
dne 47609
mp 1329 4982 47610
intro 47611
gen 47612
mp 131 4982 47613
intro 47614
dne 47615
intro 47616
intro 47617
gen 47618
gen 47619
gen 47620
mp 141 47547 47621
intro 47622
= 8025 1
spec 121 0 4982
= 8035 1
subst 47626 5 1 4982 8038
mp 47624 47625 47627
intro 47628
intro 47629
gen 47630
gen 47631
mp 126 47623 47632
intro 47633
= 10581 208
spec 115 51 4982
= 1 6
subst 47637 208 371 11624 46892
subst 11602 371 208 47638 11599
mp 47635 47636 47639
intro 47640
gen 47641
mp 118 47634 47642
intro 47643
spec 110 1 4982
mp 3 47645 15627
intro 47646
gen 47647
mp 113 47644 47648
intro 47649
= 8027 1
spec 105 0 4982
mp 47651 47652 11607
intro 47653
gen 47654
mp 108 47650 47655
intro 47656
= 17847 0
spec 100 0 4982
mp 47658 47659 18072
intro 47660
gen 47661
mp 103 47657 47662
intro 47663
spec 95 1 4982
mp 56 47665 9415
intro 47666
gen 47667
mp 98 47664 47668
intro 47669
spec 90 51 4982
mp 53 47671 11931
intro 47672
gen 47673
mp 93 47670 47674
intro 47675
* 69 208
* 17 236
= 47677 47678
imp 84 47679
all 47680
* 59 0
* 5 17847
= 47682 47683
ind 84
* 69 0
= 47686 1
= 32185 70
= 1 4127
refl 17847
law 47690
subst 47689 17847 0 18072 47691
refl 4127
law 47693
subst 47688 0 17847 47692 47694
= 1 32185
subst 47696 4127 0 9352 47694
subst 7481 4127 47683 47695 47697
mul0 59
law 47699
subst 47687 0 47683 47698 47700
mp 47684 47685 47701
* 529 6
= 47703 1
+ 82 69
* 529 5
+ 47706 529
= 47707 1
+ 83 69
+ 44226 529
= 47710 1
+ 59 5
* 17 47712
+ 69 17
* 127 47714
= 47715 450
= 1 46489
mulS 5 1
law 47718
refl 236
law 47720
subst 47717 236 47712 47719 47721
refl 47713
law 47723
subst 47716 47712 236 47722 47724
= 1 47715
* 127 1992
+ 44226 450
= 47727 47728
spec 42044 59 42045
spec 47729 5 47730
subst 47726 47713 47709 47731 47724
subst 47711 47713 47678 47725 47732
= 47707 43420
refl 47705
law 47735
subst 47734 82 83 4982 47736
subst 47708 47709 47678 47733 47737
mulS 69 1
law 47739
subst 47704 47705 47678 47738 47740
intro 47741
gen 47742
mp 47681 47702 47743
gen 47744
gen 47745
mp 87 47676 47746
intro 47747
* 2914 5
= 47749 1
* 1 18
* 5 2914
= 47752 1
+ 1379 64
+ 1758 1949
= 47755 1
+ 70 64
+ 163 1949
= 47758 3096
spec 66 1 4982
spec 65 5 47760
refl 47757
law 47762
subst 47759 64 59 47761 47763
= 47755 46567
spec 65 17 47760
refl 47754
law 47767
subst 47765 1379 70 47766 47768
subst 47756 47757 77 47764 47769
spec 19363 5 19364
subst 47753 47754 77 47770 47771
* 2914 1
* 1 2914
= 47773 47774
spec 66 18 4982
spec 47775 1 47776
subst 47750 47751 77 47772 47777
gen 47778
gen 47779
gen 47780
mp 81 47748 47781
intro 47782
* 17 46692
+ 69 235
= 47784 47785
imp 72 47786
all 47787
* 5 8027
+ 59 4127
= 47789 47790
ind 72
* 17 8025
= 47793 1
+ 59 0
+ 69 0
= 47796 1992
refl 47795
law 47798
subst 47797 0 4127 47697 47799
= 1 47796
add0 59
law 47802
subst 47801 47795 59 47803 47799
subst 9350 47795 47790 47800 47804
= 47793 70
refl 47789
law 47807
subst 47806 8027 1 11607 47808
subst 47794 59 47790 47805 47809
mp 47791 47792 47810
* 127 46707
= 47812 1
* 17 9
* 127 46705
= 47815 1
+ 68 17
* 127 18
+ 47818 127
= 47819 1
+ 71 17
+ 529 163
+ 47822 127
= 47823 1
+ 70 17
+ 69 47825
+ 163 127
+ 529 47827
= 47828 2187
mulS 17 1
law 47830
subst 46411 235 47825 47831 46413
refl 47826
law 47833
subst 47829 47825 235 47832 47834
+ 47822 1
+ 529 3096
= 47836 47837
+ 28388 1
+ 2217 8
= 47839 47840
all 47841
spec 23 69 4982
spec 47842 70 47843
spec 47838 17 47844
subst 47824 47826 47785 47835 47845
= 47819 17851
refl 47817
law 47848
subst 47847 68 71 4982 47849
subst 47820 47821 47785 47846 47850
mulS 17 8
law 47852
subst 47816 47817 47785 47851 47853
= 47812 450
refl 47784
law 47856
subst 47855 46692 9 46710 47857
subst 47813 47814 47785 47854 47858
intro 47859
gen 47860
mp 47788 47811 47861
gen 47862
gen 47863
mp 75 47783 47864
intro 47865
= 236 44985
imp 65 47867
all 47868
= 17847 48
ind 65
= 4127 1
subst 47872 0 48 28338 18072
mp 47870 47871 47873
= 46489 1
= 47714 1
+ 64 5
= 1 21162
spec 62 1 4982
spec 61 5 47879
refl 44985
law 47881
subst 47878 44985 47877 47880 47882
= 47714 42
refl 47712
law 47885
subst 47884 59 64 4982 47886
subst 47876 47877 44985 47883 47887
subst 47875 47712 44985 47888 47719
intro 47889
gen 47890
mp 47869 47874 47891
gen 47892
mp 67 47866 47893
intro 47894
* 6 208
+ 236 208
= 47896 47897
imp 61 47898
all 47899
+ 17847 0
= 45121 47901
ind 61
= 45125 1
+ 4127 0
= 1 47905
add0 17847
law 47907
refl 47901
law 47909
subst 47906 47901 17847 47908 47910
subst 7481 17847 47901 47911 47692
subst 47904 0 47901 47912 45129
mp 47902 47903 47913
* 183 6
= 47915 1
+ 3837 183
= 47917 1
+ 60 6
+ 69 5
+ 47920 183
= 47921 1
+ 60 5
s 47923
+ 47920 17
s 47925
= 47926 1
+ 47712 1
s 47928
+ 47714 5
s 47930
= 47931 1
+ 47712 208
+ 47714 6
= 47934 46916
refl 47933
law 47936
subst 47935 47712 236 47722 47937
= 1 47934
addS 47712 1
law 47940
subst 47939 47933 47929 47941 47937
subst 47932 47933 47897 47938 47942
= 47926 208
+ 47920 1
+ 1992 5
= 47945 47946
+ 619 1
+ 2187 5
= 47948 47949
all 47950
spec 29 59 4982
spec 47951 1 47952
spec 47947 5 47953
refl 47924
law 47955
subst 47944 47923 47928 47954 47956
subst 47927 47929 47897 47943 47957
addS 60 5
law 47959
subst 47922 47924 47897 47958 47960
= 47917 46919
subst 47962 58 60 4982 45247
subst 47918 47919 47897 47961 47963
mulS 6 1
law 47965
subst 47916 45245 47897 47964 47966
intro 47967
gen 47968
mp 47900 47914 47969
gen 47970
mp 63 47895 47971
intro 47972
* 51 208
= 47974 208
imp 56 47975
all 47976
* 51 0
= 47978 0
ind 56
mul0 51
law 47981
mp 47979 47980 47982
* 51 6
= 47984 1
+ 55 51
+ 379 51
= 47987 1
+ 55 0
s 47989
+ 379 0
s 47991
= 47992 1
subst 11617 55 1 4982 11619
= 47992 208
add0 55
law 47996
refl 47990
law 47998
subst 47995 47989 55 47997 47999
subst 47993 11588 208 47994 48000
addS 55 0
law 48002
subst 47988 47990 208 48001 48003
mulS 51 1
law 48005
subst 47985 47986 208 48004 48006
intro 48007
gen 48008
mp 47977 47983 48009
mp 57 47973 48010
intro 48011
= 7697 1
+ 17847 1
+ 4127 5
= 48015 1
= 48015 13
refl 48014
law 48018
subst 48017 17847 0 18072 48019
subst 48016 2 1 15627 48020
mulS 1 0
law 48022
subst 48013 48014 1 48021 48023
gen 48024
mp 54 48012 48025
intro 48026
* 0 208
= 48028 0
imp 49 48029
all 48030
= 4540 0
ind 49
mp 48032 48033 12072
* 0 6
= 48035 1
+ 48 0
+ 3135 0
= 48038 1
add0 48
law 48040
subst 48039 48 0 4982 48041
mulS 0 1
law 48043
subst 48036 48037 0 48042 48044
intro 48045
gen 48046
mp 48031 48034 48047
mp 50 48027 48048
intro 48049
= 128 25
imp 48051 19569
= 143 8
imp 48053 30741
all 48054
spec 40 17 4982
spec 48055 5 48056
spec 48052 1 48057
= 150 1
= 19105 1
spec 14 5 11598
subst 48060 13 8 48061 4982
subst 48059 42 8 48062 33662
mp 36 48058 48063
intro 48064
gen 48065
gen 48066
gen 48067
mp 47 48050 48068
intro 48069
+ 17 208
= 48071 46692
imp 48072 37
imp 38 48073
all 48074
= 8025 8027
imp 48076 119
ind 38
subst 47626 8027 1 11607 4982
subst 2232 8025 1 48079 8041
intro 48080
mp 48077 48078 48081
= 46960 9
inj 25 8
law 48084
= 19101 1
subst 48086 46692 9 46710 4982
= 1 19101
addS 17 1
law 48089
refl 48071
law 48091
subst 48088 48071 46960 48090 48092
subst 46962 48071 9 48087 48093
mp 48083 48085 48094
mp 36 4982 48095
intro 48096
intro 48097
gen 48098
mp 48075 48082 48099
gen 48100
gen 48101
mp 41 48070 48102
intro 48103
+ 127 18
= 48105 1
+ 2914 5
= 48107 1
+ 34052 1
+ 34164 1
= 48110 41897
spec 19139 17 19140
spec 48111 1 48112
= 48107 13
spec 17852 5 17853
refl 19
law 48116
subst 48114 18 34052 48115 48117
subst 48108 48109 31 48113 48118
= 1 48107
+ 2914 1
= 48121 41896
spec 19316 5 19317
spec 48122 1 48123
subst 48120 19 20 48124 48117
subst 48106 19 31 48119 48125
gen 48126
gen 48127
gen 48128
mp 35 48104 48129
intro 48130
+ 17 13
+ 150 17
= 1 48133
spec 19316 1 19317
spec 19138 5 48135
refl 26
law 48137
subst 48134 26 48132 48136 48138
= 48105 128
refl 20
law 48141
subst 48140 8 13 34074 48142
subst 48106 48132 26 48139 48143
subst 48108 20 26 48144 48124
gen 48145
gen 48146
gen 48147
mp 30 48131 48148
intro 48149
+ 18 208
+ 17 46692
= 48151 48152
imp 21 48153
all 48154
+ 8 0
+ 5 8027
= 48156 48157
ind 21
+ 18 0
= 48160 1
= 1 8025
refl 8027
law 48163
subst 48162 8027 1 11607 48164
subst 14160 1 8027 48165 14529
add0 8
law 48167
subst 48161 8 48157 48166 48168
mp 48158 48159 48169
+ 2914 6
= 48171 1
s 19
s 48107
= 48174 1
s 20
s 48105
= 48177 1
+ 17 9
+ 127 46705
= 48180 128
refl 48179
law 48182
subst 48181 9 46692 46713 48183
= 1 48180
addS 17 8
law 48186
subst 48185 48179 48176 48187 48183
subst 48178 48179 48152 48184 48188
= 48174 208
refl 48173
law 48191
subst 48190 19 20 4982 48192
subst 48175 48176 48152 48189 48193
addS 18 1
law 48195
subst 48172 48173 48152 48194 48196
intro 48197
gen 48198
mp 48155 48170 48199
gen 48200
gen 48201
mp 24 48150 48202
intro 48203
= 46692 43599
imp 14 48205
all 48206
= 8027 2
ind 14
= 1 15232
refl 2
law 48211
subst 48210 2 1 15627 48212
subst 47624 1 2 48213 11607
mp 48208 48209 48214
s 13
= 1 43602
spec 11 1 4982
spec 10 5 48218
subst 48217 43599 48216 48219 43630
= 46705 208
refl 9
law 48222
subst 48221 8 13 4982 48223
subst 46706 48216 43599 48220 48224
subst 46927 9 43599 48225 46710
intro 48226
gen 48227
mp 48207 48215 48228
gen 48229
mp 16 48204 48230
intro 48231
+ 6 208
s 46692
= 48233 48234
imp 10 48235
all 48236
+ 208 0
= 48238 11603
ind 10
+ 6 0
= 48241 1
subst 46873 1 8027 48165 46892
add0 208
law 48244
subst 48242 208 11603 48243 48245
mp 48239 48240 48246
+ 183 6
= 48248 1
s 7
s 43605
= 48251 1
s 9
s 46705
= 48254 208
refl 48253
law 48256
subst 48255 9 46692 46713 48257
= 48251 208
refl 48250
law 48260
subst 48259 7 9 4982 48261
subst 48252 48253 48234 48258 48262
addS 6 1
law 48264
subst 48249 48250 48234 48263 48265
intro 48266
gen 48267
mp 48237 48247 48268
gen 48269
mp 12 48232 48270
intro 48271
+ 0 208
= 48273 208
imp 3 48274
all 48275
= 12067 0
ind 3
mp 48277 48278 12069
+ 0 6
= 48280 1
s 2
s 15232
= 48283 208
refl 48282
law 48285
subst 48284 2 1 4982 48286
addS 0 1
law 48288
subst 48281 48282 208 48287 48289
intro 48290
gen 48291
mp 48276 48279 48292
mp 4 48272 48293"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n7 : Nat, ((n1 = ((n7 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n7 : Nat, ((n1 = ((n7 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n2))) → False)) → False) → (((∀ n10 : Nat, ((n1 = ((n10 * (Nat.succ ((Nat.succ n7) * n2))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n2))) → False)) → False) → (((∀ n10 : Nat, ((n1 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n2))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n7) * n10) = n9) → False)) → False) → (((((∀ n10 : Nat, (((n8 * n10) = n9) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n7) * n11) = n10) → False)) → False) → (((∀ n11 : Nat, (((n8 * n11) = n10) → False)) → False) → ((∀ n11 : Nat, (((n9 * n11) = n10) → False)) → False)))) → False)) → False) → False)) → False))))))) → ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n3 = 0) → (n5 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((n7 + n8) = n3) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (n7 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n4 = 0) → (n6 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n4) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((n4 = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n6 = n5)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ n7)) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (Nat.succ n7)) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = (Nat.succ n7))))) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ 0)) → False)) → False) → (n10 = 0)) → (((((n4 = 0) → (n10 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ n7)) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n4) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n10) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * (Nat.succ n7))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * (Nat.succ n7)))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n10) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((n12 + n13) = n4) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ n4) + n13) = (n12 * (Nat.succ n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n10) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * (Nat.succ n7))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ n7)))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n10) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n10) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n9 = (n8 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ n7)) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (Nat.succ n7)) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = (Nat.succ n7))))) → False)) → False) → False) → (n9 = n8)) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n7) * n10) = n9) → False)) → False) → (((((∀ n10 : Nat, (((n8 * n10) = n9) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n7) * n11) = n10) → False)) → False) → (((∀ n11 : Nat, (((n8 * n11) = n10) → False)) → False) → ((∀ n11 : Nat, (((n9 * n11) = n10) → False)) → False)))) → False)) → False) → False)) → False))))))) → (n5 = n6)))))))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n7 : Nat, (n1 = ((n7 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n7 : Nat, (n1 = ((n7 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n2)))) ∧ (∃ n10 : Nat, (n1 = ((n10 * (Nat.succ ((Nat.succ n7) * n2))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n2)))) ∧ (∃ n10 : Nat, (n1 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n2))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ n7) * n10) = n9)) ∧ ((∃ n10 : Nat, ((n8 * n10) = n9)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n7) * n11) = n10)) → ((∃ n11 : Nat, ((n8 * n11) = n10)) → (∃ n11 : Nat, ((n9 * n11) = n10))))))))))))) → ((((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n3 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n3)) → (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) ∧ ((∃ n8 : Nat, ((n7 + n8) = n3)) ∧ (∃ n8 : Nat, (((Nat.succ n3) + n8) = (n7 * n0)))))))))) → ((∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n4 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))))))) ∧ ((n8 * n7) = n4))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → (((n4 = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False))))))) → (n6 = n5)))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)))) → ((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ n7))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (Nat.succ n7))) → (((n10 = (Nat.succ 0)) → False) → (n10 = (Nat.succ n7)))))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ 0))) → (n10 = 0)) ∧ (((n4 = 0) → (n10 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ n7))) → ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n4)) → (∃ n12 : Nat, ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n10)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * (Nat.succ n7))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * (Nat.succ n7)))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n10) * n14))) + n12)))))))) ∧ ((∃ n13 : Nat, ((n12 + n13) = n4)) ∧ (∃ n13 : Nat, (((Nat.succ n4) + n13) = (n12 * (Nat.succ n7))))))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n10)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * (Nat.succ n7))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ n7)))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n10) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n10) * n13))) + n11)))))))) ∧ (n9 = (n8 * n11))))))) ∧ ((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ n7))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (Nat.succ n7))) → (((n10 = (Nat.succ 0)) → False) → (n10 = (Nat.succ n7)))))) → False) → (n9 = n8))))))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ n7) * n10) = n9)) ∧ ((∃ n10 : Nat, ((n8 * n10) = n9)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n7) * n11) = n10)) → ((∃ n11 : Nat, ((n8 * n11) = n10)) → (∃ n11 : Nat, ((n9 * n11) = n10))))))))))))) → (n5 = n6)))))))))))))))) :=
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
