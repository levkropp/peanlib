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
+ 75 3
= 108 32
imp 109 9
all 110
imp 111 9
v n8
= 24 113
imp 114 9
all 115
imp 116 9
* 5 2
s 118
+ 119 3
= 120 55
imp 121 9
all 122
imp 123 9
+ 60 118
= 39 125
imp 126 9
all 127
imp 128 9
imp 129 9
imp 124 130
imp 131 9
imp 48 132
imp 117 133
all 134
all 135
s 75
+ 137 3
s 25
* 139 5
s 140
= 138 141
imp 142 9
all 143
imp 144 9
* 3 141
+ 146 75
= 13 147
imp 148 9
all 149
imp 150 9
imp 151 9
imp 145 152
imp 153 9
imp 154 9
imp 136 155
imp 156 9
imp 157 9
imp 22 158
imp 159 9
imp 160 9
all 161
imp 162 9
imp 163 9
all 164
imp 165 9
= 24 49
imp 167 9
all 168
imp 169 9
imp 170 133
all 171
all 172
s 73
+ 174 3
v n5
s 176
* 177 5
s 178
= 175 179
imp 180 9
all 181
imp 182 9
* 3 179
+ 184 73
= 13 185
imp 186 9
all 187
imp 188 9
imp 189 9
imp 183 190
imp 191 9
imp 192 9
imp 173 193
imp 194 9
imp 195 9
imp 22 196
imp 197 9
imp 198 9
all 199
imp 200 9
imp 201 9
all 202
imp 203 9
= 24 5
imp 205 9
all 206
imp 207 9
imp 204 208
imp 166 209
imp 112 210
all 211
all 212
all 213
all 214
imp 208 112
imp 112 208
imp 217 9
imp 216 218
imp 219 9
imp 204 220
imp 166 221
all 222
all 223
all 224
all 225
+ 13 3
= 227 5
imp 228 9
all 229
imp 230 9
+ 39 3
= 232 32
imp 233 9
all 234
imp 235 9
imp 231 236
imp 236 231
imp 238 9
imp 237 239
imp 240 9
imp 204 241
imp 166 242
all 243
all 244
all 245
all 246
= 24 0
imp 248 9
all 249
imp 250 9
imp 251 133
all 252
all 253
= 175 7
imp 255 9
all 256
imp 257 9
+ 14 73
= 13 259
imp 260 9
all 261
imp 262 9
imp 263 9
imp 258 264
imp 265 9
imp 266 9
imp 254 267
imp 268 9
imp 269 9
imp 22 270
imp 271 9
imp 272 9
all 273
imp 274 9
imp 275 9
all 276
imp 277 9
= 3 0
imp 278 279
all 280
imp 29 133
all 282
all 283
= 175 77
imp 285 9
all 286
imp 287 9
+ 82 73
= 13 289
imp 290 9
all 291
imp 292 9
imp 293 9
imp 288 294
imp 295 9
imp 296 9
imp 284 297
imp 298 9
imp 299 9
imp 22 300
imp 301 9
imp 302 9
all 303
imp 304 9
imp 305 9
all 306
imp 307 9
* 2 3
+ 309 1
= 5 310
imp 311 9
all 312
imp 313 9
= 5 0
imp 315 9
imp 314 316
imp 316 314
imp 318 9
imp 317 319
imp 320 9
imp 308 321
all 322
all 323
+ 1 3
= 325 5
imp 326 9
all 327
imp 328 9
= 325 13
imp 330 9
all 331
imp 332 9
imp 329 333
imp 333 329
imp 335 9
imp 334 336
imp 337 9
imp 308 338
all 339
all 340
= 138 179
imp 342 9
all 343
imp 344 9
+ 184 75
= 13 346
imp 347 9
all 348
imp 349 9
imp 350 9
imp 345 351
imp 352 9
imp 353 9
imp 173 354
imp 355 9
imp 356 9
imp 22 357
imp 358 9
imp 359 9
all 360
imp 361 9
imp 362 9
all 363
imp 364 9
s 49
= 24 366
imp 367 9
all 368
imp 369 9
imp 370 133
all 371
all 372
s 177
* 374 5
s 375
= 175 376
imp 377 9
all 378
imp 379 9
* 3 376
+ 381 73
= 13 382
imp 383 9
all 384
imp 385 9
imp 386 9
imp 380 387
imp 388 9
imp 389 9
imp 373 390
imp 391 9
imp 392 9
imp 22 393
imp 394 9
imp 395 9
all 396
imp 397 9
imp 398 9
all 399
imp 400 9
* 2 5
+ 402 1
= 3 403
imp 401 404
imp 365 405
all 406
all 407
all 408
= 4 5
imp 410 9
all 411
imp 412 9
= 4 13
imp 414 9
all 415
imp 416 9
imp 413 417
imp 417 413
imp 419 9
imp 418 420
imp 421 9
imp 308 422
all 423
all 424
= 74 179
imp 426 9
all 427
imp 428 9
+ 184 32
= 13 430
imp 431 9
all 432
imp 433 9
imp 434 9
imp 429 435
imp 436 9
imp 437 9
imp 173 438
imp 439 9
imp 440 9
imp 22 441
imp 442 9
imp 443 9
all 444
imp 445 9
imp 446 9
all 447
imp 448 9
= 30 3
imp 449 450
imp 365 451
all 452
all 453
all 454
= 4 32
imp 456 9
all 457
imp 458 9
s 2
s 460
= 461 0
= 3 5
imp 462 463
= 325 461
imp 465 9
all 466
imp 467 9
= 31 461
imp 469 9
all 470
imp 471 9
* 461 3
+ 473 5
= 474 13
imp 475 9
all 476
imp 477 9
imp 478 9
imp 472 479
imp 480 9
imp 468 481
imp 482 9
imp 464 483
imp 484 9
= 3 460
imp 485 486
imp 365 487
imp 459 488
all 489
all 490
all 491
= 32 310
imp 493 9
all 494
imp 495 9
+ 460 3
= 497 32
imp 498 9
all 499
imp 500 9
= 460 0
imp 502 463
= 325 460
imp 504 9
all 505
imp 506 9
= 31 460
imp 508 9
all 509
imp 510 9
* 460 3
+ 512 5
= 513 13
imp 514 9
all 515
imp 516 9
imp 517 9
imp 511 518
imp 519 9
imp 507 520
imp 521 9
imp 503 522
imp 523 9
= 3 1
imp 524 525
imp 365 526
imp 501 527
imp 496 528
all 529
all 530
all 531
s 461
s 533
s 534
s 535
= 536 0
imp 537 463
= 325 536
imp 539 9
all 540
imp 541 9
= 31 536
imp 543 9
all 544
imp 545 9
* 536 3
+ 547 5
= 548 13
imp 549 9
all 550
imp 551 9
imp 552 9
imp 546 553
imp 554 9
imp 542 555
imp 556 9
imp 538 557
imp 558 9
= 3 535
imp 559 560
imp 365 561
imp 501 562
all 563
all 564
all 565
v n10
= 24 567
imp 568 9
all 569
imp 570 9
imp 571 133
all 572
all 573
s 366
+ 575 3
s 113
* 577 5
s 578
= 576 579
imp 580 9
all 581
imp 582 9
* 3 579
+ 584 366
= 13 585
imp 586 9
all 587
imp 588 9
imp 589 9
imp 583 590
imp 591 9
imp 592 9
imp 574 593
imp 594 9
imp 595 9
imp 22 596
imp 597 9
imp 598 9
all 599
imp 600 9
imp 601 9
all 602
imp 603 9
+ 177 3
= 605 579
imp 606 9
all 607
imp 608 9
+ 584 176
= 13 610
imp 611 9
all 612
imp 613 9
imp 614 9
imp 609 615
imp 616 9
imp 617 9
imp 574 618
imp 619 9
imp 620 9
imp 22 621
imp 622 9
imp 623 9
all 624
imp 625 9
imp 626 9
all 627
imp 628 9
= 13 0
imp 630 315
= 325 32
imp 632 9
all 633
imp 634 9
= 31 39
imp 636 9
all 637
imp 638 9
* 32 13
+ 640 3
= 641 39
imp 642 9
imp 639 643
imp 644 9
imp 645 9
all 646
imp 647 9
imp 635 648
imp 649 9
imp 631 650
imp 651 9
= 3 32
imp 630 653
= 31 32
imp 655 9
all 656
imp 657 9
* 32 3
+ 659 5
= 660 39
imp 661 9
all 662
imp 663 9
imp 664 9
imp 658 665
imp 666 9
imp 635 667
imp 668 9
imp 654 669
imp 670 9
* 25 5
+ 176 672
+ 32 13
* 25 3
+ 674 675
= 673 676
imp 677 9
all 678
imp 679 9
imp 680 9
all 681
imp 682 9
imp 671 683
imp 652 684
imp 629 685
imp 604 686
all 687
all 688
all 689
all 690
all 691
all 692
imp 693 9
imp 566 694
imp 695 9
imp 696 9
imp 532 697
imp 698 9
imp 699 9
imp 492 700
imp 701 9
imp 702 9
imp 455 703
imp 704 9
imp 705 9
imp 425 706
imp 707 9
imp 708 9
imp 409 709
imp 710 9
imp 711 9
imp 341 712
imp 713 9
imp 714 9
imp 324 715
imp 716 9
imp 717 9
imp 281 718
imp 719 9
imp 720 9
imp 247 721
imp 722 9
imp 723 9
imp 226 724
imp 725 9
imp 726 9
imp 215 727
imp 728 9
imp 729 9
imp 107 730
imp 731 9"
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
s 51
+ 221 1
* 51 5
s 223
= 222 224
imp 225 89
all 226
imp 227 89
* 1 224
+ 229 51
= 17 230
imp 231 89
all 232
imp 233 89
imp 234 89
imp 228 235
imp 236 89
= 174 0
imp 238 89
all 239
imp 240 89
* 173 117
s 242
= 7 243
imp 244 89
all 245
imp 246 89
* 1 243
+ 248 5
= 132 249
imp 250 89
all 251
imp 252 89
imp 253 89
imp 247 254
imp 255 89
v n5
* 5 257
s 258
+ 259 1
s 173
* 261 117
s 262
= 260 263
imp 264 89
all 265
imp 266 89
* 1 263
+ 268 258
= 132 269
imp 270 89
all 271
imp 272 89
imp 273 89
imp 267 274
imp 275 89
imp 256 276
imp 241 277
all 278
all 279
imp 237 89
imp 280 281
imp 282 89
imp 283 89
imp 237 284
imp 285 89
imp 286 89
all 287
imp 288 89
imp 289 89
all 290
imp 291 89
all 292
+ 51 1
= 294 6
imp 295 89
all 296
imp 297 89
all 298
= 294 17
imp 300 89
all 301
imp 302 89
= 294 5
imp 304 89
all 305
imp 306 89
= 294 69
imp 308 89
all 309
imp 310 89
imp 307 311
imp 303 312
all 313
all 314
* 117 1
= 316 17
imp 317 89
all 318
imp 319 89
= 316 69
imp 321 89
all 322
imp 323 89
imp 320 324
all 325
all 326
all 327
imp 178 113
all 329
all 330
= 25 69
imp 332 89
all 333
imp 334 89
imp 307 335
all 336
all 337
= 8 117
imp 339 89
all 340
imp 341 89
= 59 17
imp 343 89
all 344
imp 345 89
imp 342 346
imp 307 347
all 348
imp 126 89
imp 349 350
imp 351 89
imp 352 89
imp 307 353
imp 354 89
imp 355 89
all 356
imp 357 89
all 358
all 359
s 117
= 7 361
imp 362 89
all 363
imp 364 89
* 361 1
+ 366 5
= 367 17
imp 368 89
all 369
imp 370 89
imp 371 89
imp 365 372
imp 373 89
imp 374 89
all 375
imp 376 89
all 377
all 378
* 243 1
+ 380 5
= 381 132
imp 382 89
all 383
imp 384 89
imp 385 89
imp 247 386
imp 387 89
imp 388 256
all 389
all 390
all 391
all 392
imp 256 89
all 394
imp 395 89
all 396
all 397
all 398
imp 307 202
all 400
* 5 5
* 5 402
s 403
= 58 404
imp 405 89
all 406
imp 407 89
imp 307 408
all 409
* 117 17
* 411 59
* 153 70
= 412 413
all 414
all 415
all 416
all 417
= 294 132
imp 419 89
all 420
imp 421 89
= 8 132
imp 423 89
all 424
imp 425 89
= 59 257
imp 427 89
all 428
imp 429 89
imp 426 430
imp 307 431
all 432
= 25 117
imp 434 89
all 435
imp 436 89
= 7 17
imp 438 89
all 439
imp 440 89
* 173 257
s 442
* 443 5
* 361 257
s 445
* 446 1
s 447
= 444 448
imp 449 89
all 450
imp 451 89
imp 452 89
all 453
imp 454 89
imp 441 455
imp 437 456
imp 433 457
imp 422 458
all 459
all 460
all 461
all 462
s 70
* 5 464
+ 465 1
* 17 466
s 467
s 69
* 469 464
= 468 470
all 471
all 472
all 473
= 59 117
imp 475 89
all 476
imp 477 89
imp 209 478
imp 307 479
all 480
= 7 117
imp 482 89
all 483
imp 484 89
* 6 132
s 486
* 487 1
* 361 132
s 489
* 490 17
s 491
= 488 492
imp 493 89
all 494
imp 495 89
imp 485 496
all 497
imp 498 89
all 499
imp 500 89
imp 481 501
imp 303 502
all 503
all 504
s 366
+ 411 5
* 506 507
+ 17 508
* 1 507
+ 510 17
* 511 361
+ 512 5
= 509 513
all 514
all 515
all 516
all 517
= 174 490
imp 519 89
all 520
imp 521 89
* 1 490
+ 523 17
= 257 524
imp 525 89
all 526
imp 527 89
imp 528 89
imp 522 529
imp 530 89
* 490 1
= 532 5
imp 533 89
all 534
imp 535 89
+ 257 5
= 537 524
imp 538 89
all 539
imp 540 89
imp 541 89
imp 522 542
imp 543 89
imp 536 544
imp 531 545
all 546
all 547
all 548
all 549
all 550
= 294 117
imp 552 89
all 553
imp 554 89
= 59 132
imp 556 89
all 557
imp 558 89
imp 342 559
imp 307 560
all 561
= 5 524
imp 563 89
all 564
imp 565 89
imp 566 89
imp 522 567
imp 568 89
= 174 257
imp 570 89
all 571
imp 572 89
v n6
* 173 574
s 575
= 7 576
imp 577 89
all 578
imp 579 89
v n7
* 1 576
+ 582 5
= 581 583
imp 584 89
all 585
imp 586 89
imp 587 89
imp 580 588
imp 589 89
= 117 583
imp 591 89
all 592
imp 593 89
imp 594 89
imp 580 595
imp 596 89
imp 590 597
imp 573 598
all 599
all 600
imp 601 89
imp 569 602
imp 603 89
imp 604 89
all 605
imp 606 89
imp 342 607
imp 562 608
imp 555 609
all 610
all 611
all 612
all 613
imp 256 426
all 615
all 616
all 617
all 618
imp 205 441
all 620
all 621
s 132
+ 623 1
s 257
= 624 625
imp 626 89
all 627
imp 628 89
* 623 5
+ 630 117
= 631 257
* 623 1
+ 633 17
= 634 257
imp 635 209
imp 632 636
imp 629 637
all 638
all 639
all 640
all 641
all 642
all 643
= 174 361
imp 645 89
all 646
imp 647 89
+ 366 17
= 649 132
imp 650 89
all 651
imp 652 89
imp 653 89
imp 648 654
imp 655 89
= 367 132
imp 657 89
all 658
imp 659 89
imp 660 89
imp 365 661
imp 662 89
imp 663 109
imp 656 664
all 665
all 666
all 667
all 668
imp 256 388
all 670
all 671
all 672
all 673
= 7 490
imp 675 89
all 676
imp 677 89
+ 523 5
= 257 679
imp 680 89
all 681
imp 682 89
imp 683 89
imp 678 684
imp 685 89
imp 686 109
imp 531 687
all 688
all 689
all 690
all 691
all 692
= 133 5
imp 694 89
all 695
imp 696 89
* 173 132
s 698
= 7 699
imp 700 89
all 701
imp 702 89
* 1 699
+ 704 5
= 117 705
imp 706 89
all 707
imp 708 89
imp 709 89
imp 703 710
imp 711 89
imp 590 712
imp 573 713
all 714
all 715
imp 716 89
all 717
imp 718 89
imp 697 719
imp 349 720
imp 307 721
all 722
all 723
all 724
all 725
+ 361 1
s 630
= 727 728
imp 729 89
all 730
imp 731 89
* 1 728
+ 733 117
= 17 734
imp 735 89
all 736
imp 737 89
imp 738 89
imp 732 739
imp 740 89
= 174 574
imp 742 89
all 743
imp 744 89
* 173 581
s 746
= 7 747
imp 748 89
all 749
imp 750 89
v n8
* 1 747
+ 753 5
= 752 754
imp 755 89
all 756
imp 757 89
imp 758 89
imp 751 759
imp 760 89
imp 761 256
imp 745 762
all 763
all 764
imp 765 89
imp 741 766
imp 767 89
imp 768 89
all 769
imp 770 89
imp 771 89
all 772
imp 773 89
all 774
all 775
all 776
all 777
* 173 752
s 779
= 7 780
imp 781 89
all 782
imp 783 89
v n9
* 1 780
+ 786 5
= 785 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 784 792
imp 793 89
imp 794 590
imp 573 795
all 796
all 797
= 174 117
imp 799 89
all 800
imp 801 89
= 257 705
imp 803 89
all 804
imp 805 89
imp 806 89
imp 703 807
imp 808 89
imp 809 590
imp 802 810
imp 798 811
all 812
all 813
all 814
all 815
all 816
all 817
all 818
* 5 581
s 820
+ 821 1
= 822 263
imp 823 89
all 824
imp 825 89
+ 268 820
= 132 827
imp 828 89
all 829
imp 830 89
imp 831 89
imp 826 832
imp 833 89
imp 256 834
imp 745 835
all 836
all 837
imp 741 89
imp 838 839
imp 840 89
imp 841 89
imp 237 842
imp 843 89
imp 844 89
all 845
imp 846 89
imp 847 89
all 848
imp 849 89
s 574
= 174 851
imp 852 89
all 853
imp 854 89
imp 855 835
all 856
all 857
* 117 257
s 859
+ 860 1
s 623
* 862 5
s 863
= 861 864
imp 865 89
all 866
imp 867 89
* 1 864
+ 869 859
= 17 870
imp 871 89
all 872
imp 873 89
imp 874 89
imp 868 875
imp 876 89
imp 877 89
imp 858 878
imp 879 89
imp 880 89
imp 237 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 850 889
all 890
all 891
all 892
imp 850 89
all 894
imp 895 89
all 896
all 897
= 624 117
imp 899 89
all 900
imp 901 89
s 151
+ 903 1
= 904 153
imp 905 89
all 906
imp 907 89
imp 113 908
imp 303 909
imp 902 910
all 911
all 912
all 913
all 914
* 5 574
s 916
+ 917 1
= 918 263
imp 919 89
all 920
imp 921 89
+ 268 916
= 132 923
imp 924 89
all 925
imp 926 89
imp 927 89
imp 922 928
imp 929 89
imp 256 930
imp 241 931
all 932
all 933
= 727 224
imp 935 89
all 936
imp 937 89
+ 229 117
= 17 939
imp 940 89
all 941
imp 942 89
imp 943 89
imp 938 944
imp 945 89
imp 946 89
imp 934 947
imp 948 89
imp 949 89
imp 237 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 955 89
all 956
imp 957 89
= 1 51
imp 958 959
all 960
all 961
= 727 864
imp 963 89
all 964
imp 965 89
+ 869 117
= 17 967
imp 968 89
all 969
imp 970 89
imp 971 89
imp 966 972
imp 973 89
imp 974 89
imp 858 975
imp 976 89
imp 977 89
imp 237 978
imp 979 89
imp 980 89
all 981
imp 982 89
imp 983 89
all 984
imp 985 89
= 174 581
imp 987 89
all 988
imp 989 89
* 5 752
s 991
+ 992 1
= 993 263
imp 994 89
all 995
imp 996 89
+ 268 991
= 132 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 997 1003
imp 1004 89
imp 256 1005
imp 990 1006
all 1007
all 1008
* 625 5
s 1010
= 727 1011
imp 1012 89
all 1013
imp 1014 89
* 1 1011
+ 1016 117
= 17 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 1015 1022
imp 1023 89
imp 1024 89
imp 1009 1025
imp 1026 89
imp 1027 89
imp 237 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
* 1 117
= 5 1037
imp 1038 89
imp 1036 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 986 1044
all 1045
all 1046
all 1047
imp 850 307
all 1049
all 1050
imp 307 1051
all 1052
= 70 5
imp 1054 89
all 1055
imp 1056 89
imp 197 113
imp 1057 1058
all 1059
all 1060
= 624 1011
imp 1062 89
all 1063
imp 1064 89
+ 1016 132
= 17 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1065 1071
imp 1072 89
imp 1073 89
imp 1009 1074
imp 1075 89
imp 1076 89
imp 237 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
imp 1036 109
imp 1085 1086
all 1087
all 1088
all 1089
all 1090
* 5 785
s 1092
+ 1093 1
= 1094 263
imp 1095 89
all 1096
imp 1097 89
+ 268 1092
= 132 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1098 1104
imp 1105 89
imp 256 1106
imp 745 1107
all 1108
all 1109
imp 1110 839
imp 1111 89
imp 1112 89
imp 237 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
+ 752 574
= 174 1122
imp 1123 89
all 1124
imp 1125 89
imp 1126 1107
all 1127
all 1128
* 257 117
s 1130
+ 1131 1
+ 574 132
s 1133
* 1134 5
s 1135
= 1132 1136
imp 1137 89
all 1138
imp 1139 89
* 1 1136
+ 1141 1130
= 17 1142
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
imp 1140 1147
imp 1148 89
imp 1149 89
imp 1129 1150
imp 1151 89
imp 1152 89
imp 237 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1121 1161
all 1162
all 1163
imp 850 1164
all 1165
all 1166
all 1167
= 174 752
imp 1169 89
all 1170
imp 1171 89
imp 1172 1107
all 1173
all 1174
* 851 5
s 1176
= 624 1177
imp 1178 89
all 1179
imp 1180 89
* 1 1177
+ 1182 132
= 17 1183
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
imp 1181 1188
imp 1189 89
imp 1190 89
imp 1175 1191
imp 1192 89
imp 1193 89
imp 237 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 990 1107
all 1203
all 1204
imp 1205 1025
imp 1206 89
imp 1207 89
imp 237 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1216 1057
imp 1202 1217
imp 137 1218
all 1219
all 1220
all 1221
all 1222
all 1223
= 294 257
imp 1225 89
all 1226
imp 1227 89
imp 1216 113
imp 1202 1229
imp 137 1230
imp 1228 1231
all 1232
all 1233
all 1234
all 1235
all 1236
= 222 257
imp 1238 89
all 1239
imp 1240 89
imp 1216 191
imp 1202 1242
imp 902 1243
imp 1241 1244
all 1245
all 1246
all 1247
all 1248
all 1249
* 5 221
s 1251
+ 1252 1
= 1253 263
imp 1254 89
all 1255
imp 1256 89
+ 268 1251
= 132 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 1257 1263
imp 1264 89
imp 256 1265
imp 1172 1266
all 1267
all 1268
+ 862 1
= 1270 1177
imp 1271 89
all 1272
imp 1273 89
+ 1182 623
= 17 1275
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 1274 1280
imp 1281 89
imp 1282 89
imp 1269 1283
imp 1284 89
imp 1285 89
imp 237 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 990 1266
all 1295
all 1296
s 361
+ 1298 1
= 1299 1011
imp 1300 89
all 1301
imp 1302 89
+ 1016 361
= 17 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1303 1309
imp 1310 89
imp 1311 89
imp 1297 1312
imp 1313 89
imp 1314 89
imp 237 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 191
imp 1294 1324
imp 902 1325
all 1326
all 1327
all 1328
all 1329
imp 1323 113
imp 1294 1331
imp 137 1332
all 1333
all 1334
all 1335
all 1336
imp 191 902
imp 902 191
imp 1339 89
imp 1338 1340
imp 1341 89
imp 1323 1342
imp 1294 1343
all 1344
all 1345
all 1346
all 1347
imp 191 89
imp 1349 209
all 1350
all 1351
imp 113 137
imp 137 113
imp 1354 89
imp 1353 1355
imp 1356 89
imp 1323 1357
imp 1294 1358
all 1359
all 1360
all 1361
all 1362
imp 241 1266
all 1364
all 1365
= 1299 224
imp 1367 89
all 1368
imp 1369 89
+ 229 361
= 17 1371
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
imp 1370 1376
imp 1377 89
imp 1378 89
imp 1366 1379
imp 1380 89
imp 1381 89
imp 237 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 1390 196
all 1391
+ 69 1
= 1393 117
imp 1394 89
imp 485 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 307 1403
all 1404
all 1405
= 17 0
= 5 0
imp 1407 1408
= 7 132
imp 1410 89
all 1411
imp 1412 89
+ 411 1
= 1414 132
imp 1415 89
imp 1413 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 555 1421
imp 1422 89
imp 1409 1423
imp 1424 89
imp 1397 1425
all 1426
all 1427
all 1428
all 1429
imp 1408 196
imp 303 1400
imp 1432 89
imp 1431 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
all 1438
all 1439
= 1 117
imp 1407 1441
+ 316 5
= 1443 132
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
imp 485 1448
imp 1449 89
imp 555 1450
imp 1451 89
imp 1442 1452
imp 1453 89
imp 1397 1454
all 1455
all 1456
all 1457
all 1458
= 1 17
imp 1408 1460
+ 70 5
= 1462 117
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
imp 441 1467
imp 1468 89
imp 303 1469
imp 1470 89
imp 1461 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
all 1476
all 1477
= 221 0
= 1 5
imp 1479 1480
= 294 221
imp 1482 89
all 1483
imp 1484 89
= 7 221
imp 1486 89
all 1487
imp 1488 89
* 221 1
+ 1490 5
= 1491 17
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 1489 1496
imp 1497 89
imp 1485 1498
imp 1499 89
imp 1481 1500
imp 1501 89
imp 197 959
imp 1502 1503
all 1504
all 1505
+ 1 1
= 5 1507
imp 1508 89
all 1509
imp 1510 89
= 1490 5
imp 1512 89
all 1513
imp 1514 89
imp 1511 1515
imp 1515 1511
imp 1517 89
imp 1516 1518
imp 1519 89
all 1520
= 8 0
imp 1522 89
all 1523
imp 1524 89
imp 1525 196
all 1526
= 316 18
imp 1528 89
all 1529
imp 1530 89
= 316 5
imp 1532 89
all 1533
imp 1534 89
imp 1531 1535
imp 320 1536
all 1537
all 1538
all 1539
imp 1531 320
imp 1535 1541
all 1542
all 1543
all 1544
+ 17 153
+ 0 316
= 1546 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 1554 1057
all 1555
all 1556
* 132 5
+ 117 1558
* 132 1
+ 17 1560
= 1559 1561
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
+ 17 1558
+ 117 1560
= 1569 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1568 1577
all 1578
all 1579
all 1580
= 727 257
imp 1582 89
all 1583
imp 1584 89
* 132 117
+ 1586 17
= 1587 257
imp 1588 89
imp 1585 1589
imp 1590 89
= 7 257
imp 1592 89
all 1593
imp 1594 89
+ 1558 1
= 1596 257
imp 1597 89
imp 1595 1598
imp 1599 89
= 117 5
= 17 1
imp 1602 89
imp 1601 1603
imp 1604 89
imp 1600 1605
imp 1591 1606
all 1607
all 1608
all 1609
all 1610
all 1611
all 1612
imp 1454 1397
imp 1425 1614
imp 555 1615
all 1616
all 1617
all 1618
all 1619
imp 1454 1394
imp 1425 1621
all 1622
all 1623
all 1624
all 1625
+ 132 316
= 1546 1627
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1473 1634
all 1635
all 1636
all 1637
+ 17 132
* 257 5
+ 1639 1640
+ 17 117
* 257 1
+ 1642 1643
= 1641 1644
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
+ 132 1640
+ 117 1643
= 1652 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1651 1660
all 1661
all 1662
all 1663
all 1664
imp 1660 1651
all 1666
all 1667
all 1668
all 1669
imp 1057 1554
all 1671
all 1672
+ 117 17
+ 1674 1560
= 1559 1675
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 1535
imp 1535 1682
imp 1684 89
imp 1683 1685
imp 1686 89
all 1687
all 1688
all 1689
+ 1642 1
= 1691 5
imp 1692 89
all 1693
imp 1694 89
imp 191 1695
imp 1568 1696
all 1697
all 1698
all 1699
+ 5 117
= 174 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 113
imp 1568 1706
all 1707
all 1708
all 1709
imp 485 109
imp 802 1711
imp 1568 1712
all 1713
all 1714
all 1715
+ 117 1640
+ 17 1643
= 1717 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
= 1652 1718
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1725 1732
imp 1660 1733
all 1734
all 1735
all 1736
all 1737
+ 17 316
= 1546 1739
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
all 1746
all 1747
* 0 5
+ 117 1749
+ 17 48
= 1750 1751
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1758 109
imp 109 1758
imp 1760 89
imp 1759 1761
imp 1762 89
all 1763
all 1764
= 132 0
= 5 117
imp 1766 1767
+ 1643 17
= 1769 132
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
imp 573 1774
imp 1775 89
imp 1228 1776
imp 1777 89
imp 1768 1778
imp 1779 89
imp 1766 1460
+ 1643 5
= 1782 117
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
imp 1595 1787
imp 1788 89
imp 1228 1789
imp 1790 89
imp 1781 1791
imp 1792 89
* 574 5
+ 257 1794
* 574 1
+ 132 1796
= 1795 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 109
imp 109 1804
imp 1806 89
imp 1805 1807
imp 1808 89
imp 1793 1809
imp 1780 1810
all 1811
all 1812
all 1813
all 1814
all 1815
imp 1407 1767
+ 316 17
= 1818 132
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
imp 802 1823
imp 1824 89
imp 555 1825
imp 1826 89
imp 1817 1827
imp 1828 89
imp 1454 109
imp 1829 1830
all 1831
all 1832
all 1833
all 1834
= 1462 0
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 441 1840
imp 1841 89
imp 303 1842
imp 1843 89
imp 1431 1844
imp 1845 89
imp 1846 196
all 1847
all 1848
= 70 117
imp 1850 89
all 1851
imp 1852 89
imp 196 1853
imp 1853 196
imp 1855 89
imp 1854 1856
imp 1857 89
imp 1473 1858
all 1859
all 1860
all 1861
+ 132 69
+ 117 70
= 1863 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1408 1441
= 1462 132
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
imp 441 1877
imp 1878 89
imp 303 1879
imp 1880 89
imp 1872 1881
imp 1882 89
imp 1883 1460
all 1884
imp 191 1885
imp 1871 1886
all 1887
all 1888
all 1889
imp 1502 196
all 1891
imp 1511 1892
imp 1892 1511
imp 1894 89
imp 1893 1895
imp 1896 89
all 1897
imp 1511 89
imp 1502 959
all 1900
imp 1899 1901
imp 1901 1899
imp 1903 89
imp 1902 1904
imp 1905 89
all 1906
* 221 5
+ 1908 51
= 1490 1909
imp 1910 89
all 1911
all 1912
imp 1912 89
imp 1914 89
all 1915
= 1909 1507
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
all 1921
+ 1490 51
= 5 1923
imp 1924 89
all 1925
imp 1926 89
imp 1899 1927
imp 1927 1899
imp 1929 89
imp 1928 1930
imp 1931 89
all 1932
= 0 1923
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
imp 745 1266
all 1939
all 1940
= 1299 728
imp 1942 89
all 1943
imp 1944 89
+ 733 361
= 17 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
imp 1945 1951
imp 1952 89
imp 1953 89
imp 1941 1954
imp 1955 89
imp 1956 89
imp 237 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1408 89
imp 1927 1966
imp 1966 1927
imp 1968 89
imp 1967 1969
imp 1970 89
imp 1965 1971
all 1972
all 1973
imp 307 303
imp 303 307
imp 1976 89
imp 1975 1977
imp 1978 89
imp 1965 1979
all 1980
all 1981
s 581
= 174 1983
imp 1984 89
all 1985
imp 1986 89
imp 1987 1006
all 1988
all 1989
s 625
* 1991 5
s 1992
= 727 1993
imp 1994 89
all 1995
imp 1996 89
* 1 1993
+ 1998 117
= 17 1999
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
imp 1997 2004
imp 2005 89
imp 2006 89
imp 1990 2007
imp 2008 89
imp 2009 89
imp 237 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
* 5 117
= 1 2019
imp 2018 2020
imp 1085 2021
all 2022
all 2023
all 2024
all 2025
= 1270 1011
imp 2027 89
all 2028
imp 2029 89
+ 1016 623
= 17 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2030 2036
imp 2037 89
imp 2038 89
imp 1297 2039
imp 2040 89
imp 2041 89
imp 237 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 1987 1266
all 2051
all 2052
= 1299 1993
imp 2054 89
all 2055
imp 2056 89
+ 1998 361
= 17 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
imp 2057 2063
imp 2064 89
imp 2065 89
imp 2053 2066
imp 2067 89
imp 2068 89
imp 237 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
= 1 1909
imp 2077 2078
imp 2050 2079
all 2080
all 2081
all 2082
= 174 51
imp 2084 89
all 2085
imp 2086 89
imp 2087 277
all 2088
all 2089
s 1908
= 727 2091
imp 2092 89
all 2093
imp 2094 89
* 1 2091
+ 2096 117
= 17 2097
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 2095 2102
imp 2103 89
imp 2104 89
imp 2090 2105
imp 2106 89
imp 2107 89
imp 237 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
all 2116
= 222 5
imp 2118 89
all 2119
imp 2120 89
= 222 17
imp 2122 89
all 2123
imp 2124 89
imp 2121 2125
imp 2125 2121
imp 2127 89
imp 2126 2128
imp 2129 89
imp 1965 2130
all 2131
all 2132
imp 1297 1025
imp 2134 89
imp 2135 89
imp 237 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
= 6 1
imp 2144 2145
imp 2050 2146
all 2147
all 2148
all 2149
= 222 117
imp 2151 89
all 2152
imp 2153 89
s 221
s 2155
= 2156 0
imp 2157 1480
= 294 2156
imp 2159 89
all 2160
imp 2161 89
= 7 2156
imp 2163 89
all 2164
imp 2165 89
* 2156 1
+ 2167 5
= 2168 17
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
imp 2166 2173
imp 2174 89
imp 2162 2175
imp 2176 89
imp 2158 2177
imp 2178 89
= 1 2155
imp 2179 2180
imp 2050 2181
imp 2154 2182
all 2183
all 2184
all 2185
+ 138 1640
+ 1674 1643
= 2187 2188
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 1660
all 2196
all 2197
all 2198
all 2199
* 752 574
= 174 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 1107
all 2206
all 2207
* 574 132
s 2209
* 2210 5
s 2211
= 727 2212
imp 2213 89
all 2214
imp 2215 89
* 1 2212
+ 2217 117
= 17 2218
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
imp 2216 2223
imp 2224 89
imp 2225 89
imp 2208 2226
imp 2227 89
imp 2228 89
imp 237 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 850 2237
all 2238
all 2239
imp 850 2240
all 2241
all 2242
all 2243
+ 151 1640
+ 411 1643
= 2245 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 1660 2253
all 2254
all 2255
all 2256
all 2257
* 17 132
+ 2259 1640
* 17 117
+ 2261 1643
= 2260 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 1660 2269
all 2270
all 2271
all 2272
all 2273
+ 117 1794
+ 17 1796
= 2275 2276
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
+ 1130 1794
+ 151 1796
= 2284 2285
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2283 2292
imp 1804 2293
all 2294
all 2295
all 2296
all 2297
all 2298
* 5 2156
s 2300
+ 2301 1
= 2302 263
imp 2303 89
all 2304
imp 2305 89
+ 268 2300
= 132 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2306 2312
imp 2313 89
imp 256 2314
imp 745 2315
all 2316
all 2317
imp 2318 839
imp 2319 89
imp 2320 89
imp 237 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
* 2155 5
+ 17 2330
* 2155 1
+ 51 2332
= 2331 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2329 2340
all 2341
all 2342
= 117 1923
imp 2344 89
all 2345
imp 2346 89
+ 2155 1
= 2348 117
imp 2349 89
all 2350
imp 2351 89
= 2155 0
imp 2353 1480
= 294 2155
imp 2355 89
all 2356
imp 2357 89
= 7 2155
imp 2359 89
all 2360
imp 2361 89
+ 2332 5
= 2363 17
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
imp 2362 2368
imp 2369 89
imp 2358 2370
imp 2371 89
imp 2354 2372
imp 2373 89
imp 2374 959
imp 2050 2375
imp 2352 2376
imp 2347 2377
all 2378
all 2379
all 2380
s 2156
s 2382
s 2383
s 2384
= 2385 0
imp 2386 1480
= 294 2385
imp 2388 89
all 2389
imp 2390 89
= 7 2385
imp 2392 89
all 2393
imp 2394 89
* 2385 1
+ 2396 5
= 2397 17
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 2395 2402
imp 2403 89
imp 2391 2404
imp 2405 89
imp 2387 2406
imp 2407 89
= 1 2384
imp 2408 2409
imp 2050 2410
imp 2352 2411
all 2412
all 2413
all 2414
v n10
= 174 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 1266
all 2421
all 2422
s 1983
+ 2424 1
s 752
* 2426 5
s 2427
= 2425 2428
imp 2429 89
all 2430
imp 2431 89
* 1 2428
+ 2433 1983
= 17 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2432 2439
imp 2440 89
imp 2441 89
imp 2423 2442
imp 2443 89
imp 2444 89
imp 237 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
+ 625 1
= 2454 2428
imp 2455 89
all 2456
imp 2457 89
+ 2433 257
= 17 2459
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
imp 2458 2464
imp 2465 89
imp 2466 89
imp 2423 2467
imp 2468 89
imp 2469 89
imp 237 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
+ 1674 1796
= 1795 2479
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 1454 2486
imp 1425 2487
imp 2478 2488
imp 2453 2489
all 2490
all 2491
all 2492
all 2493
all 2494
all 2495
imp 2496 89
imp 2415 2497
imp 2498 89
imp 2499 89
imp 2381 2500
imp 2501 89
imp 2502 89
imp 2186 2503
imp 2504 89
imp 2505 89
imp 2150 2506
imp 2507 89
imp 2508 89
imp 2133 2509
imp 2510 89
imp 2511 89
imp 2083 2512
imp 2513 89
imp 2514 89
imp 1982 2515
imp 2516 89
imp 2517 89
imp 1974 2518
imp 2519 89
imp 2520 89
imp 1392 2521
imp 2522 89
imp 2523 89
imp 1363 2524
imp 2525 89
imp 2526 89
imp 1348 2527
imp 2528 89
imp 2529 89
imp 1330 2530
imp 2531 89
hyp
mp 898 2533 2533
mp 1330 2533 2533
mp 1348 2533 2533
mp 1363 2533 2533
mp 1392 2533 2533
mp 1974 2533 2533
mp 1982 2533 2533
mp 2083 2533 2533
mp 2133 2533 2533
mp 2150 2533 2533
mp 2186 2533 2533
mp 2381 2533 2533
mp 2415 2533 2533
mp 2496 2546 2533
intro 2547
mp 2499 2545 2548
intro 2549
mp 2502 2544 2550
intro 2551
mp 2505 2543 2552
intro 2553
mp 2508 2542 2554
intro 2555
mp 2511 2541 2556
intro 2557
mp 2514 2540 2558
intro 2559
mp 2517 2539 2560
intro 2561
mp 2520 2538 2562
intro 2563
mp 2523 2537 2564
intro 2565
mp 2526 2536 2566
intro 2567
mp 2529 2535 2568
intro 2569
mp 2532 2534 2570
intro 2571
intro 2572
* 257 0
+ 132 2574
+ 18 1643
= 2575 2576
imp 2577 89
all 2578
imp 2579 89
spec 2484 0 2533
* 132 0
+ 117 2582
+ 8 1558
= 2583 2584
spec 2578 5 2533
= 2575 1
= 132 1
= 507 1
+ 630 1
* 625 17
+ 2591 5
= 2592 1
* 5 132
+ 5 2594
+ 1 2595
* 257 17
+ 18 2597
= 1 2598
= 2598 1
+ 13 2594
+ 5 17
+ 2602 1
= 2603 31
spec 23 1 2533
spec 22 5 2605
spec 2604 2594 2606
+ 13 1558
+ 2602 2597
= 2609 2603
* 1 257
= 1643 2611
spec 66 132 2533
spec 2612 5 2613
refl 2608
law 2615
subst 2610 1558 2594 2614 2616
+ 1 2597
= 2598 2618
= 25 42
spec 15 5 2533
spec 2620 1 2621
refl 2584
law 2623
subst 2619 8 13 2622 2624
subst 2600 2608 2601 2617 2625
subst 2600 2601 2596 2607 2626
subst 2599 2584 2596 2627 2624
+ 2595 1
* 17 257
+ 17 2630
+ 2631 5
= 2632 1
+ 1 2594
+ 5 2634
+ 117 8
+ 5 118
= 2636 2637
all 2638
spec 34 5 2533
spec 2639 1 2640
spec 32 2594 2641
+ 2594 1
+ 5 2643
+ 2630 5
+ 17 2645
= 2646 25
+ 2630 1
+ 1 2630
= 2648 2649
spec 15 2594 2533
spec 2650 1 2651
refl 2644
law 2653
subst 2647 2643 2634 2652 2654
+ 2631 1
+ 17 2648
= 2656 2657
= 164 2636
all 2659
spec 23 5 2533
spec 2660 2594 2661
spec 2658 1 2662
subst 2633 2644 2635 2655 2663
subst 2633 2635 2596 2642 2664
= 2592 13
= 2591 1
+ 51 132
* 2668 5
+ 51 257
* 2670 17
= 2671 1
+ 223 1558
* 51 17
+ 2674 2597
= 2675 1
+ 5 1558
+ 17 2597
= 2678 25
refl 2677
law 2680
subst 2679 1558 2594 2614 2681
= 2675 2618
spec 56 5 2533
refl 2673
law 2685
subst 2683 223 5 2684 2686
subst 2676 2677 2595 2682 2687
* 2670 1
+ 55 1643
= 2689 2690
+ 51 5
* 2692 1
+ 55 59
= 2693 2694
all 2695
spec 80 51 2533
spec 2696 132 2697
spec 2691 5 2698
subst 2672 2673 2595 2688 2699
* 1 17
= 2591 2701
= 625 1
+ 132 51
+ 257 1
+ 1 257
= 2705 2706
spec 15 132 2533
spec 2707 51 2708
+ 257 51
= 1 2710
= 2710 1
+ 132 0
s 2713
+ 257 0
s 2715
= 2716 198
add0 132
law 2718
refl 2714
law 2720
subst 2717 2713 132 2719 2721
addS 132 0
law 2723
subst 2712 2714 623 2722 2724
refl 2704
law 2726
subst 2711 2704 623 2725 2727
subst 2703 2704 2668 2709 2728
refl 630
law 2730
subst 2702 623 2668 2729 2731
subst 2667 2669 2595 2700 2732
refl 2590
law 2734
subst 2666 630 2595 2733 2735
subst 2593 2629 2596 2665 2736
subst 2593 2596 2584 2628 2737
+ 2701 5
= 507 2739
v n11
= 174 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 1266
all 2746
all 2747
+ 851 1
s 785
* 2750 5
s 2751
= 2749 2752
imp 2753 89
all 2754
imp 2755 89
* 1 2752
+ 2757 574
= 17 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2756 2763
imp 2764 89
imp 2765 89
imp 2748 2766
imp 2767 89
imp 2768 89
imp 237 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
= 727 2752
imp 2778 89
all 2779
imp 2780 89
+ 2757 117
= 17 2782
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
imp 2781 2787
imp 2788 89
imp 2789 89
imp 2748 2790
imp 2791 89
imp 2792 89
imp 237 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
= 117 1
imp 2801 2802
imp 2777 2803
v n12
= 174 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 1266
all 2810
all 2811
s 2416
* 2813 5
s 2814
= 624 2815
imp 2816 89
all 2817
imp 2818 89
* 1 2815
+ 2820 132
= 17 2821
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
imp 2819 2826
imp 2827 89
imp 2828 89
imp 2812 2829
imp 2830 89
imp 2831 89
imp 237 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
= 727 2815
imp 2841 89
all 2842
imp 2843 89
+ 2820 117
= 17 2845
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
imp 2844 2850
imp 2851 89
imp 2852 89
imp 2812 2853
imp 2854 89
imp 2855 89
imp 237 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 109
imp 2840 2865
all 2866
imp 1297 1074
imp 2868 89
imp 2869 89
imp 237 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2144 109
imp 2878 2879
all 2880
all 2881
spec 1090 221 2533
spec 2882 257 2883
spec 2867 17 2884
spec 2804 623 2885
mp 2478 2886 2533
mp 2453 2887 2533
refl 1393
law 2889
subst 2740 17 623 2888 2890
subst 2589 2590 2584 2738 2891
= 1 507
= 117 0
imp 2894 1407
+ 1586 1
= 2896 257
imp 2897 89
imp 1595 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 422 2903
imp 2904 89
imp 2895 2905
imp 2906 89
= 1 132
imp 2894 2908
+ 1560 5
= 2910 257
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 1413 2915
imp 2916 89
imp 422 2917
imp 2918 89
imp 2909 2919
imp 2920 89
imp 2921 1415
imp 2907 2922
imp 1766 1408
= 7 574
imp 2925 89
all 2926
imp 2927 89
+ 2597 1
= 2929 574
imp 2930 89
imp 2928 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 1228 2936
imp 2937 89
imp 2924 2938
imp 2939 89
= 1 257
imp 1766 2941
= 1782 574
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 1595 2947
imp 2948 89
imp 1228 2949
imp 2950 89
imp 2942 2951
imp 2952 89
imp 2953 1597
imp 2940 2954
all 2955
= 1414 581
imp 2957 89
imp 1413 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 555 2963
imp 2964 89
imp 1409 2965
imp 2966 89
= 1 574
imp 1407 2968
= 1443 581
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 485 2974
imp 2975 89
imp 555 2976
imp 2977 89
imp 2969 2978
imp 2979 89
= 1393 574
imp 2980 2981
imp 2967 2982
all 2983
all 2984
spec 1625 117 2533
spec 2985 17 2986
spec 2956 5 2987
spec 2923 1 2988
mp 1425 2989 2533
mp 1454 2990 2533
subst 2893 1393 117 2991 2890
subst 2588 1393 2584 2892 2992
+ 117 0
add0 117
law 2995
= 2575 133
mul0 132
law 2998
refl 2583
law 3000
subst 2997 2582 0 2999 3001
subst 2587 2994 117 2996 3002
subst 2587 117 2584 2993 3003
mp 2585 2586 3004
intro 3005
mp 2580 2581 3006
intro 3007
intro 3008
intro 3009
intro 3010
intro 3011
gen 3012
gen 3013
gen 3014
gen 3015
gen 3016
gen 3017
mp 2496 2573 3018
intro 3019
= 2396 173
imp 3021 89
all 3022
= 174 2155
imp 3024 89
all 3025
imp 3026 89
imp 3027 1266
all 3028
all 3029
s 2385
+ 3031 1
* 2156 5
s 3033
= 3032 3034
imp 3035 89
all 3036
imp 3037 89
* 1 3034
+ 3039 2385
= 17 3040
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
imp 3038 3045
imp 3046 89
imp 3047 89
imp 3030 3048
imp 3049 89
imp 3050 89
imp 237 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
= 2348 132
imp 3060 89
all 3061
imp 3062 89
= 727 1177
imp 3064 89
all 3065
imp 3066 89
+ 1182 117
= 17 3068
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
imp 3067 3073
imp 3074 89
imp 3075 89
imp 1269 3076
imp 3077 89
imp 3078 89
imp 237 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
= 2396 5
imp 3088 89
all 3089
imp 3090 89
imp 3087 3091
imp 3059 3092
imp 3063 3093
= 2348 257
imp 3095 89
all 3096
imp 3097 89
= 624 3034
imp 3099 89
all 3100
imp 3101 89
+ 3039 132
= 17 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3102 3108
imp 3109 89
imp 3110 89
imp 3030 3111
imp 3112 89
imp 3113 89
imp 237 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
= 174 785
imp 3123 89
all 3124
imp 3125 89
imp 3126 1266
all 3127
all 3128
* 1983 5
s 3130
= 727 3131
imp 3132 89
all 3133
imp 3134 89
* 1 3131
+ 3136 117
= 17 3137
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 3135 3142
imp 3143 89
imp 3144 89
imp 3129 3145
imp 3146 89
imp 3147 89
imp 237 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 3156 1057
imp 3122 3157
imp 3098 3158
all 3159
imp 2144 1057
imp 3122 3161
imp 2352 3162
all 3163
all 3164
imp 1269 1191
imp 3166 89
imp 3167 89
imp 237 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 3161
imp 137 3177
all 3178
all 3179
all 3180
spec 1223 221 2533
spec 3181 2155 3182
spec 3165 17 3183
spec 3160 2385 3184
spec 3094 6 3185
mp 2352 3186 2533
= 727 3034
imp 3188 89
all 3189
imp 3190 89
+ 3039 117
= 17 3192
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
imp 3191 3197
imp 3198 89
imp 3199 89
imp 3030 3200
imp 3201 89
imp 3202 89
imp 237 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
* 2156 221
= 3212 1
+ 51 51
+ 51 3214
+ 51 3215
+ 51 3216
+ 51 3217
+ 51 3218
+ 51 3219
= 1 2385
= 2385 1
+ 3219 51
= 3223 1
+ 3218 51
+ 51 3225
= 3226 294
= 3225 1
+ 3217 51
+ 51 3229
= 3230 294
= 3229 1
+ 3216 51
+ 51 3233
= 3234 294
= 3233 1
+ 3215 51
+ 51 3237
= 3238 294
= 3237 1
+ 3214 51
+ 51 3241
= 3242 294
+ 3214 1
+ 51 294
= 3244 3245
+ 2692 1
+ 51 8
= 3247 3248
all 3249
spec 23 51 2533
spec 3250 51 3251
spec 3246 51 3252
refl 3242
law 3254
subst 3243 3241 3215 3253 3255
+ 3215 1
+ 51 3244
= 3257 3258
spec 3250 3214 3251
spec 3259 51 3260
subst 3240 3242 3216 3256 3261
refl 3238
law 3263
subst 3239 3237 3216 3262 3264
+ 3216 1
+ 51 3257
= 3266 3267
spec 3250 3215 3251
spec 3268 51 3269
subst 3236 3238 3217 3265 3270
refl 3234
law 3272
subst 3235 3233 3217 3271 3273
+ 3217 1
+ 51 3266
= 3275 3276
spec 3250 3216 3251
spec 3277 51 3278
subst 3232 3234 3218 3274 3279
refl 3230
law 3281
subst 3231 3229 3218 3280 3282
+ 3218 1
+ 51 3275
= 3284 3285
spec 3250 3217 3251
spec 3286 51 3287
subst 3228 3230 3219 3283 3288
refl 3226
law 3290
subst 3227 3225 3219 3289 3291
+ 3219 1
+ 51 3284
= 3293 3294
spec 3250 3218 3251
spec 3295 51 3296
subst 3224 3226 3220 3292 3297
s 3219
= 1 3223
+ 3219 0
s 3301
= 3302 198
add0 3219
law 3304
refl 3302
law 3306
subst 3303 3301 3219 3305 3307
addS 3219 0
law 3309
subst 3224 3302 3299 3308 3310
refl 3223
law 3312
subst 3300 3223 3299 3311 3313
= 2385 198
= 2384 1
s 3218
= 1 3225
+ 3218 0
s 3319
= 3320 198
add0 3218
law 3322
refl 3320
law 3324
subst 3321 3319 3218 3323 3325
addS 3218 0
law 3327
subst 3228 3320 3317 3326 3328
refl 3225
law 3330
subst 3318 3225 3317 3329 3331
= 2384 198
= 2383 1
s 3217
= 1 3229
+ 3217 0
s 3337
= 3338 198
add0 3217
law 3340
refl 3338
law 3342
subst 3339 3337 3217 3341 3343
addS 3217 0
law 3345
subst 3232 3338 3335 3344 3346
refl 3229
law 3348
subst 3336 3229 3335 3347 3349
= 2383 198
= 2382 1
s 3216
= 1 3233
+ 3216 0
s 3355
= 3356 198
add0 3216
law 3358
refl 3356
law 3360
subst 3357 3355 3216 3359 3361
addS 3216 0
law 3363
subst 3236 3356 3353 3362 3364
refl 3233
law 3366
subst 3354 3233 3353 3365 3367
= 2382 198
= 2156 1
s 3215
= 1 3237
+ 3215 0
s 3373
= 3374 198
add0 3215
law 3376
refl 3374
law 3378
subst 3375 3373 3215 3377 3379
addS 3215 0
law 3381
subst 3240 3374 3371 3380 3382
refl 3237
law 3384
subst 3372 3237 3371 3383 3385
= 2156 198
= 2155 1
s 3214
= 1 3241
= 3241 1
+ 3214 0
s 3392
= 3393 198
add0 3214
law 3395
refl 3393
law 3397
subst 3394 3392 3214 3396 3398
addS 3214 0
law 3400
subst 3391 3393 3389 3399 3401
refl 3241
law 3403
subst 3390 3241 3389 3402 3404
= 2155 198
= 1 3214
= 3214 1
+ 51 0
s 3409
= 3410 198
add0 51
law 3412
refl 3410
law 3414
subst 3411 3409 51 3413 3415
addS 51 0
law 3417
subst 3408 3410 221 3416 3418
refl 3214
law 3420
subst 3407 3214 221 3419 3421
refl 2155
law 3423
subst 3406 221 3214 3422 3424
subst 3388 3389 3241 3405 3425
subst 3388 3241 3215 3253 3426
refl 2156
law 3428
subst 3387 2155 3215 3427 3429
subst 3370 3371 3237 3386 3430
subst 3370 3237 3216 3262 3431
refl 2382
law 3433
subst 3369 2156 3216 3432 3434
subst 3352 3353 3233 3368 3435
subst 3352 3233 3217 3271 3436
refl 2383
law 3438
subst 3351 2382 3217 3437 3439
subst 3334 3335 3229 3350 3440
subst 3334 3229 3218 3280 3441
refl 2384
law 3443
subst 3333 2383 3218 3442 3444
subst 3316 3317 3225 3332 3445
subst 3316 3225 3219 3289 3446
refl 2385
law 3448
subst 3315 2384 3219 3447 3449
subst 3222 3299 3223 3314 3450
subst 3222 3223 3220 3298 3451
subst 3221 2385 3220 3452 3449
* 3216 3214
= 3454 1
+ 3214 3218
spec 3246 3218 3252
* 51 3214
* 3215 3214
+ 3458 3459
= 3460 1
+ 3214 3459
= 3462 3244
= 3459 1
+ 3214 3216
spec 3246 3216 3252
* 3214 3214
+ 3458 3467
= 3468 1
+ 3214 3467
= 3470 3244
= 3467 1
+ 3214 3214
spec 3246 3214 3252
+ 3458 3458
= 3475 1
+ 3214 3458
= 3477 3244
= 3458 1
* 51 51
+ 3480 3480
= 3481 1
+ 51 3480
= 3483 294
spec 56 51 2533
refl 3483
law 3486
subst 3484 3480 51 3485 3487
+ 1 3480
= 3481 3489
refl 3481
law 3491
subst 3490 3480 51 3485 3492
subst 3482 3483 3214 3488 3493
* 51 294
+ 3480 55
= 3495 3496
* 51 8
+ 223 55
= 3498 3499
all 3500
spec 74 51 2533
spec 3501 51 3502
spec 3497 51 3503
subst 3479 3481 3214 3494 3504
refl 3477
law 3506
subst 3478 3458 3214 3505 3507
+ 1 3458
= 3475 3509
refl 3475
law 3511
subst 3510 3458 3214 3505 3512
subst 3476 3477 3473 3508 3513
* 3214 1
+ 55 55
= 3515 3516
spec 2696 51 2697
spec 3517 3214 3518
subst 3472 3475 3473 3514 3519
subst 3472 3473 3216 3474 3520
refl 3470
law 3522
subst 3471 3467 3216 3521 3523
+ 1 3467
= 3468 3525
refl 3468
law 3527
subst 3526 3458 3214 3505 3528
subst 3469 3470 3465 3524 3529
* 3215 1
+ 55 3515
= 3531 3532
spec 2696 3214 2697
spec 3533 3214 3534
subst 3464 3468 3465 3530 3535
subst 3464 3465 3218 3466 3536
refl 3462
law 3538
subst 3463 3459 3218 3537 3539
+ 1 3459
= 3460 3541
refl 3460
law 3543
subst 3542 3458 3214 3505 3544
subst 3461 3462 3456 3540 3545
* 3216 1
+ 55 3531
= 3547 3548
spec 2696 3215 2697
spec 3549 3214 3550
subst 3455 3460 3456 3546 3551
subst 3455 3456 3220 3457 3552
* 3216 221
= 3554 3547
refl 3554
law 3556
subst 3555 221 3214 3422 3557
* 1 221
= 3212 3559
refl 3212
law 3561
subst 3560 2156 3216 3432 3562
subst 3213 3554 3454 3558 3563
subst 3213 3454 3220 3553 3564
subst 3213 3220 2385 3453 3565
= 174 221
imp 3567 89
all 3568
imp 3569 89
imp 3570 1266
all 3571
all 3572
+ 2382 1
s 2330
= 3574 3575
imp 3576 89
all 3577
imp 3578 89
* 1 3575
+ 3580 2156
= 17 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 3579 3586
imp 3587 89
imp 3588 89
imp 3573 3589
imp 3590 89
imp 3591 89
imp 237 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
= 727 3575
imp 3601 89
all 3602
imp 3603 89
+ 3580 117
= 17 3605
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 3604 3610
imp 3611 89
imp 3612 89
imp 3573 3613
imp 3614 89
imp 3615 89
imp 237 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
* 117 221
s 3625
+ 3626 1
= 3627 3034
imp 3628 89
all 3629
imp 3630 89
+ 3039 3625
= 17 3632
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
imp 3631 3637
imp 3638 89
imp 3639 89
imp 3030 3640
imp 3641 89
imp 3642 89
imp 237 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3624 3651
imp 1941 839
imp 3653 89
imp 3654 89
imp 237 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 855 1266
all 3664
all 3665
= 3627 864
imp 3667 89
all 3668
imp 3669 89
+ 869 3625
= 17 3671
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 3670 3676
imp 3677 89
imp 3678 89
imp 3666 3679
imp 3680 89
imp 3681 89
imp 237 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3663 3690
all 3691
spec 892 221 2533
spec 3692 221 3693
spec 3652 2156 3694
* 221 221
= 3696 1
= 1 2156
subst 3698 2156 3216 3432 3429
* 3214 221
= 3700 3515
refl 3700
law 3702
subst 3701 221 3214 3422 3703
= 3696 3559
refl 3696
law 3706
subst 3705 221 3214 3422 3707
subst 3697 3700 3467 3704 3708
subst 3697 3467 3216 3521 3709
subst 3697 3216 2156 3699 3710
imp 2087 1266
all 3712
all 3713
= 2348 2091
imp 3715 89
all 3716
imp 3717 89
+ 2096 221
= 17 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3718 3724
imp 3725 89
imp 3726 89
imp 3714 3727
imp 3728 89
imp 3729 89
imp 237 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3714 2105
imp 3739 89
imp 3740 89
imp 237 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
= 3627 3575
imp 3750 89
all 3751
imp 3752 89
+ 3580 3625
= 17 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3753 3759
imp 3760 89
imp 3761 89
imp 3573 3762
imp 3763 89
imp 3764 89
imp 237 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3749 3773
spec 3692 51 3693
spec 3774 221 3775
* 51 221
= 3777 1
= 1 221
refl 221
law 3780
subst 3779 221 3214 3422 3781
= 3777 55
refl 3777
law 3784
subst 3783 221 3214 3422 3785
subst 3778 3458 3214 3505 3786
subst 3778 3214 221 3782 3787
imp 1366 281
imp 3789 89
imp 3790 89
imp 237 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 1366 947
imp 3800 89
imp 3801 89
imp 237 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
= 3627 2091
imp 3811 89
all 3812
imp 3813 89
+ 2096 3625
= 17 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3814 3820
imp 3821 89
imp 3822 89
imp 3714 3823
imp 3824 89
imp 3825 89
imp 237 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3810 3834
spec 3692 0 3693
spec 3835 51 3836
spec 292 221 2533
mp 3799 3837 3838
subst 3749 3777 221 3788 3839
mp 3738 3776 3840
subst 3624 3696 2156 3711 3841
mp 3600 3695 3842
subst 3211 3212 2385 3566 3843
mp 3059 3187 3844
mp 2050 3845 2533
= 5 2384
spec 400 1 2533
= 0 1
imp 3849 89
imp 3850 307
imp 102 3851
spec 215 0 2533
spec 3852 1 3853
spec 102 1 2533
mp 102 3854 3855
= 0 173
= 294 361
imp 3858 89
all 3859
imp 3860 89
imp 307 3850
spec 194 0 2533
spec 3862 173 3863
spec 298 17 2533
mp 3861 3864 3865
* 2385 0
= 3867 1
* 2385 5
= 1 3869
= 3869 2396
refl 2396
law 3872
subst 3871 1 0 2533 3873
subst 3870 2396 3867 3874 3873
subst 3868 2396 173 2533 3875
= 1 3867
* 3220 0
mul0 3220
law 3879
* 1 0
= 3867 3881
refl 3867
law 3883
subst 3882 2385 3220 3452 3884
subst 3868 3878 0 3880 3885
subst 3877 3867 0 3886 3884
subst 3849 3867 173 3876 3887
mp 3857 3866 3888
intro 3889
refl 0
law 3891
subst 196 0 1 2533 3892
mp 196 3890 3893
intro 3894
mp 3850 3856 3895
mp 307 3848 3896
= 17 2384
= 2384 117
imp 2386 3899
+ 2385 1
= 3901 2385
imp 3902 89
all 3903
imp 3904 89
+ 2396 2384
= 3906 132
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3905 3911
imp 3912 89
imp 2391 3913
imp 3914 89
imp 3900 3915
imp 3916 89
= 17 117
imp 2386 3918
= 727 2385
imp 3920 89
all 3921
imp 3922 89
+ 2396 117
= 3924 132
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 3923 3929
imp 3930 89
imp 2391 3931
imp 3932 89
imp 3919 3933
imp 3934 89
= 117 132
imp 2386 3936
= 624 2385
imp 3938 89
all 3939
imp 3940 89
+ 2396 132
= 3942 257
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
imp 3941 3947
imp 3948 89
imp 2391 3949
imp 3950 89
imp 3937 3951
imp 3952 89
imp 2386 2908
= 2397 257
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
imp 2395 3959
imp 3960 89
imp 2391 3961
imp 3962 89
imp 3954 3963
imp 3964 89
imp 3965 2802
imp 3953 3966
= 5 257
imp 2386 3968
= 174 2385
imp 3970 89
all 3971
imp 3972 89
+ 2396 17
= 3974 574
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
imp 3973 3979
imp 3980 89
imp 2391 3981
imp 3982 89
imp 3969 3983
imp 3984 89
imp 2386 2941
= 2397 574
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
imp 2395 3991
imp 3992 89
imp 2391 3993
imp 3994 89
imp 3986 3995
imp 3996 89
imp 3997 109
imp 3985 3998
all 3999
= 5 574
imp 1407 4001
= 1818 581
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 802 4007
imp 4008 89
imp 555 4009
imp 4010 89
imp 4002 4011
imp 4012 89
imp 2980 109
imp 4013 4014
all 4015
all 4016
spec 1834 117 2533
spec 4017 2385 4018
spec 4000 17 4019
spec 3967 2384 4020
mp 3935 4021 2533
= 3906 117
imp 4023 89
imp 3905 4024
imp 4025 89
+ 3869 1
= 4027 132
imp 4028 89
imp 2395 4029
imp 4030 89
imp 4031 3965
= 4027 257
imp 4033 89
imp 2395 4034
imp 4035 89
imp 4036 3997
all 4037
imp 2981 89
imp 485 4039
imp 4040 89
imp 4041 2980
all 4042
all 4043
spec 1458 117 2533
spec 4044 2385 4045
spec 4038 1 4046
spec 4032 2384 4047
spec 97 2385 2533
mp 3905 2533 4049
+ 51 117
+ 51 3906
= 4051 4052
+ 1 132
+ 3869 2384
+ 1 4055
= 4054 4056
= 132 4055
imp 4057 4058
= 2706 13
= 257 5
imp 4060 4061
all 4062
spec 46 117 2533
spec 4063 3906 4064
spec 4059 51 4065
= 2668 1
= 623 1
* 2385 17
= 4069 1
* 2385 198
* 2385 6
= 4072 1
+ 1 1507
+ 1 4074
+ 1 4075
+ 1 4076
+ 1 4077
+ 1 4078
+ 51 4079
+ 51 4080
+ 51 4081
+ 51 4082
+ 51 4083
+ 51 4084
+ 51 4085
+ 51 4086
+ 51 4055
= 1 4088
= 4088 294
= 4055 1
+ 4079 3219
+ 5 5
+ 5 4093
+ 5 4094
+ 5 4095
+ 5 4096
+ 5 4097
+ 5 4098
+ 4099 3219
= 4100 1
+ 51 4078
+ 51 4102
+ 51 4103
+ 51 4104
+ 51 4105
+ 51 4106
+ 51 4107
+ 1 4108
+ 51 4098
+ 51 4110
+ 51 4111
+ 51 4112
+ 51 4113
+ 51 4114
+ 51 4115
+ 5 4116
= 4117 1
+ 1 4107
+ 51 4119
+ 5 4115
+ 51 4121
= 4122 294
= 4121 1
+ 1 4106
+ 51 4125
+ 5 4114
+ 51 4127
= 4128 294
= 4127 1
+ 1 4105
+ 51 4131
+ 5 4113
+ 51 4133
= 4134 294
= 4133 1
+ 1 4104
+ 51 4137
+ 5 4112
+ 51 4139
= 4140 294
= 4139 1
+ 1 4103
+ 51 4143
+ 5 4111
+ 51 4145
= 4146 294
= 4145 1
+ 1 4102
+ 51 4149
+ 5 4110
+ 51 4151
= 4152 294
+ 5 294
= 4154 3248
spec 34 1 2533
spec 33 51 4156
spec 4155 4078 4157
refl 4150
law 4159
subst 4153 4149 4080 4158 4160
spec 4155 4102 4157
subst 4148 4150 4081 4161 4162
refl 4144
law 4164
subst 4147 4143 4081 4163 4165
spec 4155 4103 4157
subst 4142 4144 4082 4166 4167
refl 4138
law 4169
subst 4141 4137 4082 4168 4170
spec 4155 4104 4157
subst 4136 4138 4083 4171 4172
refl 4132
law 4174
subst 4135 4131 4083 4173 4175
spec 4155 4105 4157
subst 4130 4132 4084 4176 4177
refl 4126
law 4179
subst 4129 4125 4084 4178 4180
spec 4155 4106 4157
subst 4124 4126 4085 4181 4182
refl 4120
law 4184
subst 4123 4119 4085 4183 4185
spec 4155 4107 4157
subst 4118 4120 4086 4186 4187
+ 4078 3219
+ 1 4189
+ 4098 3219
+ 5 4191
= 4192 8
= 4191 1
+ 51 4077
+ 51 4195
+ 51 4196
+ 51 4197
+ 51 4198
+ 51 4199
+ 51 4200
+ 1 4201
+ 51 4097
+ 51 4203
+ 51 4204
+ 51 4205
+ 51 4206
+ 51 4207
+ 51 4208
+ 5 4209
= 4210 1
+ 1 4200
+ 51 4212
+ 5 4208
+ 51 4214
= 4215 294
= 4214 1
+ 1 4199
+ 51 4218
+ 5 4207
+ 51 4220
= 4221 294
= 4220 1
+ 1 4198
+ 51 4224
+ 5 4206
+ 51 4226
= 4227 294
= 4226 1
+ 1 4197
+ 51 4230
+ 5 4205
+ 51 4232
= 4233 294
= 4232 1
+ 1 4196
+ 51 4236
+ 5 4204
+ 51 4238
= 4239 294
= 4238 1
+ 1 4195
+ 51 4242
+ 5 4203
+ 51 4244
= 4245 294
spec 4155 4077 4157
refl 4243
law 4248
subst 4246 4242 4102 4247 4249
spec 4155 4195 4157
subst 4241 4243 4103 4250 4251
refl 4237
law 4253
subst 4240 4236 4103 4252 4254
spec 4155 4196 4157
subst 4235 4237 4104 4255 4256
refl 4231
law 4258
subst 4234 4230 4104 4257 4259
spec 4155 4197 4157
subst 4229 4231 4105 4260 4261
refl 4225
law 4263
subst 4228 4224 4105 4262 4264
spec 4155 4198 4157
subst 4223 4225 4106 4265 4266
refl 4219
law 4268
subst 4222 4218 4106 4267 4269
spec 4155 4199 4157
subst 4217 4219 4107 4270 4271
refl 4213
law 4273
subst 4216 4212 4107 4272 4274
spec 4155 4200 4157
subst 4211 4213 4108 4275 4276
+ 4077 3219
+ 1 4278
+ 4097 3219
+ 5 4280
= 4281 8
= 4280 1
+ 51 4076
+ 51 4284
+ 51 4285
+ 51 4286
+ 51 4287
+ 51 4288
+ 51 4289
+ 1 4290
+ 51 4096
+ 51 4292
+ 51 4293
+ 51 4294
+ 51 4295
+ 51 4296
+ 51 4297
+ 5 4298
= 4299 1
+ 1 4289
+ 51 4301
+ 5 4297
+ 51 4303
= 4304 294
= 4303 1
+ 1 4288
+ 51 4307
+ 5 4296
+ 51 4309
= 4310 294
= 4309 1
+ 1 4287
+ 51 4313
+ 5 4295
+ 51 4315
= 4316 294
= 4315 1
+ 1 4286
+ 51 4319
+ 5 4294
+ 51 4321
= 4322 294
= 4321 1
+ 1 4285
+ 51 4325
+ 5 4293
+ 51 4327
= 4328 294
= 4327 1
+ 1 4284
+ 51 4331
+ 5 4292
+ 51 4333
= 4334 294
spec 4155 4076 4157
refl 4332
law 4337
subst 4335 4331 4195 4336 4338
spec 4155 4284 4157
subst 4330 4332 4196 4339 4340
refl 4326
law 4342
subst 4329 4325 4196 4341 4343
spec 4155 4285 4157
subst 4324 4326 4197 4344 4345
refl 4320
law 4347
subst 4323 4319 4197 4346 4348
spec 4155 4286 4157
subst 4318 4320 4198 4349 4350
refl 4314
law 4352
subst 4317 4313 4198 4351 4353
spec 4155 4287 4157
subst 4312 4314 4199 4354 4355
refl 4308
law 4357
subst 4311 4307 4199 4356 4358
spec 4155 4288 4157
subst 4306 4308 4200 4359 4360
refl 4302
law 4362
subst 4305 4301 4200 4361 4363
spec 4155 4289 4157
subst 4300 4302 4201 4364 4365
+ 4076 3219
+ 1 4367
+ 4096 3219
+ 5 4369
= 4370 8
= 4369 1
+ 51 4075
+ 51 4373
+ 51 4374
+ 51 4375
+ 51 4376
+ 51 4377
+ 51 4378
+ 1 4379
+ 51 4095
+ 51 4381
+ 51 4382
+ 51 4383
+ 51 4384
+ 51 4385
+ 51 4386
+ 5 4387
= 4388 1
+ 1 4378
+ 51 4390
+ 5 4386
+ 51 4392
= 4393 294
= 4392 1
+ 1 4377
+ 51 4396
+ 5 4385
+ 51 4398
= 4399 294
= 4398 1
+ 1 4376
+ 51 4402
+ 5 4384
+ 51 4404
= 4405 294
= 4404 1
+ 1 4375
+ 51 4408
+ 5 4383
+ 51 4410
= 4411 294
= 4410 1
+ 1 4374
+ 51 4414
+ 5 4382
+ 51 4416
= 4417 294
= 4416 1
+ 1 4373
+ 51 4420
+ 5 4381
+ 51 4422
= 4423 294
spec 4155 4075 4157
refl 4421
law 4426
subst 4424 4420 4284 4425 4427
spec 4155 4373 4157
subst 4419 4421 4285 4428 4429
refl 4415
law 4431
subst 4418 4414 4285 4430 4432
spec 4155 4374 4157
subst 4413 4415 4286 4433 4434
refl 4409
law 4436
subst 4412 4408 4286 4435 4437
spec 4155 4375 4157
subst 4407 4409 4287 4438 4439
refl 4403
law 4441
subst 4406 4402 4287 4440 4442
spec 4155 4376 4157
subst 4401 4403 4288 4443 4444
refl 4397
law 4446
subst 4400 4396 4288 4445 4447
spec 4155 4377 4157
subst 4395 4397 4289 4448 4449
refl 4391
law 4451
subst 4394 4390 4289 4450 4452
spec 4155 4378 4157
subst 4389 4391 4290 4453 4454
+ 4075 3219
+ 1 4456
+ 4095 3219
+ 5 4458
= 4459 8
= 4458 1
+ 51 4074
+ 51 4462
+ 51 4463
+ 51 4464
+ 51 4465
+ 51 4466
+ 51 4467
+ 1 4468
+ 51 4094
+ 51 4470
+ 51 4471
+ 51 4472
+ 51 4473
+ 51 4474
+ 51 4475
+ 5 4476
= 4477 1
+ 1 4467
+ 51 4479
+ 5 4475
+ 51 4481
= 4482 294
= 4481 1
+ 1 4466
+ 51 4485
+ 5 4474
+ 51 4487
= 4488 294
= 4487 1
+ 1 4465
+ 51 4491
+ 5 4473
+ 51 4493
= 4494 294
= 4493 1
+ 1 4464
+ 51 4497
+ 5 4472
+ 51 4499
= 4500 294
= 4499 1
+ 1 4463
+ 51 4503
+ 5 4471
+ 51 4505
= 4506 294
= 4505 1
+ 1 4462
+ 51 4509
+ 5 4470
+ 51 4511
= 4512 294
spec 4155 4074 4157
refl 4510
law 4515
subst 4513 4509 4373 4514 4516
spec 4155 4462 4157
subst 4508 4510 4374 4517 4518
refl 4504
law 4520
subst 4507 4503 4374 4519 4521
spec 4155 4463 4157
subst 4502 4504 4375 4522 4523
refl 4498
law 4525
subst 4501 4497 4375 4524 4526
spec 4155 4464 4157
subst 4496 4498 4376 4527 4528
refl 4492
law 4530
subst 4495 4491 4376 4529 4531
spec 4155 4465 4157
subst 4490 4492 4377 4532 4533
refl 4486
law 4535
subst 4489 4485 4377 4534 4536
spec 4155 4466 4157
subst 4484 4486 4378 4537 4538
refl 4480
law 4540
subst 4483 4479 4378 4539 4541
spec 4155 4467 4157
subst 4478 4480 4379 4542 4543
+ 4074 3219
+ 1 4545
+ 4094 3219
+ 5 4547
= 4548 8
= 4547 1
+ 51 1507
+ 51 4551
+ 51 4552
+ 51 4553
+ 51 4554
+ 51 4555
+ 51 4556
+ 1 4557
+ 51 4093
+ 51 4559
+ 51 4560
+ 51 4561
+ 51 4562
+ 51 4563
+ 51 4564
+ 5 4565
= 4566 1
+ 1 4556
+ 51 4568
+ 5 4564
+ 51 4570
= 4571 294
= 4570 1
+ 1 4555
+ 51 4574
+ 5 4563
+ 51 4576
= 4577 294
= 4576 1
+ 1 4554
+ 51 4580
+ 5 4562
+ 51 4582
= 4583 294
= 4582 1
+ 1 4553
+ 51 4586
+ 5 4561
+ 51 4588
= 4589 294
= 4588 1
+ 1 4552
+ 51 4592
+ 5 4560
+ 51 4594
= 4595 294
= 4594 1
+ 1 4551
+ 51 4598
+ 5 4559
+ 51 4600
= 4601 294
spec 4155 1507 4157
refl 4599
law 4604
subst 4602 4598 4462 4603 4605
spec 4155 4551 4157
subst 4597 4599 4463 4606 4607
refl 4593
law 4609
subst 4596 4592 4463 4608 4610
spec 4155 4552 4157
subst 4591 4593 4464 4611 4612
refl 4587
law 4614
subst 4590 4586 4464 4613 4615
spec 4155 4553 4157
subst 4585 4587 4465 4616 4617
refl 4581
law 4619
subst 4584 4580 4465 4618 4620
spec 4155 4554 4157
subst 4579 4581 4466 4621 4622
refl 4575
law 4624
subst 4578 4574 4466 4623 4625
spec 4155 4555 4157
subst 4573 4575 4467 4626 4627
refl 4569
law 4629
subst 4572 4568 4467 4628 4630
spec 4155 4556 4157
subst 4567 4569 4468 4631 4632
+ 1507 3219
+ 1 4634
+ 4093 3219
+ 5 4636
= 4637 8
= 4636 1
+ 51 3245
+ 51 4640
+ 51 4641
+ 51 4642
+ 51 4643
+ 1 4644
+ 51 2692
+ 51 4646
+ 51 4647
+ 51 4648
+ 51 4649
+ 51 4650
+ 5 4651
= 4652 1
+ 1 4643
+ 51 4654
+ 5 4650
+ 51 4656
= 4657 294
= 4656 1
+ 1 4642
+ 51 4660
+ 5 4649
+ 51 4662
= 4663 294
= 4662 1
+ 1 4641
+ 51 4666
+ 5 4648
+ 51 4668
= 4669 294
= 4668 1
+ 1 4640
+ 51 4672
+ 5 4647
+ 51 4674
= 4675 294
= 4674 1
+ 1 3245
+ 51 4678
+ 5 4646
+ 51 4680
= 4681 294
= 4680 1
+ 1 294
+ 51 4684
+ 5 2692
+ 51 4686
= 4687 294
spec 4155 1 4157
refl 4685
law 4690
subst 4688 4684 4551 4689 4691
spec 4155 294 4157
subst 4683 4685 4552 4692 4693
refl 4679
law 4695
subst 4682 4678 4552 4694 4696
spec 4155 3245 4157
subst 4677 4679 4553 4697 4698
refl 4673
law 4700
subst 4676 4672 4553 4699 4701
spec 4155 4640 4157
subst 4671 4673 4554 4702 4703
refl 4667
law 4705
subst 4670 4666 4554 4704 4706
spec 4155 4641 4157
subst 4665 4667 4555 4707 4708
refl 4661
law 4710
subst 4664 4660 4555 4709 4711
spec 4155 4642 4157
subst 4659 4661 4556 4712 4713
refl 4655
law 4715
subst 4658 4654 4556 4714 4716
spec 4155 4643 4157
subst 4653 4655 4557 4717 4718
+ 1 3219
+ 1 4720
+ 5 3219
+ 5 4722
= 4723 8
= 4722 1
+ 1 3218
+ 51 4726
+ 5 3218
+ 51 4728
= 4729 294
= 4728 1
+ 1 3217
+ 51 4732
+ 5 3217
+ 51 4734
= 4735 294
= 4734 1
+ 1 3216
+ 51 4738
+ 5 3216
+ 51 4740
= 4741 294
= 4740 1
+ 1 3215
+ 51 4744
+ 5 3215
+ 51 4746
= 4747 294
= 4746 1
+ 1 3214
+ 51 4750
+ 5 3214
+ 51 4752
= 4753 294
= 4752 1
+ 1 51
+ 51 4756
+ 5 51
+ 51 4758
= 4759 294
spec 15 1 2533
spec 14 51 4761
refl 4757
law 4763
subst 4760 4756 294 4762 4764
spec 4155 51 4157
subst 4755 4757 3245 4765 4766
refl 4751
law 4768
subst 4754 4750 3245 4767 4769
spec 4155 3214 4157
subst 4749 4751 4640 4770 4771
refl 4745
law 4773
subst 4748 4744 4640 4772 4774
spec 4155 3215 4157
subst 4743 4745 4641 4775 4776
refl 4739
law 4778
subst 4742 4738 4641 4777 4779
spec 4155 3216 4157
subst 4737 4739 4642 4780 4781
refl 4733
law 4783
subst 4736 4732 4642 4782 4784
spec 4155 3217 4157
subst 4731 4733 4643 4785 4786
refl 4727
law 4788
subst 4730 4726 4643 4787 4789
spec 4155 3218 4157
subst 4725 4727 4644 4790 4791
refl 4721
law 4793
subst 4724 4720 4644 4792 4794
+ 4093 1
+ 5 8
= 4796 4797
spec 22 1 2605
spec 4798 3219 4799
subst 4639 4721 4645 4795 4800
subst 4639 4645 4557 4719 4801
refl 4635
law 4803
subst 4638 4634 4557 4802 4804
+ 4094 1
+ 5 4796
= 4806 4807
spec 22 1507 2605
spec 4808 3219 4809
subst 4550 4635 4558 4805 4810
subst 4550 4558 4468 4633 4811
refl 4546
law 4813
subst 4549 4545 4468 4812 4814
+ 4095 1
+ 5 4806
= 4816 4817
spec 22 4074 2605
spec 4818 3219 4819
subst 4461 4546 4469 4815 4820
subst 4461 4469 4379 4544 4821
refl 4457
law 4823
subst 4460 4456 4379 4822 4824
+ 4096 1
+ 5 4816
= 4826 4827
spec 22 4075 2605
spec 4828 3219 4829
subst 4372 4457 4380 4825 4830
subst 4372 4380 4290 4455 4831
refl 4368
law 4833
subst 4371 4367 4290 4832 4834
+ 4097 1
+ 5 4826
= 4836 4837
spec 22 4076 2605
spec 4838 3219 4839
subst 4283 4368 4291 4835 4840
subst 4283 4291 4201 4366 4841
refl 4279
law 4843
subst 4282 4278 4201 4842 4844
+ 4098 1
+ 5 4836
= 4846 4847
spec 22 4077 2605
spec 4848 3219 4849
subst 4194 4279 4202 4845 4850
subst 4194 4202 4108 4277 4851
refl 4190
law 4853
subst 4193 4189 4108 4852 4854
+ 4099 1
+ 5 4846
= 4856 4857
spec 22 4078 2605
spec 4858 3219 4859
subst 4101 4190 4109 4855 4860
subst 4101 4109 4086 4188 4861
+ 4079 2384
+ 4099 2384
= 4864 4856
refl 4863
law 4866
subst 4865 2384 3219 3447 4867
+ 1 2384
= 4055 4869
= 3869 1
* 3220 1
* 3220 5
= 4873 1
* 3219 1
+ 55 4875
* 3219 5
+ 223 4877
= 4878 1
+ 1 4875
+ 5 4877
= 4881 8
= 4877 1
* 3218 1
+ 55 4884
* 3218 5
+ 223 4886
= 4887 1
+ 1 4884
+ 5 4886
= 4890 8
= 4886 1
* 3217 1
+ 55 4893
* 3217 5
+ 223 4895
= 4896 1
+ 1 4893
+ 5 4895
= 4899 8
= 4895 1
+ 55 3547
* 3216 5
+ 223 4903
= 4904 1
+ 1 3547
+ 5 4903
= 4907 8
= 4903 1
* 3215 5
+ 223 4910
= 4911 1
+ 1 3531
+ 5 4910
= 4914 8
= 4910 1
* 3214 5
+ 223 4917
= 4918 1
+ 1 3515
+ 5 4917
= 4921 8
= 4917 1
+ 223 223
= 4924 1
+ 1 55
+ 5 223
= 4927 8
spec 56 1 2533
refl 4926
law 4930
subst 4928 55 1 4929 4931
+ 1 223
= 4924 4933
refl 3516
law 4935
subst 4934 55 1 4929 4936
subst 4925 4926 1507 4932 4937
spec 3517 1 3518
subst 4923 3516 1507 4938 4939
refl 4920
law 4941
subst 4922 3515 1507 4940 4942
+ 1 4917
= 4918 4944
refl 3532
law 4946
subst 4945 55 1 4929 4947
subst 4919 4920 4074 4943 4948
spec 3533 1 3534
subst 4916 3532 4074 4949 4950
refl 4913
law 4952
subst 4915 3531 4074 4951 4953
+ 1 4910
= 4911 4955
refl 3548
law 4957
subst 4956 55 1 4929 4958
subst 4912 4913 4075 4954 4959
spec 3549 1 3550
subst 4909 3548 4075 4960 4961
refl 4906
law 4963
subst 4908 3547 4075 4962 4964
+ 1 4903
= 4904 4966
refl 4902
law 4968
subst 4967 55 1 4929 4969
subst 4905 4906 4076 4965 4970
= 4893 4902
spec 2696 3216 2697
spec 4972 1 4973
subst 4901 4902 4076 4971 4974
refl 4898
law 4976
subst 4900 4893 4076 4975 4977
+ 1 4895
= 4896 4979
refl 4894
law 4981
subst 4980 55 1 4929 4982
subst 4897 4898 4077 4978 4983
= 4884 4894
spec 2696 3217 2697
spec 4985 1 4986
subst 4892 4894 4077 4984 4987
refl 4889
law 4989
subst 4891 4884 4077 4988 4990
+ 1 4886
= 4887 4992
refl 4885
law 4994
subst 4993 55 1 4929 4995
subst 4888 4889 4078 4991 4996
= 4875 4885
spec 2696 3218 2697
spec 4998 1 4999
subst 4883 4885 4078 4997 5000
refl 4880
law 5002
subst 4882 4875 4078 5001 5003
+ 1 4877
= 4878 5005
refl 4876
law 5007
subst 5006 55 1 4929 5008
subst 4879 4880 4079 5004 5009
= 4872 4876
spec 2696 3219 2697
spec 5011 1 5012
subst 4874 4876 4079 5010 5013
= 3869 64
subst 5015 2385 3220 3452 3873
subst 4871 4872 4079 5014 5016
refl 3906
law 5018
subst 4870 2396 4079 5017 5019
subst 4091 4863 4092 4868 5020
subst 4091 4092 4086 4862 5021
refl 4052
law 5023
subst 4090 3906 4086 5022 5024
subst 4089 4052 4087 5025 5024
* 3220 294
* 3220 2692
= 5028 1
+ 294 4108
+ 2692 4116
= 5031 1
+ 51 4109
+ 51 4117
= 5034 294
refl 5033
law 5036
subst 5035 4109 4086 4188 5037
spec 3250 1 3251
spec 3249 4108 5039
subst 5032 5033 4087 5038 5040
* 3219 294
+ 3495 5042
* 51 2692
* 3219 2692
+ 5044 5045
= 5046 1
+ 294 5042
+ 2692 5045
= 5049 3247
= 5045 1
+ 294 4200
+ 2692 4208
= 5053 1
spec 3249 4200 5039
subst 5054 4213 4108 4275 5055
* 3218 294
+ 3495 5057
* 3218 2692
+ 5044 5059
= 5060 1
+ 294 5057
+ 2692 5059
= 5063 3247
= 5059 1
+ 294 4288
+ 2692 4296
= 5067 1
spec 3249 4288 5039
subst 5068 4308 4200 4359 5069
* 3217 294
+ 3495 5071
* 3217 2692
+ 5044 5073
= 5074 1
+ 294 5071
+ 2692 5073
= 5077 3247
= 5073 1
+ 294 4376
+ 2692 4384
= 5081 1
spec 3249 4376 5039
subst 5082 4403 4288 4443 5083
* 3216 294
+ 3495 5085
* 3216 2692
+ 5044 5087
= 5088 1
+ 294 5085
+ 2692 5087
= 5091 3247
= 5087 1
+ 294 4464
+ 2692 4472
= 5095 1
spec 3249 4464 5039
subst 5096 4498 4376 4527 5097
* 3215 294
+ 3495 5099
* 3215 2692
+ 5044 5101
= 5102 1
+ 294 5099
+ 2692 5101
= 5105 3247
= 5101 1
+ 294 4552
+ 2692 4560
= 5109 1
spec 3249 4552 5039
subst 5110 4593 4464 4611 5111
* 3214 294
+ 3495 5113
* 3214 2692
+ 5044 5115
= 5116 1
+ 294 5113
+ 2692 5115
= 5119 3247
= 5115 1
+ 294 294
+ 2692 2692
= 5123 1
spec 3249 294 5039
subst 5124 4685 4552 4692 5125
+ 3495 3495
+ 5044 5044
= 5128 1
+ 294 3495
+ 2692 5044
= 5131 3247
= 5044 1
+ 3480 223
= 5134 1
+ 51 55
+ 51 223
= 5137 294
refl 5136
law 5139
subst 5138 55 1 4929 5140
= 5134 4933
refl 3496
law 5143
subst 5142 3480 51 3485 5144
subst 5135 5136 294 5141 5145
spec 3497 1 3503
subst 5133 3496 294 5146 5147
refl 5130
law 5149
subst 5132 3495 294 5148 5150
+ 1 5044
= 5128 5152
refl 5127
law 5154
subst 5153 3495 294 5148 5155
subst 5129 5130 5122 5151 5156
spec 3517 294 3518
subst 5121 5127 5122 5157 5158
subst 5121 5122 4552 5126 5159
refl 5118
law 5161
subst 5120 5113 4552 5160 5162
+ 1 5115
= 5116 5164
refl 5114
law 5166
subst 5165 3495 294 5148 5167
subst 5117 5118 5108 5163 5168
spec 3533 294 3534
subst 5107 5114 5108 5169 5170
subst 5107 5108 4464 5112 5171
refl 5104
law 5173
subst 5106 5099 4464 5172 5174
+ 1 5101
= 5102 5176
refl 5100
law 5178
subst 5177 3495 294 5148 5179
subst 5103 5104 5094 5175 5180
spec 3549 294 3550
subst 5093 5100 5094 5181 5182
subst 5093 5094 4376 5098 5183
refl 5090
law 5185
subst 5092 5085 4376 5184 5186
+ 1 5087
= 5088 5188
refl 5086
law 5190
subst 5189 3495 294 5148 5191
subst 5089 5090 5080 5187 5192
spec 4972 294 4973
subst 5079 5086 5080 5193 5194
subst 5079 5080 4288 5084 5195
refl 5076
law 5197
subst 5078 5071 4288 5196 5198
+ 1 5073
= 5074 5200
refl 5072
law 5202
subst 5201 3495 294 5148 5203
subst 5075 5076 5066 5199 5204
spec 4985 294 4986
subst 5065 5072 5066 5205 5206
subst 5065 5066 4200 5070 5207
refl 5062
law 5209
subst 5064 5057 4200 5208 5210
+ 1 5059
= 5060 5212
refl 5058
law 5214
subst 5213 3495 294 5148 5215
subst 5061 5062 5052 5211 5216
spec 4998 294 4999
subst 5051 5058 5052 5217 5218
subst 5051 5052 4108 5056 5219
refl 5048
law 5221
subst 5050 5042 4108 5220 5222
+ 1 5045
= 5046 5224
refl 5043
law 5226
subst 5225 3495 294 5148 5227
subst 5047 5048 5030 5223 5228
spec 5011 294 5012
subst 5029 5043 5030 5229 5230
subst 5029 5030 4087 5041 5231
* 3220 198
* 3220 6
= 5234 4872
= 1 4758
= 4758 1
+ 1 0
s 5238
+ 5 0
s 5240
= 5241 198
add0 1
law 5243
refl 5239
law 5245
subst 5242 5238 1 5244 5246
addS 1 0
law 5248
subst 5237 5239 198 5247 5249
refl 4756
law 5251
subst 5236 4756 198 5250 5252
subst 2145 4756 294 4762 5253
refl 5233
law 5255
subst 5235 198 294 5254 5256
* 1 6
= 4072 5258
refl 4071
law 5260
subst 5259 2385 3220 3452 5261
subst 4073 5233 5027 5257 5262
subst 4073 5027 4087 5232 5263
subst 4073 4087 4052 5026 5264
= 4069 2396
refl 3869
law 5267
subst 5266 5 198 2533 5268
subst 4070 4071 4052 5265 5269
= 1 4069
subst 5271 3869 361 2533 5268
subst 4068 3869 4052 5270 5272
= 1 623
+ 117 51
= 133 4054
spec 15 117 2533
spec 5276 51 5277
= 1 2704
= 2704 1
s 2994
= 2714 198
refl 5281
law 5283
subst 5282 2994 117 2996 5284
addS 117 0
law 5286
subst 5280 5281 361 5285 5287
refl 5275
law 5289
subst 5279 5275 361 5288 5290
subst 4068 5275 4051 5278 5291
refl 361
law 5293
subst 5274 361 4051 5292 5294
subst 4067 361 4052 5273 5295
mp 4053 4066 5296
refl 117
law 5298
subst 2908 117 3906 5297 5299
mp 4023 4050 5300
intro 5301
mp 4026 4048 5302
mp 3917 4022 5303
mp 3898 2533 5304
intro 5305
gen 5306
mp 201 3897 5307
intro 5308
dne 5309
mp 3847 2533 5310
intro 5311
gen 5312
mp 3023 3846 5313
intro 5314
dne 5315
intro 5316
intro 5317
intro 5318
gen 5319
gen 5320
gen 5321
mp 2415 3020 5322
intro 5323
= 5 51
imp 2329 89
all 5326
imp 5327 89
spec 897 2156 2533
spec 5328 1 5329
= 17 51
imp 2353 3918
= 727 2155
imp 5333 89
all 5334
imp 5335 89
+ 2332 117
= 5337 132
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
imp 5336 5342
imp 5343 89
imp 2358 5344
imp 5345 89
imp 5332 5346
imp 5347 89
imp 2353 2908
= 2363 257
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
imp 2362 5354
imp 5355 89
imp 2358 5356
imp 5357 89
imp 5349 5358
imp 5359 89
imp 5360 959
= 222 2155
imp 5362 89
all 5363
imp 5364 89
+ 257 2330
= 5366 2333
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
+ 574 69
+ 51 70
= 5374 5375
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 1408 2941
= 1462 574
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 441 5388
imp 5389 89
imp 303 5390
imp 5391 89
imp 5383 5392
imp 5393 89
imp 5394 959
all 5395
imp 2121 5396
imp 5382 5397
+ 581 69
= 5399 1864
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
imp 1408 2968
= 1462 581
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 441 5412
imp 5413 89
imp 303 5414
imp 5415 89
imp 5407 5416
imp 5417 89
imp 5418 1460
all 5419
imp 191 5420
imp 5406 5421
all 5422
spec 1889 117 2533
spec 5423 51 5424
spec 5398 2155 5425
+ 2710 2330
+ 3214 2332
= 5427 5428
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
+ 574 17
+ 5436 2330
+ 51 17
+ 5438 2332
= 5437 5439
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
+ 574 2330
= 5447 2333
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5446 5454
+ 581 17
+ 5456 2330
+ 1674 2332
= 5457 5458
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
+ 581 2330
+ 117 2332
= 5466 5467
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 5465 5474
all 5475
+ 138 2330
= 5477 5458
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
+ 132 2330
= 5485 5467
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5484 5492
all 5493
all 5494
spec 2199 2155 2533
spec 5495 117 5496
spec 5476 51 5497
spec 5455 51 5498
+ 574 51
+ 5500 2330
+ 17 2332
= 5501 5502
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
+ 3777 2332
= 2331 5510
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
= 1251 1
subst 5279 5275 4051 5278 5290
subst 4068 4051 5275 5519 5292
= 3627 3131
imp 5521 89
all 5522
imp 5523 89
+ 3136 3625
= 17 5525
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
imp 5524 5530
imp 5531 89
imp 5532 89
imp 3129 5533
imp 5534 89
imp 5535 89
imp 237 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
s 851
+ 5545 1
= 5546 3131
imp 5547 89
all 5548
imp 5549 89
+ 3136 851
= 17 5551
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 5550 5556
imp 5557 89
imp 5558 89
imp 3129 5559
imp 5560 89
imp 5561 89
imp 237 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
= 727 2428
imp 5571 89
all 5572
imp 5573 89
+ 2433 117
= 17 5575
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
imp 5574 5580
imp 5581 89
imp 5582 89
imp 2423 5583
imp 5584 89
imp 5585 89
imp 237 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 4068
imp 2453 5595
= 624 2752
imp 5597 89
all 5598
imp 5599 89
+ 2757 132
= 17 5601
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
imp 5600 5606
imp 5607 89
imp 5608 89
imp 2748 5609
imp 5610 89
imp 5611 89
imp 237 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 2801 109
imp 5620 5621
all 5622
spec 2882 132 2883
spec 5623 361 5624
spec 5596 3559 5625
mp 5570 5626 2533
imp 573 1266
all 5628
all 5629
* 132 221
s 5631
+ 5632 1
* 361 5
s 5634
= 5633 5635
imp 5636 89
all 5637
imp 5638 89
* 1 5635
+ 5640 5631
= 17 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 5639 5646
imp 5647 89
imp 5648 89
imp 5630 5649
imp 5650 89
imp 5651 89
imp 237 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
* 221 17
s 5661
= 5662 1
refl 132
law 5664
subst 2941 132 1909 2533 5665
+ 5661 51
= 1 5667
= 5667 1
+ 4093 51
+ 17 17
+ 5671 51
= 5672 1
+ 17 294
+ 51 25
= 5674 5675
spec 2639 51 2640
spec 5676 5 5677
+ 5 4758
+ 17 51
+ 17 5680
= 5681 25
spec 2620 51 2621
refl 5679
law 5684
subst 5682 4758 2692 5683 5685
+ 5671 1
+ 17 25
= 5687 5688
spec 2660 5 2661
spec 5689 51 5690
subst 5673 5679 4686 5686 5691
subst 5673 4686 4559 5678 5692
= 5667 4756
= 5661 1
* 3214 17
= 5696 1
+ 2674 2674
= 5698 1
+ 17 2674
= 5700 25
refl 4927
law 5702
subst 5701 223 5 2684 5703
+ 1 2674
= 5698 5705
refl 4924
law 5707
subst 5706 223 5 2684 5708
subst 5699 4927 4093 5704 5709
spec 3517 5 3518
subst 5697 4924 4093 5710 5711
= 5661 2701
refl 1908
law 5714
subst 5713 221 3214 3422 5715
subst 5695 4917 4093 5712 5716
refl 1909
law 5718
subst 5694 1908 4093 5717 5719
subst 5669 5670 4559 5693 5720
subst 5668 1909 4559 5721 5719
s 4093
= 1 5672
+ 4093 0
s 5725
+ 5671 0
s 5727
= 5728 198
add0 4093
law 5730
refl 5726
law 5732
subst 5729 5725 4093 5731 5733
addS 4093 0
law 5735
subst 5673 5726 5723 5734 5736
refl 5670
law 5738
subst 5724 5670 5723 5737 5739
= 5662 198
refl 2091
law 5742
subst 5741 1908 4093 5717 5743
subst 5663 5723 5670 5740 5744
subst 5663 5670 4559 5693 5745
subst 5663 4559 1909 5722 5746
subst 5663 1909 132 5666 5747
* 221 574
= 174 5749
imp 5750 89
all 5751
imp 5752 89
imp 5753 1266
all 5754
all 5755
* 221 132
s 5757
* 5758 5
s 5759
= 727 5760
imp 5761 89
all 5762
imp 5763 89
* 1 5760
+ 5765 117
= 17 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5764 5771
imp 5772 89
imp 5773 89
imp 5756 5774
imp 5775 89
imp 5776 89
imp 237 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
* 221 581
= 174 5786
imp 5787 89
all 5788
imp 5789 89
imp 5790 1266
all 5791
all 5792
* 221 257
s 5794
* 5795 5
s 5796
= 727 5797
imp 5798 89
all 5799
imp 5800 89
* 1 5797
+ 5802 117
= 17 5803
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
imp 5801 5808
imp 5809 89
imp 5810 89
imp 5793 5811
imp 5812 89
imp 5813 89
imp 237 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
s 5786
= 174 5823
imp 5824 89
all 5825
imp 5826 89
imp 5827 1266
all 5828
all 5829
s 5795
* 5831 5
s 5832
= 3627 5833
imp 5834 89
all 5835
imp 5836 89
* 1 5833
+ 5838 3625
= 17 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
imp 5837 5844
imp 5845 89
imp 5846 89
imp 5830 5847
imp 5848 89
imp 5849 89
imp 237 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5822 5858
spec 3692 1908 3693
spec 5859 1 5860
imp 990 2315
all 5862
all 5863
imp 5864 1025
imp 5865 89
imp 5866 89
imp 237 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
imp 5875 5822
imp 2329 5785
all 5877
imp 850 5785
all 5879
all 5880
imp 3624 5881
imp 2205 1266
all 5883
all 5884
imp 5885 2226
imp 5886 89
imp 5887 89
imp 237 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 850 5896
all 5897
all 5898
imp 3663 5899
all 5900
spec 2243 221 2533
spec 5901 221 5902
spec 5882 2156 5903
mp 3600 5904 3842
spec 5878 5 5905
spec 5876 1 5906
mp 2329 5907 2533
mp 5785 5861 5908
subst 5660 2091 132 5748 5909
mp 5544 5627 5910
subst 5274 361 3559 5911 5294
subst 5518 361 5275 5520 5912
+ 117 2330
= 5914 2333
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
+ 411 2330
+ 2674 2332
= 5922 5923
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5921 5930
+ 151 2330
+ 411 2332
= 5932 5933
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5492 5940
all 5941
all 5942
spec 2257 2155 2533
spec 5943 1 5944
spec 5942 51 5945
spec 5931 221 5946
imp 5875 2340
spec 2342 5 2533
spec 5948 1 5949
mp 2329 5950 2533
mp 2340 5947 5951
subst 5517 3559 5275 5913 5952
subst 5509 3777 3214 3787 5953
mp 5435 5499 5954
mp 5373 5426 5955
spec 107 221 2533
mp 5365 5956 5957
spec 5361 17 5958
mp 5348 5959 2533
mp 5331 2533 5960
intro 5961
gen 5962
mp 5327 5330 5963
intro 5964
dne 5965
mp 5325 2533 5966
intro 5967
gen 5968
mp 2346 2533 5969
intro 5970
dne 5971
intro 5972
intro 5973
intro 5974
intro 5975
gen 5976
gen 5977
gen 5978
mp 2381 5324 5979
intro 5980
imp 855 2315
all 5982
all 5983
imp 5984 975
imp 5985 89
imp 5986 89
imp 237 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5995 2340
all 5996
imp 2342 5997
all 5998
imp 241 2315
all 6000
all 6001
imp 6002 947
imp 6003 89
imp 6004 89
imp 237 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 6013 2340
all 6014
ind 2342
imp 6013 959
spec 961 2156 2533
spec 6017 1 6018
mp 6013 6019 2533
refl 1
law 6021
subst 1480 1 51 6020 6022
= 2331 5502
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
spec 1747 2155 2533
spec 6030 51 6031
subst 2340 51 1 6023 6032
intro 6033
gen 6034
mp 6015 6016 6035
* 1 2156
= 5 6037
imp 6038 89
imp 5875 6039
imp 6040 89
imp 6041 89
all 6042
imp 1987 2315
all 6044
all 6045
imp 6046 2007
imp 6047 89
imp 6048 89
imp 237 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 1172 2315
all 6058
all 6059
imp 6060 3076
imp 6061 89
imp 6062 89
imp 237 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 6071 6039
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 6057 6076
imp 6043 89
imp 5995 6078
all 6079
spec 1047 2156 2533
spec 6080 5 6081
spec 6077 1 6082
mp 5995 6083 2533
refl 5
law 6085
subst 1460 5 6037 2533 6086
* 117 2156
+ 6088 2330
= 6089 5502
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
+ 3480 2332
= 2331 6097
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
refl 6037
law 6105
+ 2156 2330
= 6107 2333
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
= 6107 5502
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
= 6089 5923
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6121 6128
imp 5921 6129
= 5485 2333
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
= 5914 5502
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
+ 1586 2330
= 6145 5923
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6144 6152
imp 6137 6153
all 6154
+ 132 2332
= 5366 6156
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
+ 1130 2330
+ 151 2332
= 6164 6165
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6144 6172
imp 6163 6173
all 6174
all 6175
all 6176
spec 2298 2155 2533
spec 6177 1 6178
spec 6176 51 6179
spec 6155 2156 6180
spec 6130 51 6181
imp 6071 2340
spec 6183 1 2533
mp 5875 6184 2533
mp 2340 6182 6185
* 2155 0
+ 2156 6187
= 6188 2333
imp 6189 89
all 6190
imp 6191 89
spec 6112 0 2533
* 2155 51
+ 51 6194
= 6188 6195
spec 6190 51 2533
= 6188 1
= 1 6195
= 6195 294
= 6194 1
* 3215 51
= 6202 1
* 3214 51
+ 3480 6204
= 6205 1
+ 51 6204
= 6207 294
= 6204 1
spec 3517 51 3518
subst 6209 3481 3214 3494 6210
refl 6207
law 6212
subst 6208 6204 3214 6211 6213
+ 1 6204
= 6205 6215
refl 6205
law 6217
subst 6216 3480 51 3485 6218
subst 6206 6207 3215 6214 6219
spec 3533 51 3534
subst 6203 6205 3215 6220 6221
= 6194 52
refl 6194
law 6224
subst 6223 2155 3215 3427 6225
subst 6201 6202 3215 6222 6226
refl 6195
law 6228
subst 6200 6194 3215 6227 6229
subst 6199 6195 3216 6230 6229
+ 3216 6187
= 6232 3266
= 6187 1
* 3215 0
mul0 3215
law 6236
= 6187 3881
refl 6187
law 6239
subst 6238 2155 3215 3427 6240
subst 6234 6235 0 6237 6241
refl 6232
law 6243
subst 6233 6187 0 6242 6244
+ 1 6187
= 6188 6246
refl 6188
law 6248
subst 6247 2156 3216 3432 6249
subst 6198 6232 3355 6245 6250
subst 6198 3355 3216 3359 6251
subst 6198 3216 6195 6231 6252
mp 6196 6197 6253
intro 6254
mp 6192 6193 6255
intro 6256
mp 6114 6186 6257
subst 6104 6037 6037 6106 6258
subst 6096 3480 51 3485 6259
subst 2340 6037 5 6087 6260
intro 6261
mp 6038 2533 2533
intro 6263
intro 6264
mp 6040 2533 6265
intro 6266
dne 6267
mp 6038 6262 6268
intro 6269
mp 5875 2533 2533
intro 6271
intro 6272
mp 6040 2533 6273
intro 6274
dne 6275
mp 5875 6270 6276
intro 6277
mp 6041 6278 2533
mp 5921 2533 6279
intro 6280
gen 6281
mp 6043 6084 6282
intro 6283
dne 6284
intro 6285
gen 6286
intro 6287
gen 6288
mp 5999 6036 6289
mp 2343 5981 6290
intro 6291
+ 1586 1794
= 6293 2285
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
+ 1586 1796
= 2284 6301
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
* 581 5
+ 2209 6309
* 257 132
* 581 1
+ 6311 6312
= 6310 6313
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
+ 6311 6309
+ 17 6312
= 6321 6322
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
= 6310 6322
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6329 6336
imp 6320 6337
* 581 257
* 752 5
+ 6339 6340
* 752 1
+ 117 6342
= 6341 6343
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
+ 117 6340
+ 17 6342
= 6351 6352
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
= 6341 6352
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6359 6366
imp 6350 6367
all 6368
* 785 5
+ 132 6370
* 785 1
+ 117 6372
= 6371 6373
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
+ 117 6370
+ 17 6372
= 6381 6382
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
= 6371 6382
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
imp 6389 6396
imp 6380 6397
all 6398
all 6399
spec 1737 132 2533
spec 6400 153 6401
spec 6369 69 6402
spec 6338 70 6403
+ 574 6309
+ 257 6312
= 6405 6406
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
* 574 17
+ 6414 6309
+ 2597 6312
= 6415 6416
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6413 6423
+ 581 6340
= 6425 6343
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
* 581 17
+ 6433 6340
+ 411 6342
= 6434 6435
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 6432 6442
all 6443
+ 151 6370
+ 411 6372
= 6445 6446
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 6380 6453
all 6454
all 6455
spec 2257 132 2533
spec 6456 117 6457
spec 6444 17 6458
spec 6424 5 6459
mp 1804 6460 2533
mp 6308 6404 6461
+ 132 6309
+ 117 6312
= 6463 6464
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
+ 2259 6309
+ 2261 6312
= 6472 6473
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 6471 6480
+ 257 6340
= 6482 6343
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
+ 2630 6340
+ 2261 6342
= 6490 6491
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 6489 6498
all 6499
+ 2259 6370
+ 2261 6372
= 6501 6502
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 6380 6509
all 6510
all 6511
spec 2273 132 2533
spec 6512 5 6513
spec 6500 1 6514
spec 6481 17 6515
mp 2283 6516 2533
mp 6300 6462 6517
intro 6518
intro 6519
gen 6520
gen 6521
gen 6522
gen 6523
gen 6524
mp 2299 6292 6525
intro 6526
+ 859 1794
* 117 132
+ 6529 1796
= 6528 6530
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
* 132 574
+ 6538 6309
* 132 257
+ 6540 6312
= 6539 6541
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
* 574 411
+ 859 6549
= 6550 6530
imp 6551 89
all 6552
imp 6553 89
spec 6546 69 2533
* 257 69
+ 2259 6556
* 257 70
+ 2261 6558
= 6557 6559
spec 6552 70 2533
= 6550 1
* 17 1652
+ 257 6414
* 117 6564
= 6565 1
* 17 1653
+ 132 1794
* 117 6568
= 6569 1
* 1 2630
+ 6571 2261
* 574 153
+ 6529 6573
= 1 6574
= 6574 1
+ 2261 6571
+ 6529 1
+ 1 6529
= 6578 6579
spec 15 2261 2533
spec 6580 6571 6581
= 6574 6578
= 6573 1
* 257 2701
* 574 2019
= 6586 1
* 1 2597
* 574 117
* 5 6589
= 6590 59
* 1 574
= 1796 6592
spec 66 257 2533
spec 6593 17 6594
refl 6588
law 6596
subst 6591 2597 2630 6595 6597
* 2611 17
* 916 1
* 5 1796
= 6600 6601
spec 86 1 2533
spec 85 257 6603
spec 6602 17 6604
* 1643 17
* 1794 117
= 6607 1037
spec 6593 1 6594
refl 6606
law 6610
subst 6608 1643 2611 6609 6611
= 1 6607
* 1794 1
* 574 59
= 6614 6615
* 6309 1
* 581 59
= 6617 6618
all 6619
spec 86 257 2533
spec 6620 1 6621
spec 6616 17 6622
subst 6613 6606 6585 6623 6611
subst 6587 6606 6599 6612 6624
subst 6587 6599 6588 6605 6625
subst 6587 6588 6571 6598 6626
= 6573 1796
= 316 1037
spec 66 17 2533
spec 6629 1 6630
refl 6558
law 6632
subst 6628 70 2701 6631 6633
subst 6584 6585 6571 6627 6634
refl 6559
law 6636
subst 6583 6558 6571 6635 6637
subst 6576 6577 6572 6582 6638
subst 6575 6559 6572 6639 6637
+ 2611 117
* 17 6641
+ 916 132
* 117 6643
= 6644 1
* 17 2611
+ 6646 2261
* 117 916
+ 6648 6529
= 6649 6579
= 6648 1
* 2701 257
* 2019 1
* 5 316
= 6653 6654
spec 85 17 6603
spec 6655 257 6656
* 70 257
* 153 574
= 6659 6592
refl 6658
law 6661
subst 6660 70 2701 6631 6662
= 1 6659
* 153 1
* 117 59
= 6665 6666
* 1558 1
* 132 59
= 6668 6669
all 6670
spec 86 17 2533
spec 6671 1 6672
spec 6667 257 6673
subst 6664 6658 6646 6674 6662
subst 6651 6658 6652 6663 6675
subst 6651 6652 6571 6657 6676
refl 6647
law 6678
subst 6650 6646 6571 6677 6679
+ 916 1
* 117 6681
+ 6648 316
= 6682 6683
* 132 8
+ 1558 1560
= 6685 6686
all 6687
spec 74 17 2533
spec 6688 2611 6689
spec 6684 117 6690
subst 6645 6647 6572 6680 6691
= 6569 316
= 6568 1
+ 117 2611
spec 5276 2611 5277
= 6568 133
refl 1653
law 6698
subst 6697 1643 2611 6609 6699
subst 6694 6695 6641 6696 6700
refl 6567
law 6702
subst 6693 1653 6641 6701 6703
subst 6570 6642 6572 6692 6704
subst 6570 6572 6559 6640 6705
= 6565 316
refl 6563
law 6708
subst 6707 1652 1653 2533 6709
subst 6566 6567 6559 6706 6710
* 5 2630
+ 6712 2259
= 1 6565
+ 258 132
* 17 6715
* 17 574
+ 6717 257
* 117 6718
= 6719 1
* 17 258
+ 6721 2259
* 117 6717
+ 6723 859
+ 1 859
= 6724 6725
= 6723 1
* 5 17
* 6728 257
* 2261 1
* 17 316
= 6730 6731
all 6667
spec 86 5 2533
spec 6733 17 6734
spec 6732 257 6735
* 69 257
* 411 574
= 6738 6592
spec 6629 5 6630
refl 6737
law 6741
subst 6739 69 6728 6740 6742
= 1 6738
* 411 1
* 117 70
= 6745 6746
spec 6671 5 6672
spec 6747 257 6748
subst 6744 6737 6721 6749 6742
subst 6727 6737 6729 6743 6750
subst 6727 6729 6712 6736 6751
refl 6722
law 6753
subst 6726 6721 6712 6752 6754
+ 6717 1
* 117 6756
+ 6723 316
= 6757 6758
spec 6688 258 6689
spec 6759 132 6760
subst 6720 6722 6713 6755 6761
= 6564 1
+ 132 258
spec 2707 258 2708
= 6564 2705
spec 6593 5 6594
refl 1652
law 6768
subst 6766 1640 258 6767 6769
subst 6763 6764 6715 6765 6770
subst 6707 1652 6715 6771 6709
subst 6566 6716 6713 6762 6772
subst 6714 6563 6713 6773 6709
+ 2259 6712
+ 859 1
= 6776 6725
spec 15 2259 2533
spec 6777 6712 6778
= 6550 6776
= 6549 1
* 257 6728
* 574 2261
= 6783 1
* 5 2597
* 17 6589
= 6786 70
refl 6785
law 6788
subst 6787 2597 2630 6595 6789
* 258 17
* 6717 1
* 17 1796
= 6792 6793
spec 6733 257 6734
spec 6794 17 6795
* 1640 17
* 6414 117
= 6798 1037
refl 6797
law 6800
subst 6799 1640 258 6767 6801
= 1 6798
* 6414 1
* 574 70
= 6804 6805
spec 6620 5 6621
spec 6806 17 6807
subst 6803 6797 6782 6808 6801
subst 6784 6797 6791 6802 6809
subst 6784 6791 6785 6796 6810
subst 6784 6785 6712 6790 6811
= 6549 1796
refl 6556
law 6814
subst 6813 69 6728 6740 6815
subst 6781 6782 6712 6812 6816
refl 6557
law 6818
subst 6780 6556 6712 6817 6819
subst 6562 6775 6713 6779 6820
subst 6562 6713 6563 6774 6821
subst 6562 6563 6559 6711 6822
mp 6560 6561 6823
intro 6824
mp 6554 6555 6825
intro 6826
mp 6548 2533 6827
intro 6828
gen 6829
mp 1656 2533 6830
intro 6831
dne 6832
mp 6537 2533 6833
intro 6834
gen 6835
mp 1659 2533 6836
intro 6837
dne 6838
intro 6839
gen 6840
gen 6841
gen 6842
gen 6843
mp 2274 6527 6844
intro 6845
+ 1130 6549
= 6847 6301
imp 6848 89
all 6849
imp 6850 89
spec 6318 69 2533
+ 151 6556
+ 411 6558
= 6853 6854
spec 6849 70 2533
= 6847 1
* 1652 17
* 6564 117
= 6859 1
* 1653 17
* 6568 117
= 6862 1
+ 1586 6573
= 1 6864
= 6864 1
+ 1 6573
= 6864 6867
* 1 132
= 1560 6869
spec 66 117 2533
spec 6870 17 6871
refl 6854
law 6873
subst 6868 411 2261 6872 6874
subst 6866 6559 6577 6638 6875
subst 6866 6577 6572 6582 6876
subst 6865 6854 6572 6877 6874
* 6641 17
* 6643 117
= 6880 1
+ 6599 411
* 916 117
+ 6883 1586
= 6884 1
+ 6571 411
* 117 574
* 5 6887
+ 6888 1586
+ 6888 1
= 6889 6890
refl 6886
law 6892
subst 6891 411 2261 6872 6893
+ 1 1586
= 6884 6895
= 6883 1
subst 6897 6588 6571 6598 6605
refl 6882
law 6899
subst 6896 6599 6571 6898 6900
subst 6885 6886 6572 6894 6901
* 6643 1
+ 6600 1560
= 6903 6904
* 17 581
+ 6906 5
* 6907 1
* 6906 1
+ 6909 59
= 6908 6910
all 6911
spec 80 2611 2533
spec 6912 117 6913
spec 6905 17 6914
subst 6881 6882 6572 6902 6915
= 6862 1037
refl 6861
law 6918
subst 6917 1653 6641 6701 6919
subst 6863 6879 6572 6916 6920
subst 6863 6572 6854 6878 6921
= 6859 1037
refl 6858
law 6924
subst 6923 1652 1653 2533 6925
subst 6860 6861 6854 6922 6926
= 1 6859
* 6715 17
* 6718 117
= 6930 1
+ 6791 151
* 6717 117
+ 6933 1130
= 6934 1
+ 6712 151
* 17 6887
+ 6937 1130
+ 6937 1
= 6938 6939
spec 2612 17 2613
refl 6936
law 6942
subst 6940 151 2259 6941 6943
+ 1 1130
= 6934 6945
= 6933 1
subst 6947 6785 6712 6790 6796
refl 6932
law 6949
subst 6946 6791 6712 6948 6950
subst 6935 6936 6713 6944 6951
* 6718 1
+ 6792 1643
= 6953 6954
* 117 581
+ 6956 5
* 6957 1
* 6956 1
+ 6959 59
= 6958 6960
all 6961
spec 80 258 2533
spec 6962 132 6963
spec 6955 17 6964
subst 6931 6932 6713 6952 6965
subst 6923 1652 6715 6771 6925
subst 6860 6929 6713 6966 6967
subst 6928 6858 6713 6968 6925
+ 1 6549
= 6847 6970
refl 6853
law 6972
subst 6971 151 2259 6941 6973
subst 6857 6557 6775 6820 6974
subst 6857 6775 6713 6779 6975
subst 6857 6713 6858 6969 6976
subst 6857 6858 6854 6927 6977
mp 6855 6856 6978
intro 6979
mp 6851 6852 6980
intro 6981
mp 6320 2533 6982
intro 6983
gen 6984
mp 1656 2533 6985
intro 6986
dne 6987
mp 6308 2533 6988
intro 6989
gen 6990
mp 1659 2533 6991
intro 6992
dne 6993
intro 6994
gen 6995
gen 6996
gen 6997
gen 6998
mp 2258 6846 6999
intro 7000
* 752 851
= 174 7002
imp 7003 89
all 7004
imp 7005 89
imp 7006 1107
all 7007
all 7008
* 574 623
s 7010
* 7011 5
s 7012
= 727 7013
imp 7014 89
all 7015
imp 7016 89
* 1 7013
+ 7018 117
= 17 7019
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
imp 7017 7024
imp 7025 89
imp 7026 89
imp 7009 7027
imp 7028 89
imp 7029 89
imp 237 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 986 7038
all 7039
imp 2239 7040
all 7041
* 581 0
= 174 7043
imp 7044 89
all 7045
imp 7046 89
imp 7047 1006
all 7048
all 7049
s 2574
* 7051 5
s 7052
= 727 7053
imp 7054 89
all 7055
imp 7056 89
* 1 7053
+ 7058 117
= 17 7059
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
imp 7057 7064
imp 7065 89
imp 7066 89
imp 7050 7067
imp 7068 89
imp 7069 89
imp 237 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
imp 958 7078
all 7079
ind 2239
* 752 0
= 174 7082
imp 7083 89
all 7084
imp 7085 89
imp 7086 1107
all 7087
all 7088
* 574 0
s 7090
* 7091 5
s 7092
= 727 7093
imp 7094 89
all 7095
imp 7096 89
* 1 7093
+ 7098 117
= 17 7099
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
imp 7097 7104
imp 7105 89
imp 7106 89
imp 7089 7107
imp 7108 89
imp 7109 89
imp 237 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 241 835
all 7119
all 7120
imp 7121 947
imp 7122 89
imp 7123 89
imp 237 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 7132 959
spec 961 5 2533
spec 7133 1 7134
mp 958 7135 2533
subst 1480 1 51 7136 6022
imp 573 1107
all 7138
all 7139
= 222 5635
imp 7141 89
all 7142
imp 7143 89
+ 5640 51
= 17 7145
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
imp 7144 7150
imp 7151 89
imp 7152 89
imp 7140 7153
imp 7154 89
imp 7155 89
imp 237 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
* 17 0
* 117 0
= 1 7166
mul0 17
law 7168
refl 7165
law 7170
subst 7167 7165 0 7169 7171
spec 292 117 2533
subst 7164 0 7165 7172 7173
subst 7118 51 1 7137 7174
intro 7175
gen 7176
mp 7080 7081 7177
imp 1175 3076
imp 7179 89
imp 7180 89
imp 237 7181
imp 7182 89
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
all 7187
imp 7188 89
= 5 6869
imp 7190 89
imp 7189 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 2018 7196
imp 855 1107
all 7198
all 7199
imp 7200 975
imp 7201 89
imp 7202 89
imp 237 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
* 5 2416
s 7212
+ 7213 1
= 7214 263
imp 7215 89
all 7216
imp 7217 89
+ 268 7212
= 132 7219
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
imp 7218 7224
imp 7225 89
imp 256 7226
imp 990 7227
all 7228
all 7229
imp 7230 1025
imp 7231 89
imp 7232 89
imp 237 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
= 5 2611
imp 7242 89
imp 7241 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 7211 7248
all 7249
spec 1047 17 2533
spec 7250 5 7251
spec 7197 1 7252
mp 986 7253 2533
* 785 1983
= 174 7255
imp 7256 89
all 7257
imp 7258 89
imp 7259 7227
all 7260
all 7261
* 581 625
s 7263
* 7264 5
s 7265
= 624 7266
imp 7267 89
all 7268
imp 7269 89
* 1 7266
+ 7271 132
= 17 7272
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
imp 7270 7277
imp 7278 89
imp 7279 89
imp 7262 7280
imp 7281 89
imp 7282 89
imp 237 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
* 2416 2426
= 174 7292
imp 7293 89
all 7294
imp 7295 89
* 5 2741
s 7297
+ 7298 1
= 7299 263
imp 7300 89
all 7301
imp 7302 89
+ 268 7297
= 132 7304
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
imp 7303 7309
imp 7310 89
imp 256 7311
imp 7296 7312
all 7313
all 7314
s 7002
* 7316 5
s 7317
= 727 7318
imp 7319 89
all 7320
imp 7321 89
* 1 7318
+ 7323 117
= 17 7324
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
imp 7322 7329
imp 7330 89
imp 7331 89
imp 7315 7332
imp 7333 89
imp 7334 89
imp 237 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
subst 1460 5 1037 2533 6086
imp 573 7312
all 7345
all 7346
* 132 581
s 7348
+ 7349 1
= 7350 5635
imp 7351 89
all 7352
imp 7353 89
+ 5640 7348
= 17 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 7354 7360
imp 7361 89
imp 7362 89
imp 7347 7363
imp 7364 89
imp 7365 89
imp 237 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
+ 151 132
* 132 173
+ 1130 257
= 7377 1
+ 2259 132
* 257 361
= 1 7380
= 7380 1
* 132 5438
* 257 4051
= 7384 1
+ 132 2259
spec 2707 2259 2708
* 132 51
+ 7388 151
* 257 51
+ 7390 1130
= 7391 1
+ 132 151
+ 257 1130
= 7394 2705
refl 7393
law 7396
subst 7395 151 2259 6941 7397
= 7391 6945
spec 53 132 2533
refl 7389
law 7401
subst 7399 7388 132 7400 7402
subst 7392 7393 7386 7398 7403
* 257 294
+ 7390 1643
= 7405 7406
* 574 8
+ 1794 1796
= 7408 7409
all 7410
spec 74 132 2533
spec 7411 51 7412
spec 7407 17 7413
subst 7385 7389 7386 7404 7414
subst 7385 7386 7379 7387 7415
= 7380 1643
= 361 1
+ 1 117
= 118 7419
spec 15 17 2533
spec 7420 51 7421
= 1 5275
= 5275 1
+ 17 0
s 7425
= 5281 198
add0 17
law 7428
refl 7426
law 7430
subst 7427 7425 17 7429 7431
addS 17 0
law 7433
subst 7424 7426 173 7432 7434
refl 5680
law 7436
subst 7423 5680 173 7435 7437
subst 7418 5680 5438 7422 7438
refl 7376
law 7440
subst 7417 173 5438 7439 7441
subst 7382 7383 7379 7416 7442
subst 7381 7376 7379 7443 7441
= 7377 2706
refl 7375
law 7446
subst 7445 151 2259 6941 7447
subst 7378 7379 7376 7444 7448
imp 3126 7227
all 7450
all 7451
= 2749 3131
imp 7453 89
all 7454
imp 7455 89
+ 3136 574
= 17 7457
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
imp 7456 7462
imp 7463 89
imp 7464 89
imp 7452 7465
imp 7466 89
imp 7467 89
imp 237 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 2420 7312
all 7477
all 7478
imp 7479 5583
imp 7480 89
imp 7481 89
imp 237 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
* 2416 752
+ 7491 2416
= 174 7492
imp 7493 89
all 7494
imp 7495 89
imp 7496 7312
all 7497
all 7498
s 1586
+ 7500 1
+ 2201 752
s 7502
* 7503 5
s 7504
= 7501 7505
imp 7506 89
all 7507
imp 7508 89
* 1 7505
+ 7510 1586
= 17 7511
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
imp 7509 7516
imp 7517 89
imp 7518 89
imp 7499 7519
imp 7520 89
imp 7521 89
imp 237 7522
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 7490 7530
* 5 2805
s 7532
+ 7533 1
= 7534 263
imp 7535 89
all 7536
imp 7537 89
+ 268 7532
= 132 7539
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
imp 7538 7544
imp 7545 89
imp 256 7546
imp 745 7547
all 7548
all 7549
imp 7550 839
imp 7551 89
imp 7552 89
imp 237 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
* 2741 785
+ 7562 574
= 174 7563
imp 7564 89
all 7565
imp 7566 89
imp 7567 7547
all 7568
all 7569
* 785 581
+ 7571 132
s 7572
* 7573 5
s 7574
= 1132 7575
imp 7576 89
all 7577
imp 7578 89
* 1 7575
+ 7580 1130
= 17 7581
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 7579 7586
imp 7587 89
imp 7588 89
imp 7570 7589
imp 7590 89
imp 7591 89
imp 237 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7561 7600
all 7601
= 174 7571
imp 7603 89
all 7604
imp 7605 89
imp 7606 7227
all 7607
all 7608
s 6339
* 7610 5
s 7611
= 727 7612
imp 7613 89
all 7614
imp 7615 89
* 1 7612
+ 7617 117
= 17 7618
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
imp 7616 7623
imp 7624 89
imp 7625 89
imp 7609 7626
imp 7627 89
imp 7628 89
imp 237 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
= 174 7491
imp 7638 89
all 7639
imp 7640 89
imp 7641 7312
all 7642
all 7643
s 2201
* 7645 5
s 7646
= 727 7647
imp 7648 89
all 7649
imp 7650 89
* 1 7647
+ 7652 117
= 17 7653
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
imp 7651 7658
imp 7659 89
imp 7660 89
imp 7644 7661
imp 7662 89
imp 7663 89
imp 237 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
v n13
* 5 7673
s 7674
+ 7675 1
= 7676 263
imp 7677 89
all 7678
imp 7679 89
+ 268 7674
= 132 7681
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
imp 7680 7686
imp 7687 89
imp 256 7688
imp 745 7689
all 7690
all 7691
imp 7692 839
imp 7693 89
imp 7694 89
imp 237 7695
imp 7696 89
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
* 2805 2416
+ 7704 574
= 174 7705
imp 7706 89
all 7707
imp 7708 89
imp 7709 7689
all 7710
all 7711
+ 7491 132
s 7713
* 7714 5
s 7715
= 1132 7716
imp 7717 89
all 7718
imp 7719 89
* 1 7716
+ 7721 1130
= 17 7722
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
imp 7720 7727
imp 7728 89
imp 7729 89
imp 7712 7730
imp 7731 89
imp 7732 89
imp 237 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 7703 7741
all 7742
all 7743
imp 7672 7744
v n14
* 5 7746
s 7747
+ 7748 1
= 7749 263
imp 7750 89
all 7751
imp 7752 89
+ 268 7747
= 132 7754
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
imp 7753 7759
imp 7760 89
imp 256 7761
imp 745 7762
all 7763
all 7764
imp 7765 839
imp 7766 89
imp 7767 89
imp 237 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
imp 1126 7762
all 7777
all 7778
imp 7779 1150
imp 7780 89
imp 7781 89
imp 237 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7776 7790
all 7791
all 7792
imp 7561 7793
all 7794
spec 1167 257 2533
spec 7795 151 7796
spec 7745 1 7797
imp 7189 7672
spec 7799 1 2533
mp 1036 7800 2533
mp 7637 7798 7801
spec 7602 132 7802
spec 7531 117 7803
mp 7476 7804 2533
subst 7374 7375 7376 7449 7805
subst 7343 1037 5 7344 7806
intro 7807
mp 1038 2533 2533
intro 7809
intro 7810
mp 1040 2533 7811
intro 7812
dne 7813
mp 1038 7808 7814
intro 7815
mp 1036 2533 2533
intro 7817
intro 7818
mp 1040 2533 7819
intro 7820
dne 7821
mp 1036 7816 7822
intro 7823
mp 1041 7824 2533
mp 7291 2533 7825
intro 7826
gen 7827
mp 1043 7254 7828
intro 7829
dne 7830
intro 7831
gen 7832
intro 7833
gen 7834
mp 7042 7178 7835
intro 7836
gen 7837
gen 7838
gen 7839
mp 2244 7001 7840
intro 7841
= 6564 1797
imp 7843 89
all 7844
imp 7845 89
spec 6411 5 2533
spec 7844 1 2533
+ 17 1652
+ 17 1653
= 7849 7850
+ 1 6564
+ 1 6568
= 7852 7853
= 6564 6568
imp 7854 7855
* 581 117
+ 574 7857
+ 1 7858
= 7859 13
= 7858 5
imp 7860 7861
all 7862
spec 46 1652 2533
spec 7863 1653 7864
spec 7856 17 7865
+ 117 6564
= 7867 1
+ 257 117
+ 7869 6414
= 7870 1
+ 132 117
+ 7872 1794
= 7873 1
+ 2611 1642
+ 117 6568
= 1 7876
= 7876 1
+ 17 6641
+ 117 6681
+ 916 118
= 7880 7881
+ 132 8
+ 5 133
= 7883 7884
all 7885
spec 34 17 2533
spec 7886 2611 7887
spec 7882 117 7888
= 7876 118
refl 7850
law 7891
subst 7890 1653 6641 6701 7892
subst 7878 7879 7875 7889 7893
subst 7877 7850 7875 7894 7892
+ 1642 2611
+ 117 132
+ 7897 916
= 7898 1
+ 17 6695
+ 132 916
+ 117 7901
= 7902 118
refl 7900
law 7904
subst 7903 6695 6641 6696 7905
+ 7897 1
+ 117 133
= 7907 7908
+ 132 5
+ 7910 1
= 7911 7883
all 7912
spec 23 17 2533
spec 7913 117 7914
spec 7909 2611 7915
subst 7899 7900 7879 7906 7916
subst 7899 7879 7875 7889 7917
+ 7897 1794
= 7919 7907
refl 1644
law 7921
subst 7920 1643 2611 6609 7922
+ 1 1794
= 7873 7924
spec 5276 17 5277
refl 2188
law 7927
subst 7925 1674 1642 7926 7928
subst 7874 1644 7896 7923 7929
subst 7874 7896 7875 7918 7930
subst 7874 7875 7850 7895 7931
subst 7871 2188 7850 7932 2533
+ 258 1639
= 1 7870
+ 1639 258
+ 117 257
+ 7937 6717
= 7938 1
+ 17 6715
+ 117 6756
+ 6717 118
= 7941 7942
spec 7886 258 7887
spec 7943 132 7944
+ 17 6764
+ 257 6717
+ 117 7947
= 7948 118
refl 7946
law 7950
subst 7949 6764 6715 6765 7951
+ 7937 1
+ 117 2705
= 7953 7954
spec 7913 132 7914
spec 7955 258 7956
subst 7939 7946 7940 7952 7957
subst 7939 7940 7934 7945 7958
+ 7937 6414
= 7960 7953
refl 1641
law 7962
subst 7961 1640 258 6767 7963
+ 1 6414
= 7870 7965
spec 2707 17 2708
refl 2187
law 7968
subst 7966 138 1639 7967 7969
subst 7871 1641 7936 7964 7970
subst 7871 7936 7934 7959 7971
subst 7935 2187 7934 7972 7969
= 7867 118
refl 7849
law 7975
subst 7974 1652 6715 6771 7976
subst 7868 7940 7934 7945 7977
subst 7868 7934 2187 7973 7978
subst 7868 2187 7850 7933 7979
mp 7851 7866 7980
mp 1654 7848 7981
intro 7982
mp 7846 7847 7983
intro 7984
mp 6413 2533 7985
intro 7986
gen 7987
mp 2191 2533 7988
intro 7989
dne 7990
mp 1804 2533 7991
intro 7992
gen 7993
mp 2194 2533 7994
intro 7995
dne 7996
intro 7997
gen 7998
gen 7999
gen 8000
gen 8001
mp 2200 7842 8002
intro 8003
= 2167 173
imp 8005 89
all 8006
= 222 132
imp 8008 89
all 8009
imp 8010 89
= 2167 5
imp 8012 89
all 8013
imp 8014 89
imp 3087 8015
imp 3600 8016
imp 8011 8017
= 624 3575
imp 8019 89
all 8020
imp 8021 89
+ 3580 132
= 17 8023
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
imp 8022 8028
imp 8029 89
imp 8030 89
imp 3573 8031
imp 8032 89
imp 8033 89
imp 237 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
imp 8042 3157
imp 1241 8043
all 8044
imp 8042 3161
imp 2154 8046
all 8047
all 8048
spec 3181 221 3182
spec 8049 17 8050
spec 8045 2156 8051
spec 8018 6 8052
mp 2154 8053 2533
mp 3600 8054 3842
mp 2050 8055 2533
= 5 2155
* 2156 0
= 8058 1
= 1 3033
= 3033 2167
refl 2167
law 8062
subst 8061 1 0 2533 8063
subst 8060 2167 8058 8064 8063
subst 8059 2167 173 2533 8065
= 1 8058
* 3216 0
mul0 3216
law 8069
= 8058 3881
refl 8058
law 8072
subst 8071 2156 3216 3432 8073
subst 8059 8068 0 8070 8074
subst 8067 8058 0 8075 8073
subst 3849 8058 173 8066 8076
mp 3857 3866 8077
intro 8078
mp 196 8079 3893
intro 8080
mp 3850 3856 8081
mp 307 3848 8082
= 17 2155
= 2155 117
imp 2157 8085
+ 2156 1
= 8087 2156
imp 8088 89
all 8089
imp 8090 89
+ 2167 2155
= 8092 132
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
imp 8091 8097
imp 8098 89
imp 2162 8099
imp 8100 89
imp 8086 8101
imp 8102 89
imp 2157 3918
= 727 2156
imp 8105 89
all 8106
imp 8107 89
+ 2167 117
= 8109 132
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
imp 8108 8114
imp 8115 89
imp 2162 8116
imp 8117 89
imp 8104 8118
imp 8119 89
imp 2157 3936
= 624 2156
imp 8122 89
all 8123
imp 8124 89
+ 2167 132
= 8126 257
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
imp 8125 8131
imp 8132 89
imp 2162 8133
imp 8134 89
imp 8121 8135
imp 8136 89
imp 2157 2908
= 2168 257
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 2166 8143
imp 8144 89
imp 2162 8145
imp 8146 89
imp 8138 8147
imp 8148 89
imp 8149 2802
imp 8137 8150
imp 2157 3968
= 174 2156
imp 8153 89
all 8154
imp 8155 89
+ 2167 17
= 8157 574
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
imp 8156 8162
imp 8163 89
imp 2162 8164
imp 8165 89
imp 8152 8166
imp 8167 89
imp 2157 2941
= 2168 574
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
imp 2166 8174
imp 8175 89
imp 2162 8176
imp 8177 89
imp 8169 8178
imp 8179 89
imp 8180 109
imp 8168 8181
all 8182
spec 4017 2156 4018
spec 8183 17 8184
spec 8151 2155 8185
mp 8120 8186 2533
= 8092 117
imp 8188 89
imp 8091 8189
imp 8190 89
+ 3033 1
= 8192 132
imp 8193 89
imp 2166 8194
imp 8195 89
imp 8196 8149
= 8192 257
imp 8198 89
imp 2166 8199
imp 8200 89
imp 8201 8180
all 8202
spec 4044 2156 4045
spec 8203 1 8204
spec 8197 2155 8205
spec 97 2156 2533
mp 8091 2533 8207
+ 51 8092
= 4051 8209
+ 3033 2155
+ 1 8211
= 4054 8212
= 132 8211
imp 8213 8214
spec 4063 8092 4064
spec 8215 51 8216
* 2156 17
= 8218 1
* 2156 198
* 2156 6
= 8221 1
+ 51 8211
= 1 8223
= 8223 294
= 8211 1
+ 4075 3215
+ 4095 3215
= 8228 1
+ 4074 3215
+ 1 8230
+ 4094 3215
+ 5 8232
= 8233 8
= 8232 1
+ 1507 3215
+ 1 8236
+ 4093 3215
+ 5 8238
= 8239 8
= 8238 1
+ 1 4744
+ 5 4746
= 8243 8
refl 8242
law 8245
subst 8244 4744 4640 4772 8246
spec 4798 3215 4799
subst 8241 8242 4672 8247 8248
subst 8241 4672 4553 4699 8249
refl 8237
law 8251
subst 8240 8236 4553 8250 8252
spec 4808 3215 4809
subst 8235 8237 4586 8253 8254
subst 8235 4586 4464 4613 8255
refl 8231
law 8257
subst 8234 8230 4464 8256 8258
spec 4818 3215 4819
subst 8229 8231 4497 8259 8260
subst 8229 4497 4375 4524 8261
+ 4075 2155
+ 4095 2155
= 8264 4816
refl 8263
law 8266
subst 8265 2155 3215 3427 8267
+ 1 2155
= 8211 8269
= 3033 1
= 3033 64
subst 8272 2156 3216 3432 8063
subst 8271 3547 4075 4962 8273
refl 8092
law 8275
subst 8270 2167 4075 8274 8276
subst 8226 8263 8227 8268 8277
subst 8226 8227 4375 8262 8278
refl 8209
law 8280
subst 8225 8092 4375 8279 8281
subst 8224 8209 4376 8282 8281
* 3216 198
* 3216 6
= 8285 3547
refl 8284
law 8287
subst 8286 198 294 5254 8288
= 8221 5258
refl 8220
law 8291
subst 8290 2156 3216 3432 8292
subst 8222 8284 5085 8289 8293
subst 8222 5085 4376 5184 8294
subst 8222 4376 8209 8283 8295
= 8218 2167
refl 3033
law 8298
subst 8297 5 198 2533 8299
subst 8219 8220 8209 8296 8300
= 1 8218
subst 8302 3033 361 2533 8299
subst 4068 3033 8209 8301 8303
subst 4067 361 8209 8304 5295
mp 8210 8217 8305
subst 2908 117 8092 8306 5299
mp 8188 8208 8307
intro 8308
mp 8191 8206 8309
mp 8103 8187 8310
mp 8084 2533 8311
intro 8312
gen 8313
mp 201 8083 8314
intro 8315
dne 8316
mp 8057 2533 8317
intro 8318
gen 8319
mp 8007 8056 8320
intro 8321
dne 8322
intro 8323
intro 8324
intro 8325
gen 8326
gen 8327
gen 8328
mp 2186 8004 8329
intro 8330
+ 1991 1
= 8332 1177
imp 8333 89
all 8334
imp 8335 89
+ 1182 625
= 17 8337
imp 8338 89
all 8339
imp 8340 89
imp 8341 89
imp 8336 8342
imp 8343 89
imp 8344 89
imp 1269 8345
imp 8346 89
imp 8347 89
imp 237 8348
imp 8349 89
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
= 173 1
imp 3087 8357
imp 8356 8358
= 624 3131
imp 8360 89
all 8361
imp 8362 89
+ 3136 132
= 17 8364
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
imp 8363 8369
imp 8370 89
imp 8371 89
imp 3129 8372
imp 8373 89
imp 8374 89
imp 237 8375
imp 8376 89
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
all 8381
imp 8382 89
imp 3156 109
imp 8383 8384
all 8385
spec 2882 17 2883
spec 8386 6 8387
spec 8359 1 8388
mp 2050 8389 2533
mp 2144 8390 2533
intro 8391
intro 8392
gen 8393
gen 8394
gen 8395
mp 2150 8331 8396
intro 8397
imp 2121 2154
imp 2154 2121
imp 8400 89
imp 8399 8401
imp 8402 89
imp 1323 8403
imp 3738 8404
= 1270 2091
imp 8406 89
all 8407
imp 8408 89
+ 2096 623
= 17 8410
imp 8411 89
all 8412
imp 8413 89
imp 8414 89
imp 8409 8415
imp 8416 89
imp 8417 89
imp 3714 8418
imp 8419 89
imp 8420 89
imp 237 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
= 1299 1177
imp 8430 89
all 8431
imp 8432 89
+ 1182 361
= 17 8434
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
imp 8433 8439
imp 8440 89
imp 8441 89
imp 1269 8442
imp 8443 89
imp 8444 89
imp 237 8445
imp 8446 89
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
all 8451
imp 8452 89
imp 191 8011
imp 8011 191
imp 8455 89
imp 8454 8456
imp 8457 89
imp 8453 8458
imp 8429 8459
all 8460
imp 191 2154
imp 2154 191
imp 8463 89
imp 8462 8464
imp 8465 89
imp 1323 8466
imp 8429 8467
all 8468
all 8469
spec 1347 51 2533
spec 8470 5 8471
spec 8461 51 8472
spec 8405 1 8473
spec 2116 221 2533
mp 3738 8474 8475
mp 1965 8476 2533
intro 8477
gen 8478
gen 8479
mp 2133 8398 8480
intro 8481
imp 2087 931
all 8483
all 8484
imp 8485 2105
imp 8486 89
imp 8487 89
imp 237 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
s 6529
+ 8497 1
= 8498 2091
imp 8499 89
all 8500
imp 8501 89
+ 2096 6529
= 17 8503
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
imp 8502 8508
imp 8509 89
imp 8510 89
imp 8485 8511
imp 8512 89
imp 8513 89
imp 237 8514
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
imp 8519 89
all 8520
imp 8521 89
imp 958 8522
spec 892 1 2533
spec 891 0 8524
spec 8523 51 8525
spec 292 1 2533
mp 292 8526 8527
subst 8496 55 1 4929 8528
gen 8529
mp 2117 8482 8530
intro 8531
+ 51 1909
= 294 8533
+ 1 5667
= 13 8535
= 5 5667
imp 8536 8537
spec 46 1 2533
spec 45 1909 8539
spec 8538 51 8540
= 2692 1
* 6 221
* 173 221
= 8544 1
+ 51 5667
= 1 8546
= 8546 294
refl 8533
law 8549
subst 8548 1909 4559 5721 8550
subst 8547 8533 4560 8551 8550
* 2692 3214
* 5438 3214
= 8554 1
+ 3214 4093
spec 3246 4093 3252
* 5 3214
+ 3458 8558
* 17 3214
+ 3458 8560
= 8561 1
+ 3214 8558
+ 3214 8560
= 8564 3244
= 8560 1
* 5 51
+ 8567 8567
* 17 51
+ 8569 8569
= 8570 1
+ 5 8567
+ 17 8569
= 8573 25
spec 53 5 2533
refl 8572
law 8576
subst 8574 8567 5 8575 8577
+ 1 8569
= 8570 8579
refl 8568
law 8581
subst 8580 8567 5 8575 8582
subst 8571 8572 4093 8578 8583
* 17 294
+ 8569 70
= 8585 8586
* 117 8
+ 153 316
= 8588 8589
all 8590
spec 74 5 2533
spec 8591 51 8592
spec 8587 51 8593
subst 8566 8568 4093 8584 8594
refl 8563
law 8596
subst 8565 8558 4093 8595 8597
+ 1 8560
= 8561 8599
refl 8559
law 8601
subst 8600 3458 3214 3505 8602
subst 8562 8563 8556 8598 8603
* 5438 1
+ 55 70
= 8605 8606
spec 2696 5 2697
spec 8607 3214 8608
subst 8555 8559 8556 8604 8609
subst 8555 8556 4560 8557 8610
* 2692 221
* 5438 221
= 8613 8605
refl 8612
law 8615
subst 8614 221 3214 3422 8616
= 8544 3559
= 1 5680
= 5680 1
= 7426 198
add0 5
law 8622
refl 5241
law 8624
subst 8621 5240 5 8623 8625
addS 5 0
law 8627
subst 8620 5241 6 8626 8628
refl 4758
law 8630
subst 8619 4758 6 8629 8631
subst 8357 4758 2692 5683 8632
refl 8543
law 8634
subst 8618 6 2692 8633 8635
subst 8545 8612 8553 8617 8636
subst 8545 8553 4560 8611 8637
subst 8545 4560 8533 8552 8638
= 174 2426
imp 8640 89
all 8641
imp 8642 89
imp 8643 1266
all 8644
all 8645
* 5545 5
s 8647
= 727 8648
imp 8649 89
all 8650
imp 8651 89
* 1 8648
+ 8653 117
= 17 8654
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
imp 8652 8659
imp 8660 89
imp 8661 89
imp 8646 8662
imp 8663 89
imp 8664 89
imp 237 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
= 1 8544
imp 8673 8674
imp 8356 8675
= 174 2750
imp 8677 89
all 8678
imp 8679 89
imp 8680 1266
all 8681
all 8682
* 2424 5
s 8684
= 727 8685
imp 8686 89
all 8687
imp 8688 89
* 1 8685
+ 8690 117
= 17 8691
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
imp 8689 8696
imp 8697 89
imp 8698 89
imp 8683 8699
imp 8700 89
imp 8701 89
imp 237 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
= 1 1251
imp 8710 8711
imp 8383 8712
all 8713
imp 2053 2007
imp 8715 89
imp 8716 89
imp 237 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
imp 8725 8711
imp 2878 8726
all 8727
all 8728
spec 2025 221 2533
spec 8729 17 8730
spec 8714 6 8731
spec 8676 198 8732
mp 2050 8733 2533
mp 2077 8734 2533
subst 2145 8543 8533 8639 8735
= 1 6
refl 198
law 8738
subst 8737 198 294 5254 8739
subst 8542 198 8533 8736 8740
mp 8534 8541 8741
intro 8742
intro 8743
gen 8744
gen 8745
gen 8746
mp 2083 8532 8747
intro 8748
s 6538
+ 8750 1
= 8751 1993
imp 8752 89
all 8753
imp 8754 89
+ 1998 6538
= 17 8756
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
imp 8755 8761
imp 8762 89
imp 8763 89
imp 1990 8764
imp 8765 89
imp 8766 89
imp 237 8767
imp 8768 89
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
all 8773
imp 8774 89
imp 8643 1107
all 8776
all 8777
= 624 8648
imp 8779 89
all 8780
imp 8781 89
+ 8653 132
= 17 8783
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
imp 8782 8788
imp 8789 89
imp 8790 89
imp 8778 8791
imp 8792 89
imp 8793 89
imp 237 8794
imp 8795 89
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
imp 8778 8662
imp 8803 89
imp 8804 89
imp 237 8805
imp 8806 89
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
all 8811
imp 8812 89
imp 8813 109
imp 8802 8814
imp 8680 7227
all 8816
all 8817
= 624 8685
imp 8819 89
all 8820
imp 8821 89
+ 8690 132
= 17 8823
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
imp 8822 8828
imp 8829 89
imp 8830 89
imp 8818 8831
imp 8832 89
imp 8833 89
imp 237 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 8818 8699
imp 8843 89
imp 8844 89
imp 237 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
all 8851
imp 8852 89
imp 8853 109
imp 8842 8854
all 8855
imp 990 7312
all 8857
all 8858
imp 8859 1074
imp 8860 89
imp 8861 89
imp 237 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
imp 8859 1025
imp 8871 89
imp 8872 89
imp 237 8873
imp 8874 89
imp 8875 89
all 8876
imp 8877 89
imp 8878 89
all 8879
imp 8880 89
imp 8881 109
imp 8870 8882
all 8883
all 8884
spec 1090 117 2533
spec 8885 173 8886
spec 8856 1 8887
spec 8815 2019 8888
mp 2018 8889 2533
s 6956
+ 8891 1
= 8892 8648
imp 8893 89
all 8894
imp 8895 89
+ 8653 6956
= 17 8897
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
imp 8896 8902
imp 8903 89
imp 8904 89
imp 8778 8905
imp 8906 89
imp 8907 89
imp 237 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 7189 8916
imp 745 7227
all 8918
all 8919
imp 8920 839
imp 8921 89
imp 8922 89
imp 237 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 855 7227
all 8932
all 8933
* 117 752
s 8935
+ 8936 1
= 8937 864
imp 8938 89
all 8939
imp 8940 89
+ 869 8935
= 17 8942
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
imp 8941 8947
imp 8948 89
imp 8949 89
imp 8934 8950
imp 8951 89
imp 8952 89
imp 237 8953
imp 8954 89
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
all 8959
imp 8960 89
imp 8931 8961
all 8962
spec 892 117 2533
spec 8963 17 8964
spec 8917 5 8965
mp 1085 8966 2533
mp 8775 8890 8967
intro 8968
intro 8969
gen 8970
gen 8971
gen 8972
gen 8973
mp 2026 8749 8974
intro 8975
imp 307 555
imp 555 307
imp 8978 89
imp 8977 8979
imp 8980 89
imp 1323 8981
imp 3799 8982
= 1270 224
imp 8984 89
all 8985
imp 8986 89
+ 229 623
= 17 8988
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
imp 8987 8993
imp 8994 89
imp 8995 89
imp 1366 8996
imp 8997 89
imp 8998 89
imp 237 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
imp 191 422
imp 422 191
imp 9009 89
imp 9008 9010
imp 9011 89
imp 8453 9012
imp 9007 9013
all 9014
imp 191 555
imp 555 191
imp 9017 89
imp 9016 9018
imp 9019 89
imp 1323 9020
imp 9007 9021
all 9022
all 9023
spec 1347 0 2533
spec 9024 5 9025
spec 9015 0 9026
spec 8983 1 9027
mp 3799 9028 3838
mp 1965 9029 2533
intro 9030
gen 9031
gen 9032
mp 1982 8976 9033
intro 9034
spec 1391 1 2533
= 1270 5635
imp 9037 89
all 9038
imp 9039 89
+ 5640 623
= 17 9041
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
imp 9040 9046
imp 9047 89
imp 9048 89
imp 5630 9049
imp 9050 89
imp 9051 89
imp 237 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
all 9058
imp 9059 89
subst 9060 5 0 2533 2533
mp 1390 9036 9061
subst 1927 1 0 9062 2533
mp 1937 2533 9063
intro 9064
intro 9065
mp 1967 2533 9066
= 17 198
imp 9068 89
all 9069
spec 400 5 2533
= 0 5
imp 9072 89
= 2 17
imp 9074 89
all 9075
imp 9076 89
spec 3852 5 3853
spec 102 5 2533
mp 9077 9078 9079
subst 196 0 5 2533 3892
mp 1408 2533 9081
intro 9082
mp 9073 9080 9083
mp 303 9071 9084
= 17 1923
imp 9086 89
all 9087
imp 9088 89
= 173 3559
imp 9090 89
imp 3663 9091
imp 9092 89
imp 9093 89
all 9094
= 174 625
imp 9096 89
all 9097
imp 9098 89
imp 9099 1266
all 9100
all 9101
* 1298 5
s 9103
= 1270 9104
imp 9105 89
all 9106
imp 9107 89
* 1 9104
+ 9109 623
= 17 9110
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
imp 9108 9115
imp 9116 89
imp 9117 89
imp 9102 9118
imp 9119 89
imp 9120 89
imp 237 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
all 9127
imp 9128 89
imp 3666 975
imp 9130 89
imp 9131 89
imp 237 9132
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
all 9138
imp 9139 89
= 5 3559
imp 9141 89
imp 2144 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 9140 9147
all 9148
spec 1047 221 2533
spec 9149 1 9150
spec 9148 6 9151
= 8332 5635
imp 9153 89
all 9154
imp 9155 89
+ 5640 625
= 17 9157
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
imp 9156 9162
imp 9163 89
imp 9164 89
imp 5630 9165
imp 9166 89
imp 9167 89
imp 237 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
subst 9176 17 198 2533 2533
mp 9129 9152 9177
imp 2144 307
imp 3663 307
all 9180
spec 1052 221 2533
spec 298 51 2533
mp 1485 9182 9183
spec 9181 5 9184
spec 9179 1 9185
mp 3663 9186 2533
mp 307 3848 9187
= 132 1923
imp 9189 89
all 9190
imp 9191 89
spec 9190 1 2533
+ 51 1923
= 4051 9194
+ 1 1909
= 4054 9196
= 132 1909
imp 9197 9198
spec 4063 1923 4064
spec 9199 51 9200
* 17 221
= 9202 1
* 198 221
= 8543 1
= 1 8533
= 8533 294
= 1909 1
+ 1507 51
= 5670 1
+ 1 4756
= 5679 8
refl 9211
law 9213
subst 9212 4756 294 4762 9214
spec 4798 51 4799
subst 9210 9211 4684 9215 9216
subst 9210 4684 4551 4689 9217
= 1909 4756
= 1908 1
= 1908 64
refl 1490
law 9222
subst 9221 221 3214 3422 9223
subst 9220 3515 1507 4940 9224
refl 1923
law 9226
subst 9219 1490 1507 9225 9227
subst 9208 9209 4551 9218 9228
refl 9194
law 9230
subst 9207 1923 4551 9229 9231
subst 9206 9194 4552 9232 9231
* 294 3214
= 8553 1
+ 3214 1507
spec 3246 1507 3252
* 1 3214
+ 3458 9238
= 8559 1
+ 3214 9238
= 8563 3244
= 8558 1
+ 52 52
= 8568 1
+ 1 52
= 8572 8
spec 53 1 2533
refl 9246
law 9249
subst 9247 52 1 9248 9250
+ 1 8567
= 8568 9252
refl 9244
law 9254
subst 9253 52 1 9248 9255
subst 9245 9246 1507 9251 9256
* 5 294
+ 8567 59
= 9258 9259
spec 74 1 2533
spec 73 51 9261
spec 9260 51 9262
subst 9243 9244 1507 9257 9263
refl 9241
law 9265
subst 9242 9238 1507 9264 9266
+ 1 8558
= 8559 9268
refl 9239
law 9270
subst 9269 3458 3214 3505 9271
subst 9240 9241 9236 9267 9272
spec 2696 1 2697
spec 2695 3214 9274
subst 9235 9239 9236 9273 9275
subst 9235 9236 4552 9237 9276
* 294 221
= 8612 2693
refl 9278
law 9280
subst 9279 221 3214 3422 9281
= 8543 3559
refl 9204
law 9284
subst 9283 198 294 5254 9285
subst 9205 9278 9234 9282 9286
subst 9205 9234 4552 9277 9287
subst 9205 4552 9194 9233 9288
= 9202 3559
refl 1251
law 9291
subst 9290 5 198 2533 9292
subst 9203 9204 9194 9289 9293
subst 4068 1251 9194 9294 2533
subst 4067 361 9194 9295 5295
mp 9195 9201 9296
mp 2344 9193 9297
intro 9298
mp 9192 2533 9299
intro 9300
gen 9301
mp 201 9188 9302
intro 9303
dne 9304
intro 9305
mp 9090 2533 2533
intro 9307
intro 9308
mp 9092 2533 9309
intro 9310
dne 9311
mp 9090 9306 9312
intro 9313
mp 3663 2533 2533
intro 9315
intro 9316
mp 9092 2533 9317
intro 9318
dne 9319
mp 3663 9314 9320
intro 9321
mp 9093 9322 2533
mp 2347 2533 9323
intro 9324
gen 9325
mp 9095 9178 9326
intro 9327
dne 9328
mp 9089 2533 9329
intro 9330
gen 9331
mp 9070 9085 9332
intro 9333
dne 9334
intro 9335
mp 1968 9067 9336
intro 9337
intro 9338
gen 9339
gen 9340
mp 1974 9035 9341
intro 9342
= 0 1507
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
imp 9348 1937
imp 1937 9348
imp 9350 89
imp 9349 9351
spec 1932 0 2533
mp 9350 2533 2533
intro 9354
intro 9355
mp 9352 9353 9356
intro 9357
dne 9358
mp 1937 9359 2533
+ 0 0
= 0 9361
spec 9345 0 2533
= 1 9361
add0 0
law 9365
refl 9361
law 9367
subst 9364 9361 0 9366 9368
mp 9362 9363 9369
intro 9370
mp 9347 9360 9371
intro 9372
mp 1938 9343 9373
intro 9374
imp 1479 196
+ 1908 1
= 9377 17
imp 9378 89
imp 1489 9379
imp 9380 89
imp 9381 89
all 9382
imp 9383 89
imp 1485 9384
imp 9385 89
imp 9376 9386
imp 9387 89
imp 9388 89
all 9389
spec 1439 1 2533
spec 1438 221 9391
imp 1479 1460
= 1491 117
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
imp 1489 9398
imp 9399 89
imp 1485 9400
imp 9401 89
imp 9393 9402
imp 9403 89
imp 9404 89
all 9405
imp 1883 89
all 9407
imp 9408 89
spec 1477 5 2533
spec 9409 221 9410
= 17 1909
spec 2345 5 2533
imp 1479 1408
+ 5661 1
= 9415 117
imp 9416 89
imp 1489 9417
imp 9418 89
imp 9419 89
all 9420
imp 9421 89
imp 1485 9422
imp 9423 89
imp 9414 9424
imp 9425 89
imp 1479 1407
* 221 117
+ 9428 1
= 9429 132
imp 9430 89
imp 1489 9431
imp 9432 89
imp 9433 89
all 9434
imp 9435 89
imp 1485 9436
imp 9437 89
imp 9427 9438
imp 9439 89
imp 1479 1441
= 1491 132
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
imp 1489 9446
imp 9447 89
imp 1485 9448
imp 9449 89
imp 9441 9450
imp 9451 89
imp 9452 9416
imp 9440 9453
= 9415 257
imp 9455 89
imp 1489 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
imp 1485 9461
imp 9462 89
imp 9414 9463
imp 9464 89
imp 1479 2908
= 1491 257
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
imp 1489 9471
imp 9472 89
imp 1485 9473
imp 9474 89
imp 9466 9475
imp 9476 89
= 9377 132
imp 9477 9478
imp 9465 9479
all 9480
= 1414 574
imp 9482 89
imp 1413 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
imp 555 9488
imp 9489 89
imp 1409 9490
imp 9491 89
imp 1407 2941
= 1443 574
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
imp 485 9498
imp 9499 89
imp 555 9500
imp 9501 89
imp 9493 9502
imp 9503 89
= 1393 257
imp 9504 9505
imp 9492 9506
all 9507
all 9508
spec 1625 17 2533
spec 9509 221 9510
spec 9481 5 9511
spec 9454 1 9512
mp 9426 9513 2533
mp 9404 9514 2533
= 5667 9415
imp 9452 959
= 117 1507
imp 9518 89
all 9519
imp 9520 89
imp 9521 89
all 9517
imp 9522 9523
imp 9523 9522
imp 9525 89
imp 9524 9526
spec 1906 17 2533
mp 9524 2533 2533
intro 9529
intro 9530
mp 9527 9528 9531
intro 9532
dne 9533
mp 9522 9534 2533
spec 9517 1 9535
mp 9404 9536 2533
subst 1480 1 51 9537 6022
subst 9516 51 1 9538 5719
subst 5669 9377 17 9515 9539
subst 5668 1909 17 9540 5719
mp 9412 9413 9541
intro 9542
mp 2347 2533 9543
intro 9544
gen 9545
mp 9406 9411 9546
intro 9547
dne 9548
mp 9089 2533 9549
intro 9550
gen 9551
mp 9390 9392 9552
intro 9553
dne 9554
intro 9555
mp 1928 2533 9556
= 17 1507
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
subst 1460 5 1923 2533 6086
spec 1921 1 2533
subst 1899 1923 5 9563 9564
mp 9562 2533 9565
intro 9566
gen 9567
mp 1926 2533 9568
intro 9569
dne 9570
intro 9571
mp 1929 9557 9572
intro 9573
gen 9574
mp 1933 9375 9575
intro 9576
spec 1915 1 2533
imp 1920 1914
imp 1914 1920
imp 9580 89
imp 9579 9581
spec 1520 1923 2533
mp 9579 2533 2533
intro 9584
intro 9585
mp 9582 9583 9586
intro 9587
dne 9588
mp 1920 9589 2533
mp 1914 9578 9590
intro 9591
gen 9592
mp 1922 9577 9593
intro 9594
= 1490 5667
imp 9596 89
spec 1912 5 2533
spec 9597 1 9598
mp 1910 9599 2533
mp 89 2533 9600
intro 9601
gen 9602
mp 1912 2533 9603
intro 9604
dne 9605
intro 9606
gen 9607
mp 1916 9595 9608
intro 9609
imp 209 89
s 5667
+ 9612 1
= 9613 5667
imp 9614 89
all 9615
imp 9616 89
spec 186 1909 2533
+ 5667 1
= 9619 5667
imp 9620 89
all 9621
imp 9622 89
+ 9428 51
s 9624
+ 9625 1
= 9626 9624
imp 9627 89
all 9628
imp 9629 89
+ 9624 1
= 9631 5
imp 9632 89
all 9633
imp 9634 89
= 9626 5
imp 9636 89
all 9637
imp 9638 89
imp 9635 9639
imp 9630 9640
+ 5757 51
s 9642
+ 9643 1
= 9644 17
imp 9645 89
all 9646
imp 9647 89
= 9644 5
imp 9649 89
all 9650
imp 9651 89
imp 113 9652
imp 9648 9653
all 9654
s 1909
spec 130 9656 2533
spec 9655 1909 9657
spec 9641 1909 9658
* 221 173
+ 9660 1
= 9661 5667
imp 9662 89
all 9663
imp 9664 89
= 9613 9660
imp 9666 89
all 9667
imp 9668 89
* 221 361
= 9626 9670
imp 9671 89
all 9672
imp 9673 89
+ 9670 1
= 9675 5
imp 9676 89
all 9677
imp 9678 89
imp 9679 9639
imp 9674 9680
* 221 6
spec 9655 9682 9657
spec 9681 1909 9683
= 9656 9682
= 9612 1
imp 9686 9639
spec 115 9656 2533
spec 9687 9682 9688
= 1 9660
= 9660 1
* 3214 5438
= 9692 1
+ 5438 5438
= 9694 1
+ 17 5438
+ 51 9696
= 9697 294
refl 4687
law 9699
subst 9698 4686 4559 5678 9700
+ 5438 1
= 9702 5675
spec 3250 5 3251
spec 9703 2692 9704
subst 9695 4687 4560 9701 9705
* 51 5438
+ 9707 9707
= 9708 1
+ 5438 9707
= 9710 9702
= 9707 1
+ 3480 2674
= 9713 1
+ 51 2674
= 9715 294
refl 5137
law 9717
subst 9716 223 5 2684 9718
= 9713 5705
refl 5134
law 9721
subst 9720 3480 51 3485 9722
subst 9714 5137 2692 9719 9723
spec 3497 5 3503
subst 9712 5134 2692 9724 9725
refl 5131
law 9727
subst 9711 5044 2692 9726 9728
+ 1 9707
= 9708 9730
refl 5128
law 9732
subst 9731 5044 2692 9726 9733
subst 9709 5131 5123 9729 9734
spec 3517 2692 3518
subst 9693 5128 5123 9735 9736
subst 9693 5123 4560 9706 9737
* 3214 6
* 3214 173
= 9740 3515
refl 9739
law 9742
subst 9741 6 2692 8633 9743
* 1 173
= 9660 9745
refl 9682
law 9747
subst 9746 221 3214 3422 9748
subst 9691 9739 5115 9744 9749
subst 9691 5115 4560 9738 9750
subst 9690 9682 4560 9751 9748
+ 4559 51
+ 51 5671
+ 9754 51
= 9755 1
+ 51 5670
+ 51 5672
= 9758 294
refl 9757
law 9760
subst 9759 5670 4559 5693 9761
+ 9754 1
+ 51 5687
= 9763 9764
spec 3250 4093 3251
spec 9765 51 9766
subst 9756 9757 4560 9762 9767
s 4559
= 1 9755
+ 4559 0
s 9771
+ 9754 0
s 9773
= 9774 198
add0 4559
law 9776
refl 9772
law 9778
subst 9775 9771 4559 9777 9779
addS 4559 0
law 9781
subst 9756 9772 9769 9780 9782
refl 9753
law 9784
subst 9770 9753 9769 9783 9785
= 9612 198
refl 9656
law 9788
subst 9787 1909 4559 5721 9789
subst 9686 9769 9753 9786 9790
subst 9686 9753 4560 9768 9791
subst 9686 4560 9682 9752 9792
mp 9685 9689 9793
mp 9669 9684 9794
= 9377 5667
imp 9796 89
all 9797
imp 9798 89
= 9661 1908
imp 9800 89
all 9801
imp 9802 89
= 9675 5661
imp 9804 89
all 9805
imp 9806 89
= 9415 5
imp 9808 89
all 9809
imp 9810 89
imp 9811 9679
imp 9807 9812
* 221 623
+ 9814 1
= 9815 17
imp 9816 89
all 9817
imp 9818 89
= 9815 5
imp 9820 89
all 9821
imp 9822 89
imp 113 9823
imp 9819 9824
all 9825
spec 130 9682 2533
spec 9826 1490 9827
spec 9813 1909 9828
= 222 221
imp 9830 89
all 9831
imp 9832 89
= 727 5
imp 9834 89
all 9835
imp 9836 89
= 9675 1908
imp 9838 89
all 9839
imp 9840 89
imp 9837 9841
imp 9833 9842
= 9415 1908
imp 9844 89
all 9845
imp 9846 89
imp 113 9847
imp 9833 9848
all 9849
= 9415 153
imp 9851 89
all 9852
imp 9853 89
imp 113 9854
imp 2154 9855
all 9856
all 9857
spec 162 221 2533
spec 9858 221 9859
spec 9850 6 9860
spec 9843 1 9861
spec 97 221 2533
mp 9833 9862 9863
spec 621 1 2533
spec 620 5 9865
mp 9611 9866 2533
mp 191 9864 9867
mp 9803 9829 9868
imp 9220 9811
spec 115 1490 2533
spec 9870 1909 9871
mp 1910 9872 2533
mp 9799 9869 9873
mp 9665 9795 9874
mp 9617 9659 9875
spec 97 1909 2533
mp 9623 9876 9877
mp 9617 9618 9878
mp 89 2533 9879
intro 9880
+ 5662 1
= 9882 5661
imp 9883 89
all 9884
imp 9885 89
spec 186 1908 2533
= 9415 5661
imp 9888 89
all 9889
imp 9890 89
s 9428
+ 9892 1
= 9893 9428
imp 9894 89
all 9895
imp 9896 89
= 9429 5
imp 9898 89
all 9899
imp 9900 89
= 9893 5
imp 9902 89
all 9903
imp 9904 89
imp 9901 9905
imp 9897 9906
+ 5758 1
= 9908 17
imp 9909 89
all 9910
imp 9911 89
= 9908 5
imp 9913 89
all 9914
imp 9915 89
imp 113 9916
imp 9912 9917
all 9918
spec 130 2091 2533
spec 9919 1908 9920
spec 9907 1908 9921
= 9377 5661
imp 9923 89
all 9924
imp 9925 89
= 9882 1908
imp 9927 89
all 9928
imp 9929 89
= 9893 5661
imp 9931 89
all 9932
imp 9933 89
imp 9811 9905
imp 9934 9935
spec 9919 1490 9920
spec 9936 1908 9937
= 2091 1490
imp 5663 9905
spec 115 2091 2533
spec 9940 1490 9941
= 1 1908
subst 9943 1490 1909 2533 9223
subst 5663 1909 1490 9944 5747
mp 9939 9942 9945
mp 9930 9938 9946
spec 9850 1 9860
spec 9849 5 9948
mp 9833 9949 9863
mp 209 9950 2533
mp 9926 9947 9951
mp 9886 9922 9952
spec 97 1908 2533
mp 9891 9953 9954
mp 9886 9887 9955
mp 89 2533 9956
intro 9957
mp 9611 9881 9958
intro 9959
dne 9960
intro 9961
gen 9962
gen 9963
mp 1913 9610 9964
intro 9965
imp 9404 1503
spec 1505 5 2533
spec 9967 1 9968
mp 1502 9969 2533
= 1490 17
imp 9971 89
all 9972
imp 9973 89
imp 9561 9974
imp 9974 9561
imp 9976 89
imp 9975 9977
spec 1520 5 2533
mp 9976 2533 2533
intro 9980
intro 9981
mp 9978 9979 9982
intro 9983
dne 9984
imp 196 9974
imp 9974 196
imp 9987 89
imp 9986 9988
= 1490 117
imp 9990 89
all 9991
imp 9992 89
imp 196 9993
imp 9993 196
imp 9995 89
imp 9994 9996
imp 9997 89
imp 9404 9998
= 70 132
imp 10000 89
all 10001
imp 10002 89
imp 196 10003
imp 10003 196
imp 10005 89
imp 10004 10006
imp 10007 89
imp 1883 10008
all 10009
spec 1861 5 2533
spec 10010 221 10011
spec 9999 1 10012
mp 1502 10013 2533
mp 9986 2533 2533
intro 10015
intro 10016
mp 9989 10014 10017
intro 10018
dne 10019
mp 196 10020 2533
mp 9974 9985 10021
mp 9561 2533 10022
intro 10023
mp 197 9970 10024
intro 10025
gen 10026
intro 10027
mp 1902 2533 10028
imp 1502 89
all 10030
spec 1477 1 2533
spec 1476 221 10032
= 0 51
= 294 51
imp 10035 89
all 10036
imp 10037 89
spec 3862 51 3863
spec 298 0 2533
mp 10038 10039 10040
imp 9404 959
spec 10042 1 2533
mp 1502 10043 2533
imp 9404 196
all 10045
imp 9561 10046
imp 10046 9561
imp 10048 89
imp 10047 10049
spec 1897 5 2533
mp 10047 2533 2533
intro 10052
intro 10053
mp 10050 10051 10054
intro 10055
dne 10056
mp 9561 10057 2533
spec 10045 1 10058
mp 1502 10059 2533
subst 1480 1 0 10060 6022
subst 3849 1 51 10044 10061
mp 10034 10041 10062
mp 89 2533 10063
intro 10064
gen 10065
mp 10031 10033 10066
intro 10067
dne 10068
intro 10069
intro 10070
mp 1903 10029 10071
intro 10072
gen 10073
mp 1907 9966 10074
intro 10075
+ 17 1908
+ 0 1490
= 10077 10078
imp 10079 89
all 10080
imp 10081 89
imp 10082 89
all 10083
imp 10084 89
+ 117 69
+ 0 70
= 10086 10087
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
imp 1473 196
all 10095
imp 307 10096
imp 10094 10097
spec 1889 1 2533
spec 1888 0 10099
spec 10098 221 10100
imp 1515 10085
spec 1672 221 2533
spec 10102 1 10103
spec 1520 1 2533
mp 1516 2533 2533
intro 10106
intro 10107
mp 1519 10105 10108
intro 10109
dne 10110
mp 1511 10111 2533
mp 1515 10104 10112
mp 10085 10101 10113
= 3214 221
spec 1483 51 2533
mp 10115 10116 3782
intro 10117
mp 1485 10114 10118
intro 10119
mp 1893 2533 10120
mp 1517 2533 2533
intro 10122
intro 10123
mp 1519 10105 10124
intro 10125
dne 10126
imp 10085 1515
spec 1556 221 2533
spec 10128 1 10129
+ 117 1908
= 10131 10078
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
+ 132 1908
+ 17 1490
= 10139 10140
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
spec 10045 1 2533
mp 1502 10148 2533
+ 117 1490
= 10077 10150
imp 10151 89
all 10152
imp 10153 89
imp 10154 89
all 10155
imp 10156 89
= 10131 10140
imp 10158 89
all 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
imp 10164 10157
all 10165
spec 1580 221 2533
spec 10166 1 10167
spec 10165 5 10168
+ 132 1490
= 10077 10170
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
all 10175
imp 10176 89
imp 9404 10177
+ 257 316
= 1546 10179
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
all 10184
imp 10185 89
imp 1883 10186
all 10187
spec 1637 5 2533
spec 10188 221 10189
spec 10178 1 10190
mp 1502 10191 2533
mp 10157 10169 10192
subst 10147 1 0 10149 10193
mp 10138 2533 10194
intro 10195
gen 10196
mp 10031 10033 10197
intro 10198
dne 10199
mp 10085 10130 10200
mp 1515 10127 10201
intro 10202
mp 1894 10121 10203
intro 10204
gen 10205
mp 1898 10076 10206
intro 10207
= 727 17
imp 10209 89
all 10210
imp 10211 89
= 174 132
imp 10213 89
all 10214
imp 10215 89
imp 1413 109
imp 10216 10217
imp 1725 10218
all 10219
spec 1715 5 2533
spec 10220 1 10221
spec 1713 17 10222
+ 257 153
= 10224 1627
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
all 10229
imp 10230 89
+ 574 1560
= 1559 10232
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
+ 574 1558
= 10240 1561
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
imp 10247 1568
imp 10239 10248
+ 117 1796
= 6568 10250
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
= 6568 2276
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
imp 2283 10264
imp 10257 10265
all 10266
all 10267
spec 1737 5 2533
spec 10268 1 10269
spec 1735 117 10270
spec 10249 17 10271
imp 1407 2908
= 1443 257
imp 10274 89
all 10275
imp 10276 89
imp 10277 89
imp 485 10278
imp 10279 89
imp 555 10280
imp 10281 89
imp 10273 10282
imp 10283 89
= 1569 10232
imp 10285 89
all 10286
imp 10287 89
imp 10288 89
all 10289
imp 10290 89
imp 10284 10291
+ 581 316
= 1546 10293
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
all 10298
imp 10299 89
imp 5394 10300
all 10301
spec 1637 117 2533
spec 10302 5 10303
spec 10292 1 10304
mp 1883 10305 2533
mp 10186 10272 10306
mp 10231 10307 2533
mp 1634 10223 10308
mp 1880 2533 2533
intro 10310
intro 10311
mp 1882 2533 10312
intro 10313
dne 10314
= 294 623
imp 10316 89
all 10317
imp 10318 89
= 624 5
imp 10320 89
all 10321
imp 10322 89
imp 10323 307
imp 10319 10324
imp 113 307
imp 303 10326
all 10327
spec 130 51 2533
spec 10328 173 10329
spec 10325 5 10330
= 2 117
imp 10332 89
all 10333
imp 10334 89
imp 102 298
spec 180 0 2533
spec 10336 17 10337
spec 102 17 2533
mp 10335 10338 10339
mp 3861 10331 10340
mp 10212 10341 2533
mp 303 10315 10342
mp 441 2533 2533
intro 10344
intro 10345
mp 1878 10343 10346
intro 10347
dne 10348
mp 441 10309 10349
mp 10212 10350 2533
intro 10351
gen 10352
intro 10353
intro 10354
gen 10355
gen 10356
gen 10357
mp 1890 10208 10358
intro 10359
+ 132 153
= 10361 1547
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
+ 0 1560
= 1569 10369
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
all 10374
imp 10375 89
imp 10376 1535
spec 1556 5 2533
spec 10377 17 10378
+ 257 1558
= 10380 1561
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
all 10385
imp 10386 89
+ 17 1640
= 10388 1653
imp 10389 89
all 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
imp 1725 10395
all 10396
spec 1580 5 2533
spec 10397 1 10398
spec 1578 17 10399
+ 257 1560
= 1569 10401
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 1454 10408
imp 1408 2908
= 1462 257
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
imp 441 10415
imp 10416 89
imp 303 10417
imp 10418 89
imp 10410 10419
imp 10420 89
+ 574 316
= 1546 10422
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
all 10427
imp 10428 89
imp 10421 10429
all 10430
spec 1637 17 2533
spec 10431 5 10432
spec 10409 1 10433
mp 1473 10434 2533
mp 1634 10400 10435
subst 10387 1 0 2533 10436
mp 10368 10379 10437
intro 10438
mp 1854 2533 10439
imp 1407 196
= 1443 0
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
imp 485 10446
imp 10447 89
imp 555 10448
imp 10449 89
imp 10441 10450
imp 10451 89
imp 10452 89
all 10453
imp 1846 89
all 10455
imp 10456 89
spec 1477 0 2533
spec 10457 5 10458
imp 2894 196
= 2910 0
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
imp 1413 10465
imp 10466 89
imp 422 10467
imp 10468 89
imp 10460 10469
imp 10470 89
imp 10471 196
spec 1848 17 2533
spec 10472 1 10473
mp 10452 10474 2533
= 10380 10369
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 10482 109
imp 109 10482
imp 10484 89
imp 10483 10485
= 17 132
imp 2894 10487
= 727 132
imp 10489 89
all 10490
imp 10491 89
+ 1560 117
= 10493 257
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
imp 10492 10498
imp 10499 89
imp 422 10500
imp 10501 89
imp 10488 10502
imp 10503 89
+ 574 1640
+ 0 1643
= 10505 10506
imp 10507 89
all 10508
imp 10509 89
imp 10510 89
all 10511
imp 10512 89
imp 10513 1602
imp 1602 10513
imp 10515 89
imp 10514 10516
imp 10517 89
imp 10471 10518
imp 10504 10519
imp 1766 3968
= 1769 574
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
imp 573 10526
imp 10527 89
imp 1228 10528
imp 10529 89
imp 10521 10530
imp 10531 89
imp 1766 196
= 1782 0
imp 10534 89
all 10535
imp 10536 89
imp 10537 89
imp 1595 10538
imp 10539 89
imp 1228 10540
imp 10541 89
imp 10533 10542
imp 10543 89
+ 581 1794
+ 0 1796
= 10545 10546
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 10553 109
imp 109 10553
imp 10555 89
imp 10554 10556
imp 10557 89
imp 10544 10558
imp 10532 10559
all 10560
= 257 0
imp 10562 4001
= 294 574
imp 10564 89
all 10565
imp 10566 89
+ 1796 17
= 10568 581
imp 10569 89
all 10570
imp 10571 89
imp 10572 89
imp 745 10573
imp 10574 89
imp 10567 10575
imp 10576 89
imp 10563 10577
imp 10578 89
imp 10562 1460
+ 1796 5
= 10581 117
imp 10582 89
all 10583
imp 10584 89
imp 10585 89
imp 2928 10586
imp 10587 89
imp 10567 10588
imp 10589 89
imp 10580 10590
imp 10591 89
+ 752 6309
+ 132 6312
= 10593 10594
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
imp 10601 109
imp 109 10601
imp 10603 89
imp 10602 10604
imp 10605 89
imp 10592 10606
imp 10579 10607
all 10608
all 10609
= 574 0
imp 10611 1767
= 294 581
imp 10613 89
all 10614
imp 10615 89
+ 6312 17
= 10617 132
imp 10618 89
all 10619
imp 10620 89
imp 10621 89
imp 990 10622
imp 10623 89
imp 10616 10624
imp 10625 89
imp 10612 10626
imp 10627 89
imp 10611 1460
= 7 581
imp 10630 89
all 10631
imp 10632 89
+ 6312 5
= 10634 117
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
imp 10633 10639
imp 10640 89
imp 10616 10641
imp 10642 89
imp 10629 10643
imp 10644 89
+ 132 6342
= 6482 10646
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
imp 10653 109
imp 109 10653
imp 10655 89
imp 10654 10656
imp 10657 89
imp 10645 10658
imp 10628 10659
all 10660
all 10661
all 10662
spec 1815 17 2533
spec 10663 117 10664
spec 10610 0 10665
spec 10561 5 10666
spec 10520 1 10667
mp 1829 10668 2533
mp 10452 10669 2533
mp 10483 2533 2533
intro 10671
intro 10672
mp 10486 10670 10673
intro 10674
dne 10675
= 316 132
imp 10677 89
all 10678
imp 10679 89
= 1560 5
imp 10681 89
all 10682
imp 10683 89
= 10388 10506
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
imp 10684 10691
spec 1672 17 2533
spec 10692 117 10693
mp 10680 10694 2533
mp 10482 10676 10695
subst 1602 1 0 10475 10696
mp 1408 2533 10697
intro 10698
gen 10699
mp 10454 10459 10700
intro 10701
dne 10702
intro 10703
mp 1855 10440 10704
intro 10705
intro 10706
gen 10707
gen 10708
gen 10709
mp 1862 10360 10710
intro 10711
= 0 0
imp 1408 10713
+ 70 0
= 10715 0
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
imp 303 10720
imp 10721 89
imp 303 10722
imp 10723 89
imp 10714 10724
imp 10725 89
= 1818 0
imp 10727 89
all 10728
imp 10729 89
imp 10730 89
imp 802 10731
imp 10732 89
imp 555 10733
imp 10734 89
imp 1409 10735
imp 10736 89
imp 10452 109
imp 10737 10738
imp 2894 1408
+ 1560 17
= 10741 0
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
imp 10216 10746
imp 10747 89
imp 422 10748
imp 10749 89
imp 10740 10750
imp 10751 89
imp 10471 109
imp 10752 10753
all 10754
all 10739
all 10756
spec 1834 0 2533
spec 10757 5 10758
spec 10755 1 10759
spec 10739 0 10760
mp 1846 10761 2533
intro 3892
mp 10714 2533 10763
mp 303 2533 2533
* 5 0
+ 10766 0
= 10767 0
spec 10717 0 2533
+ 7165 0
= 10770 1
= 10770 5238
mul0 5
law 10773
refl 10767
law 10775
subst 10772 10766 0 10774 10776
subst 10771 9361 0 9366 10777
mp 10768 10769 10778
intro 10779
mp 10719 10765 10780
intro 10781
intro 10782
mp 10723 10764 10783
intro 10784
mp 10726 10762 10785
intro 10786
gen 10787
gen 10788
mp 1849 10712 10789
intro 10790
imp 1407 89
imp 10492 1820
imp 10793 89
= 10741 257
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
imp 10216 10799
imp 10800 89
= 117 17
imp 1585 10796
imp 10803 89
imp 10802 89
imp 109 10805
= 624 257
imp 10807 89
all 10808
imp 10809 89
+ 1558 117
= 10811 257
imp 10812 89
imp 10810 10813
imp 10814 89
= 2454 574
imp 10816 89
all 10817
imp 10818 89
+ 2597 132
= 10820 574
imp 10821 89
imp 10819 10822
imp 10823 89
+ 1640 1
= 10825 574
imp 10826 89
imp 2928 10827
imp 10828 89
imp 2588 89
imp 37 10830
imp 10831 89
imp 10829 10832
imp 10824 10833
= 2749 581
imp 10835 89
all 10836
imp 10837 89
+ 6589 257
= 10839 581
imp 10840 89
imp 10838 10841
imp 10842 89
+ 1794 1
= 10844 581
imp 10845 89
imp 10633 10846
imp 10847 89
= 257 1
imp 10849 89
imp 1601 10850
imp 10851 89
imp 10848 10852
imp 10843 10853
all 10854
= 727 752
imp 10856 89
all 10857
imp 10858 89
* 581 132
+ 10860 17
= 10861 752
imp 10862 89
imp 10859 10863
imp 10864 89
= 7 752
imp 10866 89
all 10867
imp 10868 89
+ 6309 1
= 10870 752
imp 10871 89
imp 10869 10872
imp 10873 89
= 132 5
imp 10875 1603
imp 10876 89
imp 10874 10877
imp 10865 10878
all 10879
all 10880
= 727 785
imp 10882 89
all 10883
imp 10884 89
* 752 117
+ 10886 17
= 10887 785
imp 10888 89
imp 10885 10889
imp 10890 89
= 7 785
imp 10892 89
all 10893
imp 10894 89
+ 6340 1
= 10896 785
imp 10897 89
imp 10895 10898
imp 10899 89
imp 10900 1605
imp 10891 10901
all 10902
all 10903
all 10904
= 1587 2416
imp 10906 89
imp 1585 10907
imp 10908 89
= 1596 2416
imp 10910 89
imp 1595 10911
imp 10912 89
imp 10913 1605
imp 10909 10914
all 10915
all 10916
all 10917
all 10918
spec 1612 257 2533
spec 10919 132 10920
spec 10905 5 10921
spec 10881 117 10922
spec 10855 1 10923
spec 10834 17 10924
mp 10815 10925 2533
mp 10804 10926 2533
mp 10802 2533 2533
intro 10928
intro 10929
mp 10806 10927 10930
intro 10931
dne 10932
intro 10933
mp 1585 2533 2533
mp 10795 10935 2533
intro 10936
mp 10804 10934 10937
mp 10802 2533 10938
intro 10939
gen 10940
mp 10797 2533 10941
intro 10942
dne 10943
intro 10944
mp 10798 2533 2533
intro 10946
intro 10947
mp 10800 2533 10948
intro 10949
dne 10950
mp 10798 10945 10951
intro 10952
mp 10216 2533 2533
intro 10954
intro 10955
mp 10800 2533 10956
intro 10957
dne 10958
mp 10216 10953 10959
intro 10960
= 5 132
imp 2894 10962
imp 422 10801
imp 10964 89
imp 10963 10965
mp 10964 2533 2533
intro 10967
intro 10968
mp 10966 2533 10969
intro 10970
dne 10971
= 0 117
imp 10973 89
= 2 132
imp 10975 89
all 10976
imp 10977 89
spec 3852 117 3853
spec 102 117 2533
mp 10978 10979 10980
subst 196 0 117 2533 3892
mp 2894 2533 10982
intro 10983
mp 10974 10981 10984
mp 422 10972 10985
mp 10801 10961 10986
intro 10987
mp 10492 2533 2533
mp 1819 10989 2533
intro 10990
mp 10794 10988 10991
mp 37 2533 10992
intro 10993
gen 10994
mp 1821 2533 10995
intro 10996
dne 10997
intro 10998
mp 1822 2533 2533
intro 11000
intro 11001
mp 1824 2533 11002
intro 11003
dne 11004
mp 1822 10999 11005
intro 11006
mp 802 2533 2533
intro 11008
intro 11009
mp 1824 2533 11010
intro 11011
dne 11012
mp 802 11007 11013
intro 11014
mp 1826 2533 2533
intro 11016
intro 11017
mp 1828 2533 11018
intro 11019
dne 11020
= 0 17
imp 11022 89
spec 3852 17 3853
mp 10335 11024 10339
subst 196 0 17 2533 3892
mp 1407 2533 11026
intro 11027
mp 11023 11025 11028
mp 555 11021 11029
mp 1825 11015 11030
mp 109 2533 11031
intro 11032
mp 1442 2533 2533
intro 11034
intro 11035
mp 1453 2533 11036
intro 11037
dne 11038
mp 1407 11039 2533
subst 1480 1 117 11040 6022
mp 1817 2533 2533
intro 11042
intro 11043
mp 1828 2533 11044
intro 11045
dne 11046
mp 1407 11047 2533
subst 1602 117 1 11041 11048
mp 109 2533 11049
intro 11050
mp 10792 11033 11051
intro 11052
dne 11053
intro 11054
intro 11055
gen 11056
gen 11057
gen 11058
gen 11059
mp 1835 10791 11060
intro 11061
imp 1766 89
= 6463 6322
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
all 11068
imp 11069 89
= 727 574
imp 11071 89
all 11072
imp 11073 89
imp 2928 1602
imp 11074 11075
imp 11070 11076
imp 10633 109
imp 990 11078
imp 6359 11079
all 11080
spec 1715 132 2533
spec 11081 5 11082
spec 11077 1 11083
= 1795 2276
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
all 11089
imp 11090 89
+ 257 1796
= 2275 11092
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
+ 574 6312
= 6463 11100
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
all 11105
imp 11106 89
= 6405 6322
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
all 11112
imp 11113 89
imp 11114 11070
imp 11107 11115
= 6482 6352
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
all 11121
imp 11122 89
imp 6359 11123
imp 6489 11124
all 11125
spec 6400 5 6401
spec 11126 117 11127
spec 11116 1 11128
imp 10562 2908
= 10581 257
imp 11131 89
all 11132
imp 11133 89
imp 11134 89
imp 2928 11135
imp 11136 89
imp 10567 11137
imp 11138 89
imp 11130 11139
imp 11140 89
+ 17 6309
= 11142 11100
imp 11143 89
all 11144
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
imp 11141 11149
spec 10302 132 10303
spec 11150 5 11151
mp 1780 11152 2533
mp 11099 11129 11153
+ 257 6309
= 11155 6322
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
all 11160
imp 11161 89
imp 11162 11114
imp 6413 11163
= 6425 6352
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
imp 6359 11171
imp 6432 11172
all 11173
spec 6400 117 6401
spec 11174 17 11175
spec 11164 1 11176
mp 1804 11177 2533
+ 17 1794
= 11179 1797
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
all 11184
imp 11185 89
+ 117 6309
= 11187 6322
imp 11188 89
all 11189
imp 11190 89
imp 11191 89
all 11192
imp 11193 89
= 11142 6464
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
all 11199
imp 11200 89
imp 11194 11201
+ 17 6340
= 11203 6343
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
all 11208
imp 11209 89
imp 6359 11210
all 11211
spec 1580 132 2533
spec 11212 1 11213
spec 11202 17 11214
imp 10562 1441
= 10581 132
imp 11217 89
all 11218
imp 11219 89
imp 11220 89
imp 2928 11221
imp 11222 89
imp 10567 11223
imp 11224 89
imp 11216 11225
imp 11226 89
= 11142 6406
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 11227 11234
spec 10431 132 10432
spec 11235 1 11236
mp 1793 11237 2533
mp 11186 11215 11238
mp 10264 11178 11239
mp 11091 11154 11240
mp 2283 11084 11241
mp 1777 2533 2533
intro 11243
intro 11244
mp 1779 2533 11245
intro 11246
dne 11247
= 0 132
imp 11249 89
= 2 257
imp 11251 89
all 11252
imp 11253 89
spec 3852 132 3853
spec 102 132 2533
mp 11254 11255 11256
subst 196 0 132 2533 3892
mp 1766 2533 11258
intro 11259
mp 11250 11257 11260
mp 1228 11248 11261
mp 573 2533 2533
intro 11263
intro 11264
mp 1775 11262 11265
intro 11266
dne 11267
mp 573 11242 11268
mp 1790 2533 2533
intro 11270
intro 11271
mp 1792 2533 11272
intro 11273
dne 11274
mp 1228 11275 11261
mp 1595 2533 2533
intro 11277
intro 11278
mp 1788 11276 11279
intro 11280
dne 11281
mp 1595 11269 11282
mp 109 2533 11283
intro 11284
mp 1781 2533 2533
intro 11286
intro 11287
mp 1792 2533 11288
intro 11289
dne 11290
mp 1766 11291 2533
subst 1480 1 17 11292 6022
+ 257 1749
+ 132 48
= 11294 11295
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
all 11300
imp 11301 89
imp 11302 10802
imp 10802 11302
imp 11304 89
imp 11303 11305
+ 574 1749
= 11307 1751
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
all 11312
imp 11313 89
imp 11314 2588
imp 2588 11314
imp 11316 89
imp 11315 11317
imp 11318 89
spec 1764 117 2533
spec 11319 17 11320
mp 11303 2533 2533
intro 11322
intro 11323
mp 11306 11321 11324
intro 11325
dne 11326
+ 257 70
= 5374 11328
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
subst 11335 132 0 2533 2533
mp 11302 11327 11336
subst 2588 17 1 11293 11337
mp 1768 2533 2533
intro 11339
intro 11340
mp 1779 2533 11341
intro 11342
dne 11343
mp 1766 11344 2533
subst 1602 117 1 11338 11345
mp 109 2533 11346
intro 11347
mp 11063 11285 11348
intro 11349
dne 11350
intro 11351
mp 1805 2533 11352
= 2275 1797
imp 11354 89
all 11355
imp 11356 89
imp 11357 89
all 11358
imp 11359 89
= 1795 10250
imp 11361 89
all 11362
imp 11363 89
imp 11364 89
all 11365
imp 11366 89
= 6405 10594
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
imp 11070 11114
imp 11374 11375
spec 11174 5 11175
spec 11376 17 11377
= 11142 10594
imp 11379 89
all 11380
imp 11381 89
imp 11382 89
all 11383
imp 11384 89
imp 11070 11385
spec 11212 5 11213
spec 11386 117 11387
mp 11099 11388 11153
mp 11367 11378 11389
subst 1460 5 1 2533 6086
subst 11234 1 5 11391 11238
mp 11360 11390 11392
intro 11393
mp 1806 11353 11394
intro 11395
intro 11396
intro 11397
gen 11398
gen 11399
gen 11400
gen 11401
gen 11402
mp 1816 11062 11403
intro 11404
* 0 17
+ 132 11406
= 11407 1
= 1750 1
= 1750 118
spec 49 1 2533
refl 1751
law 11412
subst 11410 48 0 11411 11413
subst 11409 7425 17 7429 11414
subst 11408 1751 17 11415 2533
= 1 11407
= 11407 133
spec 49 5 2533
refl 1750
law 11420
subst 11418 1749 0 11419 11421
subst 11408 2994 117 2996 11422
subst 11417 1750 117 11423 11421
subst 2588 1750 17 11416 11424
mp 10802 2533 11425
intro 11426
gen 11427
mp 1754 2533 11428
intro 11429
dne 11430
mp 37 2533 11431
intro 11432
gen 11433
mp 1757 2533 11434
intro 11435
dne 11436
intro 11437
mp 1759 2533 11438
+ 132 1749
= 11440 1751
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
+ 17 1749
= 11448 1751
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
spec 1747 0 2533
spec 11455 5 11456
subst 11447 5 1 2533 11457
intro 11458
mp 1760 11439 11459
intro 11460
gen 11461
gen 11462
mp 1765 11405 11463
intro 11464
+ 5 7165
+ 5 70
= 11466 11467
imp 11468 89
all 11469
imp 11470 89
spec 1744 0 2533
+ 1 10766
= 11473 11473
spec 11469 0 2533
refl 11473
law 11476
mp 11474 11475 11477
intro 11478
mp 11471 11472 11479
intro 11480
gen 11481
gen 11482
mp 1748 11465 11483
intro 11484
= 11155 10594
imp 11486 89
all 11487
imp 11488 89
imp 11489 89
all 11490
+ 257 6342
= 6425 11492
imp 11493 89
all 11494
imp 11495 89
imp 11496 89
all 11497
imp 11498 89
+ 752 6370
+ 574 6372
= 11500 11501
imp 11502 89
all 11503
imp 11504 89
imp 11505 89
all 11506
imp 11507 89
* 752 138
+ 581 11509
= 11510 11492
imp 11511 89
all 11512
imp 11513 89
spec 11506 140 2533
* 581 140
+ 574 11516
* 581 25
+ 132 11518
= 11517 11519
spec 11512 25 2533
= 11510 1
+ 7858 6309
* 752 132
+ 581 11524
* 752 17
+ 11525 11526
= 11527 1
+ 257 6433
+ 11529 6309
+ 574 10886
+ 11531 11526
= 11532 1
+ 11155 6433
+ 574 11526
+ 11535 10886
= 11536 1
+ 10594 6433
+ 6482 10886
= 11539 1
* 1 581
+ 6906 132
+ 11541 11542
* 752 140
+ 257 11544
= 1 11545
= 11545 1
+ 11541 6906
+ 132 11548
+ 991 8935
+ 257 11550
= 11551 1
+ 132 6906
+ 11541 11553
+ 257 8935
+ 991 11555
+ 991 1
= 11556 11557
spec 2707 6906 2708
refl 11554
law 11560
subst 11558 11553 11542 11559 11561
+ 257 11557
+ 991 2705
= 11563 11564
+ 574 8
+ 574 1
+ 5 11567
= 11566 11568
all 11569
spec 34 132 2533
spec 11570 11541 11571
spec 11565 6906 11572
subst 11552 11554 11543 11562 11573
= 11545 2705
= 11544 1
* 581 42
* 752 1701
= 11578 1
+ 6312 6433
+ 6340 10886
= 11581 1
+ 11541 6433
+ 991 10886
= 11584 11557
* 1 752
= 6342 11586
spec 66 581 2533
spec 11587 17 11588
refl 11583
law 11590
subst 11585 6433 6906 11589 11591
+ 1 10886
= 11581 11593
spec 11587 1 11588
refl 11580
law 11596
subst 11594 6312 11541 11595 11597
subst 11582 11583 11548 11592 11598
* 752 8
+ 6340 6342
= 11600 11601
* 785 8
+ 6370 6372
= 11603 11604
all 11605
spec 74 581 2533
spec 11606 1 11607
spec 11602 17 11608
subst 11579 11580 11548 11599 11609
= 11544 6342
spec 7420 1 7421
refl 11518
law 11613
subst 11611 25 42 11612 11614
subst 11576 11577 11548 11610 11615
refl 11519
law 11617
subst 11575 11518 11548 11616 11618
subst 11547 11549 11543 11574 11619
subst 11546 11519 11543 11620 11618
+ 11541 132
+ 11622 6906
+ 991 257
+ 11624 8935
= 11625 1
+ 11624 1
= 11627 11564
* 17 785
+ 11629 5
+ 11630 1
+ 11629 8
= 11631 11632
all 11633
spec 23 11541 2533
spec 11634 132 11635
spec 11628 6906 11636
subst 11626 11554 11543 11562 11637
+ 11622 6433
+ 11624 10886
= 11640 11627
refl 11639
law 11642
subst 11641 6433 6906 11589 11643
= 11539 11593
= 6482 1
+ 132 11541
spec 2707 11541 2708
= 6482 2705
refl 10594
law 11650
subst 11649 6312 11541 11595 11651
subst 11646 11647 11622 11648 11652
refl 11538
law 11654
subst 11645 10594 11622 11653 11655
subst 11540 11639 11623 11644 11656
subst 11540 11623 11543 11638 11657
subst 11540 11543 11519 11621 11658
= 11536 11593
refl 11534
law 11661
subst 11660 11155 10594 2533 11662
subst 11537 11538 11519 11659 11663
+ 6906 257
+ 820 11665
= 1 11536
+ 820 257
+ 11668 6906
* 17 752
+ 11670 574
+ 11671 8935
= 11672 1
+ 257 6906
+ 820 11674
+ 574 8935
+ 11670 11676
+ 11670 1
= 11677 11678
+ 1 574
= 11567 11680
spec 15 257 2533
spec 11681 6906 11682
refl 11675
law 11684
subst 11679 11674 11665 11683 11685
+ 11671 1
+ 11670 11567
= 11687 11688
* 117 785
+ 11690 5
+ 11691 1
+ 11690 8
= 11692 11693
all 11694
spec 23 820 2533
spec 11695 257 11696
spec 11689 6906 11697
subst 11673 11675 11666 11686 11698
+ 11668 6433
+ 11671 10886
= 11701 11687
refl 11700
law 11703
subst 11702 6433 6906 11589 11704
= 11535 1
+ 257 820
spec 11681 820 11682
= 11535 11567
spec 11587 5 11588
refl 11155
law 11711
subst 11709 6309 820 11710 11712
subst 11706 11707 11668 11708 11713
subst 11660 11155 11668 11714 11662
subst 11537 11700 11669 11705 11715
subst 11537 11669 11666 11699 11716
subst 11667 11534 11666 11717 11662
+ 11665 820
+ 8935 574
+ 11720 11670
= 11721 1
+ 6906 11668
+ 8935 11678
+ 8935 1
+ 11670 11725
= 11724 11726
* 132 785
+ 11728 8
+ 11728 1
+ 5 11730
= 11729 11731
all 11732
spec 34 6906 2533
spec 11733 820 11734
spec 11727 257 11735
+ 6906 11707
+ 574 11670
+ 8935 11738
= 11739 11725
refl 11737
law 11741
subst 11740 11707 11668 11708 11742
+ 11720 1
+ 8935 11567
= 11744 11745
+ 11728 5
+ 11747 1
= 11748 11729
all 11749
spec 23 6906 2533
spec 11750 257 11751
spec 11746 820 11752
subst 11722 11737 11723 11743 11753
subst 11722 11723 11666 11736 11754
+ 11665 6309
+ 11720 11526
= 11757 11744
refl 11756
law 11759
subst 11758 6309 820 11710 11760
+ 1 11526
= 11532 11762
= 11531 1
= 11531 11567
refl 11529
law 11766
subst 11765 6433 6906 11589 11767
subst 11764 11674 11665 11683 11768
refl 11530
law 11770
subst 11763 11529 11665 11769 11771
subst 11533 11756 11719 11761 11772
subst 11533 11719 11666 11755 11773
subst 11533 11666 11534 11718 11774
subst 11533 11534 11519 11664 11775
= 11527 11762
refl 11523
law 11778
subst 11777 7858 11529 2533 11779
subst 11528 11530 11519 11776 11780
+ 6956 574
+ 820 11782
= 1 11527
+ 11782 820
* 132 752
+ 11786 581
+ 11787 11670
= 11788 1
+ 820 574
+ 6956 11790
+ 11786 11678
+ 11786 1
+ 11670 11793
= 11792 11794
* 257 785
+ 11796 8
+ 11796 1
+ 5 11798
= 11797 11799
all 11800
spec 34 6956 2533
spec 11801 820 11802
spec 11795 574 11803
+ 574 820
+ 6956 11805
+ 581 11670
+ 11786 11807
= 11808 11793
+ 581 1
+ 1 581
= 11810 11811
spec 15 574 2533
spec 11812 820 11813
refl 11806
law 11815
subst 11809 11805 11790 11814 11816
+ 11787 1
+ 11786 11810
= 11818 11819
+ 11796 5
+ 11821 1
= 11822 11797
all 11823
spec 23 6956 2533
spec 11824 574 11825
spec 11820 820 11826
subst 11789 11806 11791 11817 11827
subst 11789 11791 11783 11804 11828
+ 11782 6309
+ 11787 11526
= 11831 11818
refl 11830
law 11833
subst 11832 6309 820 11710 11834
= 11525 1
+ 574 6956
spec 11812 6956 11813
= 11525 11810
spec 11587 117 11588
refl 7858
law 11841
subst 11839 7857 6956 11840 11842
subst 11836 11837 11782 11838 11843
subst 11777 7858 11782 11844 11779
subst 11528 11830 11785 11835 11845
subst 11528 11785 11783 11829 11846
subst 11784 11523 11783 11847 11779
+ 820 6956
+ 574 11849
+ 11670 11786
+ 581 11851
= 11852 1
+ 820 11837
+ 581 11786
+ 11670 11855
= 11856 11678
refl 11854
law 11858
subst 11857 11837 11782 11838 11859
+ 581 11678
+ 11670 11810
= 11861 11862
+ 752 8
+ 752 1
+ 5 11865
= 11864 11866
all 11867
spec 34 574 2533
spec 11868 820 11869
spec 11863 6956 11870
subst 11853 11854 11783 11860 11871
= 11510 11810
= 11509 1
* 581 1701
* 752 1639
= 11876 1
+ 6309 7857
+ 11526 11524
= 11879 1
+ 820 7857
+ 11670 11524
= 11882 11678
refl 11881
law 11884
subst 11883 7857 6956 11840 11885
+ 1 11524
= 11879 11887
refl 11878
law 11889
subst 11888 6309 820 11710 11890
subst 11880 11881 11849 11886 11891
* 752 25
+ 11526 6342
= 11893 11894
spec 11606 5 11607
spec 11895 117 11896
subst 11877 11878 11849 11892 11897
= 11509 6342
spec 5276 5 5277
refl 11516
law 11901
subst 11899 140 1701 11900 11902
subst 11874 11875 11849 11898 11903
refl 11517
law 11905
subst 11873 11516 11849 11904 11906
subst 11522 11850 11783 11872 11907
subst 11522 11783 11523 11848 11908
subst 11522 11523 11519 11781 11909
mp 11520 11521 11910
intro 11911
mp 11514 11515 11912
intro 11913
mp 11508 2533 11914
intro 11915
gen 11916
mp 11488 2533 11917
intro 11918
dne 11919
mp 11499 2533 11920
intro 11921
gen 11922
mp 11491 2533 11923
intro 11924
dne 11925
mp 11374 2533 11926
intro 11927
gen 11928
mp 1656 2533 11929
intro 11930
dne 11931
mp 11367 2533 11932
intro 11933
gen 11934
mp 1659 2533 11935
intro 11936
dne 11937
intro 11938
intro 11939
gen 11940
gen 11941
gen 11942
gen 11943
mp 1738 11485 11944
intro 11945
imp 342 1602
imp 126 11947
spec 219 5 2533
spec 11948 1 11949
+ 5 132
= 727 11951
imp 11952 89
all 11953
imp 11954 89
imp 11955 126
imp 1732 11956
+ 5 257
= 174 11958
imp 11959 89
all 11960
imp 11961 89
imp 11962 113
imp 2283 11963
all 11964
spec 1709 17 2533
spec 11965 5 11966
spec 11957 1 11967
mp 1568 11968 2533
= 118 1701
imp 11970 89
all 11971
imp 11972 89
imp 697 9837
imp 10492 11974
= 624 17
imp 11976 89
all 11977
imp 11978 89
imp 113 10323
imp 11979 11980
all 11981
spec 130 6 2533
spec 11982 17 11983
spec 11975 42 11984
mp 802 11985 2533
spec 11971 1 2533
mp 2620 11987 11612
intro 11988
mp 11973 11986 11989
mp 1705 11969 11990
mp 113 11950 11991
= 7 1642
imp 11993 89
all 11994
imp 11995 89
= 174 11951
imp 11997 89
all 11998
imp 11999 89
imp 12000 113
imp 1725 12001
spec 11965 1 11966
spec 12002 5 12003
+ 132 1643
= 10388 12005
imp 12006 89
all 12007
imp 12008 89
imp 12009 89
all 12010
imp 12011 89
imp 1732 12012
= 11179 10250
imp 12014 89
all 12015
imp 12016 89
imp 12017 89
all 12018
imp 12019 89
imp 2283 12020
all 12021
spec 1580 17 2533
spec 12022 5 12023
spec 12013 1 12024
mp 1568 12025 2533
mp 1577 12004 12026
= 118 1642
imp 12028 89
all 12029
imp 12030 89
imp 697 191
imp 10216 12032
imp 113 9837
imp 10212 12034
all 12035
spec 130 198 2533
spec 12036 17 12037
spec 12033 2602 12038
mp 485 12039 2533
= 18 2602
spec 12029 5 2533
spec 7420 5 7421
mp 12041 12042 12043
intro 12044
mp 12031 12040 12045
mp 11996 12027 12046
mp 209 11992 12047
intro 12048
intro 12049
intro 12050
gen 12051
gen 12052
gen 12053
mp 1716 11946 12054
intro 12055
= 174 17
imp 12057 89
all 12058
imp 12059 89
spec 186 5 2533
+ 1701 1
= 12062 17
imp 12063 89
all 12064
imp 12065 89
= 727 1639
imp 12067 89
all 12068
imp 12069 89
+ 1639 1
= 12071 5
imp 12072 89
all 12073
imp 12074 89
imp 12075 9837
imp 12070 12076
spec 11982 42 11983
spec 12077 5 12078
mp 1705 12079 2533
imp 191 12075
imp 1725 12081
+ 17 257
+ 12083 1
= 12084 5
imp 12085 89
all 12086
imp 12087 89
imp 191 12088
imp 2283 12089
all 12090
spec 1699 17 2533
spec 12091 1 12092
spec 12082 5 12093
mp 1577 12094 12026
imp 350 485
spec 621 5 2533
spec 12096 1 12097
mp 205 12098 2533
mp 441 12095 12099
mp 12066 12080 12100
mp 12060 12061 12101
intro 12102
dne 12103
intro 12104
intro 12105
gen 12106
gen 12107
gen 12108
mp 1710 12056 12109
intro 12110
= 25 173
imp 12112 89
all 12113
imp 12114 89
= 118 361
imp 12116 89
all 12117
imp 12118 89
imp 9837 126
imp 12119 12120
= 133 17
imp 12122 89
all 12123
imp 12124 89
imp 113 697
imp 12125 12126
all 12127
spec 130 5 2533
spec 12128 6 12129
spec 12121 1 12130
spec 107 5 2533
mp 12115 12131 12132
mp 191 12133 2533
= 7907 17
imp 12135 89
all 12136
imp 12137 89
= 164 17
imp 12139 89
all 12140
imp 12141 89
= 7907 140
imp 12143 89
all 12144
imp 12145 89
+ 132 257
+ 12147 1
= 12148 138
imp 12149 89
all 12150
imp 12151 89
= 139 5
imp 12153 89
all 12154
imp 12155 89
= 12148 5
imp 12157 89
all 12158
imp 12159 89
imp 12156 12160
imp 12152 12161
+ 257 574
+ 12163 1
= 12164 17
imp 12165 89
all 12166
imp 12167 89
= 12164 5
imp 12169 89
all 12170
imp 12171 89
imp 113 12172
imp 12168 12173
all 12174
spec 130 1642 2533
spec 12175 25 12176
spec 12162 5 12177
= 118 117
imp 12179 89
all 12180
imp 12181 89
= 133 132
imp 12183 89
all 12184
imp 12185 89
= 2705 5
imp 12187 89
all 12188
imp 12189 89
= 12148 7910
imp 12191 89
all 12192
imp 12193 89
imp 12190 12194
imp 12186 12195
= 2705 257
imp 12197 89
all 12198
imp 12199 89
+ 257 17
+ 12201 1
= 12202 537
imp 12203 89
all 12204
imp 12205 89
imp 113 12206
imp 12200 12207
all 12208
= 11567 117
imp 12210 89
all 12211
imp 12212 89
+ 5436 1
= 12214 140
imp 12215 89
all 12216
imp 12217 89
imp 113 12218
imp 12213 12219
all 12220
all 12221
spec 149 17 2533
spec 12222 17 12223
spec 12209 117 12224
spec 12196 1 12225
spec 97 17 2533
mp 12182 12226 12227
= 1643 5
imp 12229 89
all 12230
imp 12231 89
imp 197 12190
imp 12232 12233
spec 1060 117 2533
spec 12234 1 12235
+ 138 1643
= 1652 12237
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
all 12242
imp 12243 89
imp 12244 10684
imp 10684 12244
imp 12246 89
imp 12245 12247
+ 12201 1796
= 1795 12249
imp 12250 89
all 12251
imp 12252 89
imp 12253 89
all 12254
imp 12255 89
imp 12256 12232
imp 12232 12256
imp 12258 89
imp 12257 12259
imp 12260 89
+ 1674 6312
= 11187 12262
imp 12263 89
all 12264
imp 12265 89
imp 12266 89
all 12267
imp 12268 89
= 1796 5
imp 12270 89
all 12271
imp 12272 89
imp 12269 12273
imp 12273 12269
imp 12275 89
imp 12274 12276
imp 12277 89
all 12278
spec 1689 117 2533
spec 12279 17 12280
spec 12261 1 12281
mp 12245 2533 2533
intro 12283
intro 12284
mp 12248 12282 12285
intro 12286
dne 12287
= 1 140
refl 25
law 12290
subst 12289 25 5 2533 12291
subst 11091 5 25 12292 2533
mp 12244 12288 12293
mp 10684 12236 12294
mp 197 12295 2533
mp 697 12228 12296
mp 12146 12178 12297
= 140 1
imp 12299 12156
spec 115 25 2533
spec 12300 5 12301
mp 110 12302 2533
mp 12142 12298 12303
intro 12304
imp 2802 89
imp 10323 12306
spec 194 17 2533
spec 12307 5 12308
mp 10212 12309 2533
= 2994 1
= 2994 118
subst 1480 1 0 2533 6022
refl 7425
law 12314
subst 12312 0 1 12313 12315
subst 12311 25 5 2533 12316
= 1 2994
subst 12318 7425 17 7429 12315
subst 2802 7425 5 12317 12319
mp 37 12310 12320
intro 12321
mp 197 12305 12322
mp 12138 2533 12323
intro 12324
gen 12325
mp 112 12134 12326
intro 12327
dne 12328
intro 12329
intro 12330
gen 12331
gen 12332
gen 12333
mp 1700 12111 12334
intro 12335
imp 10691 10684
spec 1556 17 2533
spec 12337 1 12338
+ 1674 1558
+ 2994 1560
= 12340 12341
imp 12342 89
all 12343
imp 12344 89
imp 12345 89
all 12346
imp 12347 89
+ 1642 1640
+ 7425 1643
= 12349 12350
imp 12351 89
all 12352
imp 12353 89
imp 12354 89
all 12355
imp 12356 89
= 1717 10506
imp 12358 89
all 12359
imp 12360 89
imp 12361 89
all 12362
imp 12363 89
imp 12357 12364
+ 1639 1794
+ 1642 1796
= 12366 12367
imp 12368 89
all 12369
imp 12370 89
imp 12371 89
all 12372
imp 12373 89
imp 12374 10257
all 12375
+ 1639 6309
+ 1642 6312
= 12377 12378
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
imp 12385 6471
all 12386
all 12387
spec 1664 17 2533
spec 12388 1 12389
spec 12376 0 12390
spec 12365 5 12391
+ 7872 1640
= 12393 1718
imp 12394 89
all 12395
imp 12396 89
imp 12397 89
all 12398
imp 12399 89
= 1 7425
refl 5240
law 12402
subst 12401 5240 5 8623 12403
refl 8
law 12405
spec 12013 8 12024
mp 1682 12407 2533
subst 12012 8 8 12406 12408
subst 12400 5 5240 12404 12409
mp 12348 12392 12410
mp 10376 12339 12411
intro 12412
mp 1683 2533 12413
= 12340 1570
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
all 12419
imp 12420 89
+ 7872 1643
= 10388 12422
imp 12423 89
all 12424
imp 12425 89
imp 12426 89
all 12427
imp 12428 89
imp 12400 12429
spec 12022 8 12023
spec 12430 5 12431
+ 2713 1643
= 10388 12433
imp 12434 89
all 12435
imp 12436 89
imp 12437 89
all 12438
imp 12439 89
imp 12364 12357
imp 10257 12374
all 12442
imp 6471 12385
all 12444
all 12445
spec 1669 17 2533
spec 12446 1 12447
spec 12443 0 12448
spec 12441 5 12449
spec 10692 1 10693
mp 1535 12451 2533
mp 10376 12450 12452
subst 12440 8 8 12406 12453
subst 12400 5240 5 8623 12454
mp 12421 12432 12455
intro 12456
mp 1684 12414 12457
intro 12458
gen 12459
gen 12460
gen 12461
mp 1690 12336 12462
intro 12463
= 1559 10369
imp 12465 89
all 12466
imp 12467 89
imp 12468 89
all 12469
imp 12470 89
+ 17 7166
= 12472 1547
imp 12473 89
all 12474
imp 12475 89
spec 12469 0 2533
= 11466 10087
spec 12474 1 2533
= 12472 1
= 153 1
+ 0 153
= 1 12482
= 12482 1
+ 0 2701
spec 3 2701 2533
= 12482 2
refl 10087
law 12488
subst 12487 70 2701 6631 12489
subst 12484 12485 2701 12486 12490
subst 12483 10087 2701 12491 12489
subst 12481 2701 10087 12492 6631
= 1 153
refl 70
law 12495
subst 12494 70 5 2533 12496
subst 1602 70 10087 12493 12497
= 12472 25
refl 11466
law 12500
subst 12499 7165 0 7169 12501
subst 12480 5240 5 8623 12502
subst 12480 5 10087 12498 12503
mp 12478 12479 12504
intro 12505
mp 12476 12477 12506
intro 12507
mp 12471 2533 12508
intro 12509
gen 12510
mp 1056 2533 12511
intro 12512
dne 12513
intro 12514
gen 12515
gen 12516
mp 1673 12464 12517
intro 12518
+ 7937 1794
+ 7897 1796
= 12520 12521
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
+ 132 574
+ 12529 6309
+ 12147 6312
= 12530 12531
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
all 12536
imp 12537 89
= 7960 12521
imp 12539 89
all 12540
imp 12541 89
spec 12536 5 2533
spec 12540 1 2533
= 7960 1
= 1 7919
= 7919 1
subst 12547 7896 7875 7918 7923
subst 12546 1644 7875 12548 7922
subst 7878 7875 1644 12549 7894
subst 7974 1652 1653 2533 7976
subst 7868 7850 1644 12550 12551
= 1 7867
subst 12553 7849 7934 7978 7976
subst 12545 7936 7934 7959 7964
subst 12545 7934 7849 12554 12555
subst 12545 7849 1644 12552 12556
mp 1645 12544 12557
intro 12558
mp 12542 12543 12559
intro 12560
mp 12538 2533 12561
intro 12562
gen 12563
mp 1656 2533 12564
intro 12565
dne 12566
mp 12528 2533 12567
intro 12568
gen 12569
mp 1659 2533 12570
intro 12571
dne 12572
intro 12573
gen 12574
gen 12575
gen 12576
gen 12577
mp 1670 12519 12578
intro 12579
subst 12547 7875 7850 7895 12548
subst 12545 1644 7850 12581 2533
= 1 7960
subst 12583 1641 7934 12555 7963
subst 7868 7934 1641 12584 7978
subst 7868 1641 7850 12582 12585
mp 7851 7866 12586
mp 1654 7848 12587
intro 12588
mp 7846 7847 12589
intro 12590
mp 6413 2533 12591
intro 12592
gen 12593
mp 1647 2533 12594
intro 12595
dne 12596
mp 1804 2533 12597
intro 12598
gen 12599
mp 1650 2533 12600
intro 12601
dne 12602
intro 12603
gen 12604
gen 12605
gen 12606
gen 12607
mp 1665 12580 12608
intro 12609
+ 153 1
= 12611 132
imp 12612 89
imp 1413 12613
imp 12614 89
imp 12615 89
all 12616
imp 12617 89
imp 555 12618
imp 12619 89
imp 10441 12620
imp 12621 89
imp 12622 89
all 12623
imp 9505 89
imp 485 12625
imp 12626 89
imp 12627 89
all 12628
imp 12629 89
imp 303 12630
imp 12631 89
imp 1431 12632
imp 12633 89
imp 12634 89
all 12635
imp 12636 89
spec 1439 17 2533
spec 12637 5 12638
= 1559 10401
imp 12640 89
all 12641
imp 12642 89
imp 12643 89
all 12644
imp 12645 89
spec 12644 1 2533
+ 117 7165
= 11467 12648
spec 1629 0 2533
= 1546 1
+ 153 17
= 12652 1
+ 132 7166
= 1 12654
= 12654 1
= 12654 133
refl 12648
law 12658
subst 12657 7165 0 7169 12659
subst 12656 2994 117 2996 12660
subst 12655 12648 117 12661 12659
= 152 257
imp 12663 89
imp 1595 12664
imp 12665 89
imp 12666 89
all 12667
imp 12668 89
imp 422 12669
imp 12670 89
imp 10740 12671
imp 12672 89
imp 2921 12612
imp 12673 12674
spec 2956 1 2987
spec 12675 5 12676
mp 12622 12677 2533
mp 1829 12678 2533
subst 12653 117 12648 12662 12679
= 1 12652
= 12652 42
refl 1462
law 12683
subst 12682 70 2701 6631 12684
subst 12681 1462 2739 12685 12684
+ 5 2701
spec 2620 2701 2621
= 1546 25
refl 11467
law 12690
subst 12689 70 2701 6631 12691
subst 12651 12687 2739 12688 12692
subst 12651 2739 1462 12686 12693
subst 12651 1462 12648 12680 12694
mp 12649 12650 12695
intro 12696
mp 1631 12647 12697
intro 12698
mp 12646 2533 12699
intro 12700
gen 12701
mp 12624 12639 12702
intro 12703
dne 12704
intro 12705
gen 12706
gen 12707
gen 12708
mp 1638 12610 12709
intro 12710
imp 2921 1418
imp 2907 12712
imp 422 12713
imp 2953 1600
imp 2940 12715
imp 1228 12716
all 12717
imp 2980 4041
imp 2967 12719
imp 555 12720
all 12721
all 12722
spec 1619 117 2533
spec 12723 17 12724
spec 12718 5 12725
spec 12714 1 12726
mp 555 12727 11029
mp 1425 12728 2533
mp 1454 12729 2533
mp 1394 2533 2533
intro 12731
intro 12732
mp 1396 12730 12733
intro 12734
dne 12735
mp 1394 2533 12736
intro 12737
spec 3 1 2533
= 507 13
= 411 1
= 411 2701
refl 69
law 12743
subst 12742 17 0 2533 12744
subst 12741 1749 0 11419 12745
subst 12740 69 0 12746 2890
subst 2589 2 1 12739 12747
subst 2589 1 117 11040 12748
mp 1394 2533 12749
intro 12750
mp 10792 12738 12751
intro 12752
dne 12753
intro 12754
intro 12755
gen 12756
gen 12757
gen 12758
gen 12759
mp 1626 12711 12760
intro 12761
mp 1422 2533 2533
intro 12763
intro 12764
mp 1424 2533 12765
intro 12766
dne 12767
mp 555 12768 2533
= 507 132
imp 12770 89
imp 10216 12771
imp 12772 89
+ 6311 1
= 12774 574
imp 12775 89
imp 2928 12776
imp 12777 89
= 5 17
imp 12779 89
imp 2802 12780
+ 1586 5
= 12782 257
imp 12783 89
imp 573 12784
imp 12785 89
+ 6311 17
= 12787 574
imp 12788 89
imp 11074 12789
imp 12790 89
imp 10829 10877
imp 12791 12792
= 624 581
imp 12794 89
all 12795
imp 12796 89
* 574 257
+ 12798 117
= 12799 581
imp 12800 89
imp 12797 12801
imp 12802 89
imp 4061 12306
imp 12804 89
imp 10848 12805
imp 12803 12806
all 12807
* 581 574
+ 12809 17
= 12810 752
imp 12811 89
imp 10859 12812
imp 12813 89
= 574 5
imp 12815 1603
imp 12816 89
imp 10874 12817
imp 12814 12818
all 12819
all 12820
spec 10905 117 10921
spec 12821 5 12822
spec 12808 1 12823
spec 12793 17 12824
mp 12786 12825 2533
mp 10804 12826 2533
mp 12779 2533 2533
intro 12828
intro 12829
mp 12781 12827 12830
intro 12831
dne 12832
subst 12778 5 17 12833 2533
intro 12834
mp 10804 12835 10937
mp 1591 2533 12836
intro 12837
gen 12838
mp 10797 2533 12839
intro 12840
dne 12841
intro 12842
mp 10798 12843 10951
intro 12844
mp 10216 12845 10959
intro 12846
mp 422 10972 2533
mp 10801 12847 12848
intro 12849
mp 1415 2533 2533
intro 12851
intro 12852
mp 1417 2533 12853
intro 12854
dne 12855
mp 1415 12850 12856
intro 12857
mp 1413 2533 2533
intro 12859
intro 12860
mp 1417 2533 12861
intro 12862
dne 12863
mp 1413 12858 12864
intro 12865
mp 1418 12866 2533
mp 12773 2533 12867
intro 12868
gen 12869
mp 1420 12769 12870
intro 12871
dne 12872
intro 12873
intro 12874
intro 12875
gen 12876
gen 12877
gen 12878
gen 12879
mp 1620 12762 12880
intro 12881
= 257 198
imp 12883 89
all 12884
spec 400 132 2533
spec 10325 132 10330
mp 3861 12887 10340
intro 10935
intro 12889
mp 1590 2533 12890
intro 12891
dne 12892
mp 1585 12888 12893
mp 1228 12886 12894
= 132 17
imp 1601 89
imp 12896 12897
imp 12898 89
= 624 6
imp 12900 89
all 12901
imp 12902 89
* 198 132
+ 12904 117
= 12905 574
imp 12906 89
imp 12903 12907
imp 12908 89
* 198 17
+ 12910 5
= 12911 574
imp 12912 89
imp 178 12913
imp 12914 89
= 118 257
imp 12916 89
all 12917
imp 12918 89
= 2705 117
imp 12920 89
all 12921
imp 12922 89
= 11567 5
imp 12924 89
all 12925
imp 12926 89
= 8 574
imp 12928 89
all 12929
imp 12930 89
imp 12931 10849
imp 12927 12932
spec 219 132 2533
spec 12933 17 12934
= 727 173
imp 12936 89
all 12937
imp 12938 89
* 6 117
+ 12940 17
= 12941 581
+ 58 132
= 12943 581
imp 12944 426
imp 12942 12945
imp 12939 12946
= 624 361
imp 12948 89
all 12949
imp 12950 89
* 173 5
+ 12952 117
= 12953 752
* 173 1
+ 12955 257
= 12956 752
imp 12957 209
imp 12954 12958
imp 12951 12959
all 12960
= 2454 623
imp 12962 89
all 12963
imp 12964 89
+ 5634 132
= 12966 785
= 649 785
imp 12968 209
imp 12967 12969
imp 12965 12970
all 12971
all 12972
= 631 2416
= 634 2416
imp 12975 209
imp 12974 12976
imp 629 12977
all 12978
all 12979
all 12980
= 631 2741
= 634 2741
imp 12983 209
imp 12982 12984
imp 629 12985
all 12986
all 12987
all 12988
all 12989
spec 643 574 2533
spec 12990 1 12991
spec 12981 5 12992
spec 12973 117 12993
spec 12961 17 12994
spec 12947 132 12995
mp 178 12996 2533
mp 12912 12997 2533
mp 12906 12998 2533
mp 12923 12935 12999
= 2454 173
imp 13001 89
all 13002
imp 13003 89
* 6 257
+ 13005 132
= 13006 581
+ 58 17
= 13008 581
imp 13009 12931
imp 13007 13010
imp 13004 13011
= 2749 361
imp 13013 89
all 13014
imp 13015 89
+ 12952 257
= 13017 752
+ 12955 117
= 13019 752
imp 13020 209
imp 13018 13021
imp 13016 13022
all 13023
+ 1983 1
= 13025 623
imp 13026 89
all 13027
imp 13028 89
+ 5634 574
= 13030 785
imp 13031 12969
imp 13029 13032
all 13033
all 13034
spec 12981 117 12992
spec 13035 5 13036
spec 13024 132 13037
spec 13012 17 13038
mp 12903 13039 2533
mp 12906 13040 2533
mp 12912 13041 2533
mp 12919 13000 13042
mp 12896 2533 13043
+ 12904 5
= 12905 13045
= 4054 42
imp 13047 12896
spec 4063 5 4064
spec 13048 12904 13049
= 13006 1
= 581 1
= 12941 13008
subst 2941 132 17 13043 5665
refl 12911
law 13055
subst 13053 17 132 13054 13056
= 1 12941
subst 13058 12911 574 2533 13056
subst 13052 12911 13045 13057 13059
subst 13051 574 13045 13060 2533
mp 13046 13050 13061
mp 1601 13044 13062
intro 13063
intro 13064
mp 12912 2533 2533
intro 13066
intro 13067
mp 12914 2533 13068
intro 13069
dne 13070
mp 12912 13065 13071
intro 13072
mp 178 2533 2533
intro 13074
intro 13075
mp 12914 2533 13076
intro 13077
dne 13078
mp 178 13073 13079
intro 13080
+ 1037 17
= 13082 581
imp 13083 89
imp 9837 13084
imp 13085 89
subst 13086 257 198 2533 2533
mp 12915 13081 13087
intro 13088
mp 12906 2533 2533
intro 13090
intro 13091
mp 12908 2533 13092
intro 13093
dne 13094
mp 12906 13089 13095
intro 13096
mp 12903 2533 2533
intro 13098
intro 13099
mp 12908 2533 13100
intro 13101
dne 13102
mp 12903 13097 13103
intro 13104
= 2454 5
imp 13106 89
all 13107
imp 13108 89
+ 2611 132
= 13110 581
imp 13111 89
imp 13109 13112
imp 13113 89
subst 13114 257 198 2533 2533
mp 12909 13105 13115
mp 12899 2533 13116
intro 13117
gen 13118
mp 12885 12895 13119
intro 13120
dne 13121
intro 13122
intro 13123
gen 13124
gen 13125
gen 13126
gen 13127
gen 13128
gen 13129
mp 1613 12882 13130
intro 13131
= 1717 12005
imp 13133 89
all 13134
imp 13135 89
imp 13136 89
all 13137
imp 13138 89
= 6568 11092
imp 13140 89
all 13141
imp 13142 89
imp 13143 89
all 13144
imp 13145 89
spec 13144 1 2533
= 1561 1559
spec 13134 5 2533
+ 132 2597
= 1 13150
refl 1559
law 13152
subst 13151 1559 1561 2533 13153
mp 13148 13149 13154
intro 13155
mp 13136 13147 13156
intro 13157
mp 13146 2533 13158
intro 13159
gen 13160
mp 1564 2533 13161
intro 13162
dne 13163
mp 13139 2533 13164
intro 13165
gen 13166
mp 1567 2533 13167
intro 13168
dne 13169
intro 13170
gen 13171
gen 13172
gen 13173
mp 1581 13132 13174
intro 13175
= 1560 117
imp 13177 89
all 13178
imp 13179 89
+ 117 151
= 1560 13181
imp 13182 89
all 13183
imp 13184 89
= 1560 151
imp 13186 89
all 13187
imp 13188 89
= 1643 7910
imp 13190 89
all 13191
imp 13192 89
= 1643 132
imp 13194 89
all 13195
imp 13196 89
imp 13193 13197
imp 12232 13198
= 1796 18
imp 13200 89
all 13201
imp 13202 89
= 1796 17
imp 13204 89
all 13205
imp 13206 89
imp 13203 13207
imp 12273 13208
all 13209
spec 1544 117 2533
spec 13210 17 13211
spec 13199 153 13212
= 153 153
spec 13187 5 2533
refl 153
law 13216
mp 13214 13215 13217
intro 13218
mp 13189 13213 13219
= 316 1546
spec 13183 1 2533
= 1558 1
= 1 13181
refl 1546
law 13225
subst 13224 1546 1547 2533 13226
+ 0 1558
= 1 13228
= 13228 1
+ 0 1037
spec 3 1037 2533
= 13228 2
spec 6870 1 6871
refl 1547
law 13235
subst 13233 316 1037 13234 13236
subst 13230 13231 1037 13232 13237
subst 13229 1547 1037 13238 13236
subst 13223 1037 1547 13239 13234
subst 13223 1547 1546 13227 13240
mp 13221 13222 13241
intro 13242
mp 13185 13220 13243
mp 13180 2533 13244
intro 13245
gen 13246
mp 1550 2533 13247
intro 13248
dne 13249
mp 320 2533 13250
intro 13251
gen 13252
mp 1553 2533 13253
intro 13254
dne 13255
intro 13256
gen 13257
gen 13258
mp 1557 13176 13259
intro 13260
= 316 2602
imp 13262 89
all 13263
imp 13264 89
= 1560 17
imp 13266 89
all 13267
imp 13268 89
= 1560 18
imp 13270 89
all 13271
imp 13272 89
imp 13273 10684
imp 13269 13274
= 1643 17
imp 13276 89
all 13277
imp 13278 89
= 1643 18
imp 13280 89
all 13281
imp 13282 89
imp 13283 12232
imp 13279 13284
all 13285
spec 1539 17 2533
spec 13286 1 13287
spec 13275 5 13288
mp 1535 13289 2533
subst 10684 8 13 2622 2533
mp 13265 13290 13291
intro 13292
intro 13293
gen 13294
gen 13295
gen 13296
mp 1545 13261 13297
intro 13298
= 1560 1674
imp 13300 89
all 13301
= 1643 117
imp 13303 89
all 13304
imp 13305 89
+ 7872 1
= 13307 132
imp 13308 89
all 13309
imp 13310 89
refl 17
law 13312
subst 1441 17 0 2533 13313
spec 92 132 2533
subst 12273 0 17 13314 13315
intro 13316
= 118 0
imp 13318 89
all 13319
imp 13320 89
spec 1526 17 2533
+ 0 132
= 7907 13323
imp 13324 89
all 13325
imp 13326 89
+ 0 5
= 7911 13328
imp 13329 89
all 13330
imp 13331 89
= 133 0
imp 13333 89
all 13334
imp 13335 89
imp 13332 13336
+ 537 1
= 13338 18
imp 13339 89
all 13340
imp 13341 89
= 2705 17
imp 13343 89
all 13344
imp 13345 89
imp 13342 13346
all 13347
spec 171 17 2533
spec 13348 0 13349
spec 13337 117 13350
= 13307 13323
imp 13352 89
all 13353
imp 13354 89
= 7907 7872
imp 13356 89
all 13357
imp 13358 89
+ 257 132
= 12148 13360
imp 13361 89
all 13362
imp 13363 89
+ 13360 1
= 13365 5
imp 13366 89
all 13367
imp 13368 89
imp 13369 12160
imp 13364 13370
+ 0 117
spec 12175 1674 12176
spec 13371 13372 13373
= 1642 1674
= 7897 1
imp 13376 12160
spec 115 1642 2533
spec 13377 1674 13378
= 1 7872
refl 1674
law 13381
subst 13380 1674 1642 7926 13382
mp 13375 13379 13383
mp 13359 13374 13384
= 133 13323
imp 13386 89
all 13387
imp 13388 89
= 13365 257
imp 13390 89
all 13391
imp 13392 89
imp 12190 13369
imp 13393 13394
+ 574 257
+ 13396 1
= 13397 17
imp 13398 89
all 13399
imp 13400 89
= 13397 5
imp 13402 89
all 13403
imp 13404 89
imp 113 13405
imp 13401 13406
all 13407
spec 130 1674 2533
spec 13408 117 13409
spec 13395 13372 13410
mp 13311 13411 2533
= 117 13372
imp 2588 12190
spec 115 117 2533
spec 13414 13372 13415
= 1 13323
spec 3 117 2533
refl 13372
law 13419
subst 13417 13372 117 13418 13420
mp 13413 13416 13421
mp 13389 13412 13422
mp 13355 13385 13423
mp 13327 13351 13424
mp 13321 13322 13425
mp 1407 13317 13426
intro 13427
= 10825 132
imp 13429 89
all 13430
imp 13431 89
= 13307 1640
imp 13433 89
all 13434
imp 13435 89
= 13365 6414
imp 13437 89
all 13438
imp 13439 89
+ 6414 1
= 13441 5
imp 13442 89
all 13443
imp 13444 89
imp 13445 13369
imp 13440 13446
spec 13408 1560 13409
spec 13447 117 13448
= 1674 1560
= 7872 1
imp 13451 13369
spec 115 1674 2533
spec 13452 1560 13453
= 1 1640
refl 1560
law 13456
subst 13455 1560 1674 2533 13457
mp 13450 13454 13458
mp 13436 13449 13459
= 2929 132
imp 13461 89
all 13462
imp 13463 89
= 10825 2597
imp 13465 89
all 13466
imp 13467 89
= 13441 6589
imp 13469 89
all 13470
imp 13471 89
+ 6589 1
= 13473 5
imp 13474 89
all 13475
imp 13476 89
imp 13477 13445
imp 13472 13478
+ 7857 1
= 13480 17
imp 13481 89
all 13482
imp 13483 89
= 13480 5
imp 13485 89
all 13486
imp 13487 89
imp 113 13488
imp 13484 13489
all 13490
spec 130 1560 2533
spec 13491 1558 13492
spec 13479 117 13493
= 11567 574
imp 13495 89
all 13496
imp 13497 89
= 13441 1794
imp 13499 89
all 13500
imp 13501 89
imp 113 13502
imp 13498 13503
= 11810 581
imp 13505 89
all 13506
imp 13507 89
+ 6433 1
= 13509 6309
imp 13510 89
all 13511
imp 13512 89
imp 113 13513
imp 13508 13514
all 13515
= 11865 117
imp 13517 89
all 13518
imp 13519 89
+ 11526 1
= 13521 153
imp 13522 89
all 13523
imp 13524 89
imp 113 13525
imp 13520 13526
all 13527
all 13528
spec 162 132 2533
spec 13529 132 13530
spec 13516 1 13531
spec 13504 5 13532
spec 97 132 2533
mp 12200 13533 13534
imp 350 342
spec 211 5 2533
spec 13536 1 13537
mp 205 13538 2533
mp 209 13535 13539
mp 13468 13494 13540
= 1558 117
= 2597 1
imp 13543 13477
spec 115 1558 2533
spec 13544 117 13545
mp 13542 13546 2533
mp 13464 13541 13547
mp 13432 13460 13548
mp 13311 13428 13549
mp 13306 2533 13550
intro 13551
= 1796 132
imp 13553 89
all 13554
imp 13555 89
spec 13554 1 2533
= 12005 7872
= 7924 4054
= 1794 132
imp 13559 13560
+ 1 6433
= 13562 13
= 6433 5
imp 13563 13564
all 13565
spec 46 1643 2533
spec 13566 117 13567
spec 13561 132 13568
= 1795 1
+ 2597 1643
+ 6589 1794
= 13572 1
* 257 25
* 574 140
= 13575 1
= 13575 1796
refl 13574
law 13578
subst 13577 25 5 2533 13579
subst 13576 1640 7872 2533 13580
= 1 13575
* 574 118
+ 6589 1796
= 13583 13584
* 581 8
+ 6309 6312
= 13586 13587
all 13588
spec 74 257 2533
spec 13589 17 13590
spec 13585 1 13591
subst 13582 13574 13571 13592 13579
subst 13573 13574 7872 13581 13593
= 1795 7924
= 1 6589
refl 2597
law 13597
subst 13596 2597 132 2533 13598
refl 12005
law 13600
subst 13595 132 2597 13599 13601
subst 13570 13571 7872 13594 13602
mp 13558 13569 13603
mp 13303 13557 13604
intro 13605
mp 13556 2533 13606
intro 13607
gen 13608
mp 112 2533 13609
intro 13610
dne 13611
mp 13306 2533 13612
intro 13613
mp 205 13552 13614
intro 13615
dne 13616
mp 13306 2533 13617
intro 13618
gen 13619
mp 13302 2533 13620
intro 13621
dne 13622
mp 13269 2533 13623
intro 13624
gen 13625
mp 319 2533 13626
intro 13627
dne 13628
intro 13629
intro 13630
gen 13631
gen 13632
gen 13633
mp 1540 13299 13634
intro 13635
spec 219 1 2533
spec 218 0 13637
mp 1525 13638 2533
mp 102 13639 3855
intro 13640
gen 13641
mp 1527 13636 13642
intro 13643
spec 9972 1 2533
subst 1460 5 1507 2533 6086
subst 9220 1507 5 13646 9225
mp 1512 13645 13647
intro 13648
mp 9974 2533 13649
intro 13650
gen 13651
mp 1510 2533 13652
intro 13653
dne 13654
intro 13655
mp 1516 2533 13656
spec 9559 1 2533
subst 9943 1490 5 2533 9223
subst 1602 1490 1507 9225 13659
mp 1508 13658 13660
intro 13661
mp 9561 2533 13662
intro 13663
gen 13664
mp 1514 2533 13665
intro 13666
dne 13667
intro 13668
mp 1517 13657 13669
intro 13670
gen 13671
mp 1521 13644 13672
intro 13673
= 8 51
imp 13675 89
all 13676
imp 13677 89
spec 218 51 13637
spec 330 1 2533
spec 329 51 13680
mp 1499 2533 2533
intro 13682
intro 13683
mp 1501 2533 13684
intro 13685
dne 13686
mp 1485 13687 9183
mp 1489 2533 2533
intro 13689
intro 13690
mp 1497 13688 13691
intro 13692
dne 13693
mp 1489 13681 13694
mp 13678 13679 13695
mp 196 2533 3893
intro 13697
mp 3850 3856 13698
mp 307 13696 13699
intro 13700
intro 13701
gen 13702
gen 13703
mp 1506 13674 13704
intro 13705
= 1393 132
imp 13707 89
imp 485 13708
imp 13709 89
imp 13710 89
all 13711
imp 13712 89
imp 13713 89
all 13714
imp 13715 89
imp 307 13716
spec 1405 5 2533
spec 13717 1 13718
mp 307 13719 13699
imp 1454 89
all 13721
imp 13722 89
imp 2921 89
all 13724
imp 13725 89
spec 13724 1 2533
imp 1418 2921
imp 1600 2953
all 13729
spec 4044 17 4045
spec 13730 5 13731
spec 13728 1 13732
mp 1397 13733 2533
mp 1454 13727 13734
intro 13735
mp 13726 2533 13736
intro 13737
gen 13738
mp 1399 2533 13739
intro 13740
dne 13741
mp 13723 2533 13742
intro 13743
gen 13744
mp 1402 13720 13745
intro 13746
dne 13747
mp 1476 2533 13748
intro 13749
= 5 5
imp 196 13751
+ 59 17
= 13753 17
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
imp 191 13758
imp 13759 89
imp 307 13760
imp 13761 89
imp 13752 13762
imp 13763 89
spec 1474 5 2533
intro 6086
mp 13752 2533 13766
spec 3862 1 3863
mp 307 13768 2533
mp 3849 13769 12313
intro 13770
dne 13771
intro 13772
mp 13761 13767 13773
intro 13774
mp 13764 13765 13775
intro 13776
mp 1476 2533 13777
intro 13778
mp 197 13750 13779
intro 13780
dne 13781
gen 13782
gen 13783
mp 1478 13706 13784
intro 13785
spec 3862 17 3863
= 294 173
imp 13788 89
all 13789
imp 13790 89
imp 191 307
imp 13791 13792
spec 10328 198 10329
spec 13793 17 13794
spec 10336 1 10337
mp 102 13796 3855
mp 298 13795 13797
mp 485 2533 2533
intro 13799
intro 13800
mp 1396 2533 13801
intro 13802
dne 13803
mp 485 13798 13804
mp 555 13787 13805
mp 11022 13806 13314
intro 13807
dne 13808
intro 13809
mp 1442 2533 13810
mp 485 2533 13804
spec 1445 5 2533
mp 1396 2533 12733
intro 13814
dne 13815
mp 1394 13813 13816
intro 13817
mp 1447 13812 13818
intro 13819
intro 13820
mp 1451 13811 13821
intro 13822
intro 13823
gen 13824
gen 13825
gen 13826
gen 13827
mp 1459 13786 13828
intro 13829
imp 12624 89
imp 1600 89
all 13832
imp 13833 89
imp 422 13834
imp 13835 89
imp 10460 13836
imp 13837 89
imp 13838 89
all 13839
imp 13840 89
spec 13839 5 2533
imp 1418 2907
imp 1600 2940
all 13844
imp 4041 2967
all 13846
all 13847
spec 1429 117 2533
spec 13848 17 13849
spec 13845 5 13850
spec 13843 1 13851
mp 1397 13852 2533
mp 1425 13842 13853
intro 13854
mp 13841 2533 13855
intro 13856
gen 13857
mp 1399 2533 13858
intro 13859
dne 13860
mp 13831 2533 13861
intro 13862
gen 13863
mp 1402 13720 13864
intro 13865
dne 13866
mp 1438 2533 13867
intro 13868
imp 196 10713
+ 10766 1
= 13871 17
imp 13872 89
imp 441 13873
imp 13874 89
imp 13875 89
all 13876
imp 13877 89
imp 307 13878
imp 13879 89
imp 13870 13880
imp 13881 89
spec 1436 0 2533
mp 13870 2533 10763
mp 13879 13884 13773
intro 13885
mp 13882 13883 13886
intro 13887
mp 1438 2533 13888
intro 13889
mp 197 13869 13890
intro 13891
dne 13892
gen 13893
gen 13894
mp 1440 13830 13895
intro 13896
mp 1409 2533 13810
spec 1419 1 2533
mp 1397 13899 2533
intro 13900
intro 13901
mp 1422 13898 13902
intro 13903
intro 13904
gen 13905
gen 13906
gen 13907
gen 13908
mp 1430 13897 13909
intro 13910
mp 307 3848 2533
imp 12618 89
all 13913
imp 13914 89
imp 12630 89
all 13916
imp 13917 89
subst 1460 5 198 2533 6086
= 7 173
imp 13920 89
all 13921
imp 13922 89
+ 12955 5
= 13924 132
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
imp 13923 13929
imp 13930 89
imp 13931 89
all 13932
spec 378 1 2533
spec 377 17 13934
= 7 623
imp 13936 89
all 13937
imp 13938 89
+ 5634 1
= 13940 257
imp 13941 89
imp 13939 13942
imp 13943 89
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
all 13948
imp 13949 89
= 7 625
imp 13951 89
all 13952
imp 13953 89
= 2590 574
imp 13955 89
imp 13954 13956
imp 13957 89
imp 13958 89
all 13959
imp 13960 89
imp 13961 89
all 13962
imp 13963 89
spec 13962 1 2533
imp 648 13926
imp 13966 89
spec 13945 5 2533
mp 648 2533 2533
mp 13925 13969 2533
intro 13970
mp 13967 13968 13971
intro 13972
mp 13947 13965 13973
intro 13974
mp 13964 2533 13975
intro 13976
gen 13977
mp 13927 2533 13978
intro 13979
dne 13980
intro 13981
mp 13928 2533 2533
intro 13983
intro 13984
mp 13930 2533 13985
intro 13986
dne 13987
mp 13928 13982 13988
intro 13989
mp 13923 2533 2533
intro 13991
intro 13992
mp 13930 2533 13993
intro 13994
dne 13995
mp 13923 13990 13996
intro 13997
mp 13931 13998 2533
mp 13950 2533 13999
intro 14000
gen 14001
mp 13933 13935 14002
intro 14003
dne 14004
subst 13918 198 5 13919 14005
mp 13915 2533 14006
intro 14007
gen 14008
mp 201 13912 14009
intro 14010
dne 14011
intro 14012
gen 14013
gen 14014
mp 1406 13911 14015
intro 14016
= 7 51
imp 14018 89
all 14019
imp 14020 89
spec 329 0 13680
= 198 51
imp 2145 191
spec 115 198 2533
spec 14024 51 14025
imp 3810 959
spec 961 221 2533
spec 14027 198 14028
mp 1390 14029 2533
mp 14023 14026 14030
mp 14021 14022 14031
mp 1525 13638 14032
mp 102 14033 3855
intro 14034
gen 14035
mp 1392 14017 14036
intro 14037
imp 10492 89
imp 10323 89
imp 14040 426
spec 1351 17 2533
spec 14041 117 14042
spec 186 1 2533
imp 126 191
imp 802 14045
spec 12036 5 12037
spec 14046 1 14047
= 1299 3131
imp 14049 89
all 14050
imp 14051 89
+ 3136 361
= 17 14053
imp 14054 89
all 14055
imp 14056 89
imp 14057 89
imp 14052 14058
imp 14059 89
imp 14060 89
imp 3129 14061
imp 14062 89
imp 14063 89
imp 237 14064
imp 14065 89
imp 14066 89
all 14067
imp 14068 89
imp 14069 89
all 14070
imp 14071 89
imp 14072 191
imp 1294 14073
imp 10810 14074
= 1270 3131
imp 14076 89
all 14077
imp 14078 89
+ 3136 623
= 17 14080
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
imp 14079 14085
imp 14086 89
imp 14087 89
imp 3129 14088
imp 14089 89
imp 14090 89
imp 237 14091
imp 14092 89
imp 14093 89
all 14094
imp 14095 89
imp 14096 89
all 14097
imp 14098 89
= 1299 2428
imp 14100 89
all 14101
imp 14102 89
+ 2433 361
= 17 14104
imp 14105 89
all 14106
imp 14107 89
imp 14108 89
imp 14103 14109
imp 14110 89
imp 14111 89
imp 2423 14112
imp 14113 89
imp 14114 89
imp 237 14115
imp 14116 89
imp 14117 89
all 14118
imp 14119 89
imp 14120 89
all 14121
imp 14122 89
imp 14123 191
imp 14099 14124
imp 10819 14125
all 14126
= 2749 117
imp 14128 89
all 14129
imp 14130 89
= 1270 2428
imp 14132 89
all 14133
imp 14134 89
+ 2433 623
= 17 14136
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
imp 14135 14141
imp 14142 89
imp 14143 89
imp 2423 14144
imp 14145 89
imp 14146 89
imp 237 14147
imp 14148 89
imp 14149 89
all 14150
imp 14151 89
imp 14152 89
all 14153
imp 14154 89
imp 14155 1324
imp 14131 14156
all 14157
all 14158
spec 1329 17 2533
spec 14159 117 14160
spec 14127 1 14161
spec 14075 5 14162
mp 10492 14163 2533
mp 1323 14164 2533
mp 1294 14165 2533
mp 441 14048 14166
mp 113 14167 2533
mp 185 14044 14168
intro 14169
mp 14039 14043 14170
intro 14171
mp 1353 2533 14172
= 2705 132
imp 14174 89
all 14175
imp 14176 89
= 8332 3131
imp 14178 89
all 14179
imp 14180 89
+ 3136 625
= 17 14182
imp 14183 89
all 14184
imp 14185 89
imp 14186 89
imp 14181 14187
imp 14188 89
imp 14189 89
imp 3129 14190
imp 14191 89
imp 14192 89
imp 237 14193
imp 14194 89
imp 14195 89
all 14196
imp 14197 89
imp 14198 89
all 14199
imp 14200 89
imp 8453 126
imp 14201 14202
imp 14177 14203
= 11567 257
imp 14205 89
all 14206
imp 14207 89
imp 14072 113
imp 14155 14209
imp 14208 14210
all 14211
= 11810 117
imp 14213 89
all 14214
imp 14215 89
= 1270 2752
imp 14217 89
all 14218
imp 14219 89
+ 2757 623
= 17 14221
imp 14222 89
all 14223
imp 14224 89
imp 14225 89
imp 14220 14226
imp 14227 89
imp 14228 89
imp 2748 14229
imp 14230 89
imp 14231 89
imp 237 14232
imp 14233 89
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
all 14238
imp 14239 89
imp 14240 1331
imp 14216 14241
all 14242
all 14243
spec 1336 117 2533
spec 14244 17 14245
spec 14212 5 14246
spec 14204 1 14247
mp 137 14248 2533
mp 1294 14249 2533
mp 1323 14250 2533
intro 14251
mp 1354 14173 14252
intro 14253
intro 14254
intro 14255
gen 14256
gen 14257
gen 14258
gen 14259
mp 1363 14038 14260
intro 14261
mp 191 2533 9867
intro 14263
dne 14264
intro 14265
gen 14266
gen 14267
mp 1352 14262 14268
intro 14269
= 118 132
imp 14271 89
all 14272
imp 14273 89
imp 14274 89
imp 697 89
imp 14276 1413
spec 621 17 2533
spec 14277 117 14278
spec 11982 1 11983
spec 12035 5 14280
mp 191 14281 2533
= 133 257
imp 14283 89
all 14284
imp 14285 89
imp 1294 14209
imp 14286 14287
= 2705 574
imp 14289 89
all 14290
imp 14291 89
imp 14123 113
imp 14099 14293
imp 14292 14294
all 14295
imp 14155 1331
imp 12213 14297
all 14298
all 14299
spec 1336 17 2533
spec 14300 117 14301
spec 14296 1 14302
spec 14288 5 14303
mp 14274 14304 2533
mp 1323 14305 2533
mp 1294 14306 2533
mp 209 14282 14307
mp 12060 12061 14308
intro 14309
mp 14275 14279 14310
intro 14311
mp 1338 2533 14312
= 2454 132
imp 14314 89
all 14315
imp 14316 89
imp 8453 9837
imp 14201 14318
imp 14317 14319
= 2749 257
imp 14321 89
all 14322
imp 14323 89
imp 14155 14073
imp 14324 14325
all 14326
= 13025 117
imp 14328 89
all 14329
imp 14330 89
imp 14240 1324
imp 14331 14332
all 14333
all 14334
spec 1329 117 2533
spec 14335 17 14336
spec 14327 5 14337
spec 14320 1 14338
mp 902 14339 2533
mp 1294 14340 2533
mp 1323 14341 2533
intro 14342
mp 1339 14313 14343
intro 14344
intro 14345
intro 14346
gen 14347
gen 14348
gen 14349
gen 14350
mp 1348 14270 14351
intro 14352
= 727 6
imp 14354 89
all 14355
imp 14356 89
imp 14357 126
spec 330 5 2533
spec 14358 1 14359
imp 3087 9837
imp 14201 14361
imp 14177 14362
imp 1485 14363
= 624 2428
imp 14365 89
all 14366
imp 14367 89
+ 2433 132
= 17 14369
imp 14370 89
all 14371
imp 14372 89
imp 14373 89
imp 14368 14374
imp 14375 89
imp 14376 89
imp 2423 14377
imp 14378 89
imp 14379 89
imp 237 14380
imp 14381 89
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
all 14386
imp 14387 89
imp 3156 113
imp 14388 14389
imp 14208 14390
imp 1485 14391
all 14392
imp 2144 113
imp 5620 14394
imp 14216 14395
imp 1485 14396
all 14397
all 14398
imp 3176 14394
imp 137 14400
imp 1485 14401
all 14402
all 14403
all 14404
spec 1236 221 2533
spec 14405 117 14406
spec 14399 17 14407
spec 14393 6 14408
spec 14364 198 14409
mp 1485 14410 9183
mp 137 14411 2533
mp 1294 14412 2533
mp 1323 14413 2533
mp 178 14360 14414
intro 14415
intro 14416
intro 14417
gen 14418
gen 14419
gen 14420
gen 14421
mp 1337 14353 14422
intro 14423
+ 261 1
= 14425 6
imp 14426 89
all 14427
imp 14428 89
= 1299 6
imp 14430 89
all 14431
imp 14432 89
imp 14433 9837
spec 330 6 2533
spec 14434 1 14435
= 1299 5
imp 14437 89
all 14438
imp 14439 89
imp 3087 14440
imp 14201 14441
imp 14317 14442
imp 9833 14443
imp 3156 191
imp 14388 14445
imp 14324 14446
imp 9833 14447
all 14448
imp 2144 191
imp 5620 14450
imp 14331 14451
imp 9833 14452
all 14453
all 14454
imp 3176 14450
imp 902 14456
imp 9833 14457
all 14458
all 14459
all 14460
spec 1249 221 2533
spec 14461 117 14462
spec 14455 17 14463
spec 14449 6 14464
spec 14444 198 14465
mp 9833 14466 9863
mp 902 14467 2533
mp 1294 14468 2533
mp 1323 14469 2533
mp 14429 14436 14470
intro 14471
intro 14472
intro 14473
gen 14474
gen 14475
gen 14476
gen 14477
mp 1330 14424 14478
intro 14479
= 2648 5
imp 14481 89
all 14482
imp 14483 89
= 174 2630
imp 14485 89
all 14486
imp 14487 89
= 727 6887
imp 14489 89
all 14490
imp 14491 89
+ 6887 1
= 14493 5
imp 14494 89
all 14495
imp 14496 89
imp 14497 9837
imp 14492 14498
spec 11982 2594 11983
spec 14499 1 14500
s 2674
+ 14502 1
= 14503 2630
imp 14504 89
all 14505
imp 14506 89
= 174 14502
imp 14508 89
all 14509
imp 14510 89
* 51 117
s 14512
= 727 14513
imp 14514 89
all 14515
imp 14516 89
+ 14513 1
= 14518 5
imp 14519 89
all 14520
imp 14521 89
imp 14522 9837
imp 14517 14523
spec 11982 224 11983
spec 14524 2594 14525
= 6 224
imp 8357 9837
spec 115 6 2533
spec 14528 224 14529
= 1 14502
= 14502 1
= 14502 198
refl 224
law 14534
subst 14533 223 5 2684 14535
subst 14532 6 4758 8632 14536
subst 14532 4758 2692 5683 14537
subst 14531 224 2692 14538 14535
subst 8357 2692 224 14539 8633
mp 14527 14530 14540
mp 14511 14526 14541
= 2929 2630
imp 14543 89
all 14544
imp 14545 89
= 14503 2597
imp 14547 89
all 14548
imp 14549 89
= 14518 6589
imp 14551 89
all 14552
imp 14553 89
imp 13477 14522
imp 14554 14555
* 51 132
s 14557
+ 14558 1
= 14559 17
imp 14560 89
all 14561
imp 14562 89
= 14559 5
imp 14564 89
all 14565
imp 14566 89
imp 113 14567
imp 14563 14568
all 14569
spec 130 224 2533
spec 14570 1558 14571
spec 14556 2594 14572
= 25 17
imp 14574 89
all 14575
imp 14576 89
= 222 574
imp 14578 89
all 14579
imp 14580 89
= 14518 1794
imp 14582 89
all 14583
imp 14584 89
imp 126 14585
imp 555 14586
imp 14581 14587
= 222 581
imp 14589 89
all 14590
imp 14591 89
= 14503 6309
imp 14593 89
all 14594
imp 14595 89
imp 113 14596
imp 303 14597
imp 14592 14598
all 14599
= 14503 153
imp 14601 89
all 14602
imp 14603 89
imp 113 14604
imp 303 14605
imp 2154 14606
all 14607
all 14608
spec 914 51 2533
spec 14609 132 14610
spec 14600 5 14611
spec 14588 5 14612
mp 1241 14613 2533
imp 7452 3145
imp 14615 89
imp 14616 89
imp 237 14617
imp 14618 89
imp 14619 89
all 14620
imp 14621 89
imp 14622 89
all 14623
imp 14624 89
imp 14625 307
imp 745 7312
all 14627
all 14628
imp 14629 839
imp 14630 89
imp 14631 89
imp 237 14632
imp 14633 89
imp 14634 89
all 14635
imp 14636 89
imp 14637 89
all 14638
imp 14639 89
imp 14640 307
all 14641
spec 1052 132 2533
imp 2121 307
imp 1485 14644
spec 10328 221 10329
spec 14645 132 14646
spec 107 51 2533
mp 1485 14647 14648
mp 1241 14649 2533
mp 1228 14643 14650
spec 14642 117 14651
spec 14626 5 14652
mp 1202 14653 2533
mp 303 14614 14654
spec 97 5 2533
mp 14577 14655 14656
mp 14550 14573 14657
= 1558 2594
spec 13544 2594 13545
mp 14659 14660 2614
mp 14546 14658 14661
mp 14507 14542 14662
mp 14488 14501 14663
= 7350 8648
imp 14665 89
all 14666
imp 14667 89
+ 8653 7348
= 17 14669
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
imp 14668 14674
imp 14675 89
imp 14676 89
imp 8778 14677
imp 14678 89
imp 14679 89
imp 237 14680
imp 14681 89
imp 14682 89
all 14683
imp 14684 89
imp 14685 89
all 14686
imp 14687 89
* 257 752
s 14689
+ 14690 1
= 14691 8685
imp 14692 89
all 14693
imp 14694 89
+ 8690 14689
= 17 14696
imp 14697 89
all 14698
imp 14699 89
imp 14700 89
imp 14695 14701
imp 14702 89
imp 14703 89
imp 8818 14704
imp 14705 89
imp 14706 89
imp 237 14707
imp 14708 89
imp 14709 89
all 14710
imp 14711 89
imp 14712 89
all 14713
imp 14714 89
imp 1172 7227
all 14716
all 14717
imp 14718 3076
imp 14719 89
imp 14720 89
imp 237 14721
imp 14722 89
imp 14723 89
all 14724
imp 14725 89
imp 14726 89
all 14727
imp 14728 89
imp 14729 14497
imp 14715 14730
imp 14317 14731
imp 10567 14732
= 174 2813
imp 14734 89
all 14735
imp 14736 89
imp 14737 7312
all 14738
all 14739
s 2426
* 14741 5
s 14742
= 624 14743
imp 14744 89
all 14745
imp 14746 89
* 1 14743
+ 14748 132
= 17 14749
imp 14750 89
all 14751
imp 14752 89
imp 14753 89
imp 14747 14754
imp 14755 89
imp 14756 89
imp 14740 14757
imp 14758 89
imp 14759 89
imp 237 14760
imp 14761 89
imp 14762 89
all 14763
imp 14764 89
imp 14765 89
all 14766
imp 14767 89
imp 3126 7312
all 14769
all 14770
imp 14771 3145
imp 14772 89
imp 14773 89
imp 237 14774
imp 14775 89
imp 14776 89
all 14777
imp 14778 89
imp 14779 89
all 14780
imp 14781 89
imp 14782 113
imp 14768 14783
imp 14324 14784
imp 10616 14785
all 14786
= 294 752
imp 14788 89
all 14789
imp 14790 89
s 2741
= 174 14792
imp 14793 89
all 14794
imp 14795 89
imp 14796 7547
all 14797
all 14798
s 2750
* 14800 5
s 14801
= 624 14802
imp 14803 89
all 14804
imp 14805 89
* 1 14802
+ 14807 132
= 17 14808
imp 14809 89
all 14810
imp 14811 89
imp 14812 89
imp 14806 14813
imp 14814 89
imp 14815 89
imp 14799 14816
imp 14817 89
imp 14818 89
imp 237 14819
imp 14820 89
imp 14821 89
all 14822
imp 14823 89
imp 14824 89
all 14825
imp 14826 89
imp 990 7547
all 14828
all 14829
imp 14830 1025
imp 14831 89
imp 14832 89
imp 237 14833
imp 14834 89
imp 14835 89
all 14836
imp 14837 89
imp 14838 89
all 14839
imp 14840 89
imp 14841 113
imp 14827 14842
imp 14331 14843
imp 14791 14844
all 14845
all 14846
= 294 785
imp 14848 89
all 14849
imp 14850 89
imp 1172 7689
all 14852
all 14853
imp 14854 1191
imp 14855 89
imp 14856 89
imp 237 14857
imp 14858 89
imp 14859 89
all 14860
imp 14861 89
imp 14862 89
all 14863
imp 14864 89
imp 990 7689
all 14866
all 14867
imp 14868 1025
imp 14869 89
imp 14870 89
imp 237 14871
imp 14872 89
imp 14873 89
all 14874
imp 14875 89
imp 14876 89
all 14877
imp 14878 89
imp 14879 113
imp 14865 14880
imp 137 14881
imp 14851 14882
all 14883
all 14884
all 14885
spec 1236 132 2533
spec 14886 361 14887
spec 14847 17 14888
spec 14787 2594 14889
spec 14733 1 14890
mp 1228 14891 14650
mp 902 14892 2533
= 8937 8685
imp 14894 89
all 14895
imp 14896 89
+ 8690 8935
= 17 14898
imp 14899 89
all 14900
imp 14901 89
imp 14902 89
imp 14897 14903
imp 14904 89
imp 14905 89
imp 8818 14906
imp 14907 89
imp 14908 89
imp 237 14909
imp 14910 89
imp 14911 89
all 14912
imp 14913 89
imp 14914 89
all 14915
imp 14916 89
imp 14625 14917
imp 855 7312
all 14919
all 14920
s 11690
+ 14922 1
= 14923 864
imp 14924 89
all 14925
imp 14926 89
+ 869 11690
= 17 14928
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
imp 14927 14933
imp 14934 89
imp 14935 89
imp 14921 14936
imp 14937 89
imp 14938 89
imp 237 14939
imp 14940 89
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
all 14945
imp 14946 89
imp 14640 14947
all 14948
spec 892 132 2533
spec 14949 117 14950
spec 14918 5 14951
mp 1202 14952 2533
mp 14688 14893 14953
mp 1216 14954 2533
mp 14484 14664 14955
intro 14956
intro 14957
intro 14958
intro 14959
gen 14960
gen 14961
gen 14962
gen 14963
gen 14964
mp 1250 14480 14965
intro 14966
imp 197 126
imp 1535 14968
spec 1060 5 2533
spec 14969 1 14970
= 2454 3131
imp 14972 89
all 14973
imp 14974 89
+ 3136 257
= 17 14976
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
imp 14975 14981
imp 14982 89
imp 14983 89
imp 7452 14984
imp 14985 89
imp 14986 89
imp 237 14987
imp 14988 89
imp 14989 89
all 14990
imp 14991 89
imp 14992 89
all 14993
imp 14994 89
imp 14729 1535
imp 14995 14996
imp 14177 14997
imp 7479 14377
imp 14999 89
imp 15000 89
imp 237 15001
imp 15002 89
imp 15003 89
all 15004
imp 15005 89
imp 15006 89
all 15007
imp 15008 89
imp 14782 1057
imp 15009 15010
imp 14208 15011
all 15012
imp 2745 7547
all 15014
all 15015
imp 15016 5609
imp 15017 89
imp 15018 89
imp 237 15019
imp 15020 89
imp 15021 89
all 15022
imp 15023 89
imp 15024 89
all 15025
imp 15026 89
imp 14841 1057
imp 15027 15028
imp 14216 15029
all 15030
all 15031
imp 14879 1057
imp 14865 15033
imp 137 15034
all 15035
all 15036
all 15037
spec 1223 132 2533
spec 15038 117 15039
spec 15032 17 15040
spec 15013 5 15041
spec 14998 1 15042
mp 137 15043 2533
mp 1202 15044 2533
mp 1216 15045 2533
mp 1057 14971 15046
imp 14729 307
mp 1228 14643 2533
spec 14642 17 15049
spec 15048 1 15050
mp 1216 15051 2533
mp 307 13768 15052
mp 3849 15053 12313
intro 15054
mp 197 15047 15055
intro 15056
intro 15057
intro 15058
intro 15059
gen 15060
gen 15061
gen 15062
gen 15063
gen 15064
mp 1237 14967 15065
intro 15066
imp 14640 89
all 15068
imp 7561 89
all 15070
imp 15071 89
spec 897 257 2533
spec 15072 1 15073
imp 14771 14984
imp 15075 89
imp 15076 89
imp 237 15077
imp 15078 89
imp 15079 89
all 15080
imp 15081 89
imp 15082 89
all 15083
imp 15084 89
s 6589
+ 15086 1
= 15087 3131
imp 15088 89
all 15089
imp 15090 89
+ 3136 6589
= 17 15092
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
imp 15091 15097
imp 15098 89
imp 15099 89
imp 14771 15100
imp 15101 89
imp 15102 89
imp 237 15103
imp 15104 89
imp 15105 89
all 15106
imp 15107 89
imp 15108 89
all 15109
imp 15110 89
imp 2420 7547
all 15112
all 15113
s 10860
+ 15115 1
= 15116 2428
imp 15117 89
all 15118
imp 15119 89
+ 2433 10860
= 17 15121
imp 15122 89
all 15123
imp 15124 89
imp 15125 89
imp 15120 15126
imp 15127 89
imp 15128 89
imp 15114 15129
imp 15130 89
imp 15131 89
imp 237 15132
imp 15133 89
imp 15134 89
all 15135
imp 15136 89
imp 15137 89
all 15138
imp 15139 89
imp 15114 5583
imp 15141 89
imp 15142 89
imp 237 15143
imp 15144 89
imp 15145 89
all 15146
imp 15147 89
imp 15148 89
all 15149
imp 15150 89
imp 15151 13223
imp 15140 15152
imp 2745 7689
all 15154
all 15155
imp 15156 5609
imp 15157 89
imp 15158 89
imp 237 15159
imp 15160 89
imp 15161 89
all 15162
imp 15163 89
imp 15164 89
all 15165
imp 15166 89
imp 15156 2790
imp 15168 89
imp 15169 89
imp 237 15170
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
all 15176
imp 15177 89
imp 15178 109
imp 15167 15179
all 15180
imp 990 7762
all 15182
all 15183
imp 15184 1074
imp 15185 89
imp 15186 89
imp 237 15187
imp 15188 89
imp 15189 89
all 15190
imp 15191 89
imp 15192 89
all 15193
imp 15194 89
imp 15184 1025
imp 15196 89
imp 15197 89
imp 237 15198
imp 15199 89
imp 15200 89
all 15201
imp 15202 89
imp 15203 89
all 15204
imp 15205 89
imp 15206 109
imp 15195 15207
all 15208
all 15209
spec 1090 574 2533
spec 15210 132 15211
spec 15181 316 15212
spec 15153 17 15213
imp 573 7547
all 15215
all 15216
= 15116 5635
imp 15218 89
all 15219
imp 15220 89
+ 5640 10860
= 17 15222
imp 15223 89
all 15224
imp 15225 89
imp 15226 89
imp 15221 15227
imp 15228 89
imp 15229 89
imp 15217 15230
imp 15231 89
imp 15232 89
imp 237 15233
imp 15234 89
imp 15235 89
all 15236
imp 15237 89
imp 15238 89
all 15239
imp 15240 89
+ 2741 581
= 174 15242
imp 15243 89
all 15244
imp 15245 89
imp 15246 7547
all 15247
all 15248
s 7857
+ 15250 1
+ 785 257
s 15252
* 15253 5
s 15254
= 15251 15255
imp 15256 89
all 15257
imp 15258 89
* 1 15255
+ 15260 7857
= 17 15261
imp 15262 89
all 15263
imp 15264 89
imp 15265 89
imp 15259 15266
imp 15267 89
imp 15268 89
imp 15249 15269
imp 15270 89
imp 15271 89
imp 237 15272
imp 15273 89
imp 15274 89
all 15275
imp 15276 89
imp 15277 89
all 15278
imp 15279 89
imp 14841 15280
+ 2805 574
= 174 15282
imp 15283 89
all 15284
imp 15285 89
imp 15286 7689
all 15287
all 15288
s 10886
+ 15290 1
+ 2416 132
s 15292
* 15293 5
s 15294
= 15291 15295
imp 15296 89
all 15297
imp 15298 89
* 1 15295
+ 15300 10886
= 17 15301
imp 15302 89
all 15303
imp 15304 89
imp 15305 89
imp 15299 15306
imp 15307 89
imp 15308 89
imp 15289 15309
imp 15310 89
imp 15311 89
imp 237 15312
imp 15313 89
imp 15314 89
all 15315
imp 15316 89
imp 15317 89
all 15318
imp 15319 89
imp 7703 15320
all 15321
= 2749 2428
imp 15323 89
all 15324
imp 15325 89
+ 2433 574
= 17 15327
imp 15328 89
all 15329
imp 15330 89
imp 15331 89
imp 15326 15332
imp 15333 89
imp 15334 89
imp 7479 15335
imp 15336 89
imp 15337 89
imp 237 15338
imp 15339 89
imp 15340 89
all 15341
imp 15342 89
imp 15343 89
all 15344
imp 15345 89
imp 15016 2790
imp 15347 89
imp 15348 89
imp 237 15349
imp 15350 89
imp 15351 89
all 15352
imp 15353 89
imp 15354 89
all 15355
imp 15356 89
+ 7673 574
= 174 15358
imp 15359 89
all 15360
imp 15361 89
imp 15362 7762
all 15363
all 15364
+ 2741 132
s 15366
* 15367 5
s 15368
= 1132 15369
imp 15370 89
all 15371
imp 15372 89
* 1 15369
+ 15374 1130
= 17 15375
imp 15376 89
all 15377
imp 15378 89
imp 15379 89
imp 15373 15380
imp 15381 89
imp 15382 89
imp 15365 15383
imp 15384 89
imp 15385 89
imp 237 15386
imp 15387 89
imp 15388 89
all 15389
imp 15390 89
imp 15391 89
all 15392
imp 15393 89
imp 7776 15394
all 15395
all 15396
imp 15357 15397
v n15
* 5 15399
s 15400
+ 15401 1
= 15402 263
imp 15403 89
all 15404
imp 15405 89
+ 268 15400
= 132 15407
imp 15408 89
all 15409
imp 15410 89
imp 15411 89
imp 15406 15412
imp 15413 89
imp 256 15414
imp 745 15415
all 15416
all 15417
imp 15418 839
imp 15419 89
imp 15420 89
imp 237 15421
imp 15422 89
imp 15423 89
all 15424
imp 15425 89
imp 15426 89
all 15427
imp 15428 89
imp 1126 15415
all 15430
all 15431
imp 15432 1150
imp 15433 89
imp 15434 89
imp 237 15435
imp 15436 89
imp 15437 89
all 15438
imp 15439 89
imp 15440 89
all 15441
imp 15442 89
imp 15429 15443
all 15444
all 15445
imp 7703 15446
all 15447
spec 1167 574 2533
spec 15448 257 15449
spec 15398 117 15450
mp 15346 15451 2533
spec 15322 5 15452
spec 15281 1 15453
mp 14640 15454 2533
subst 15241 537 132 2533 15455
mp 15111 15214 15456
mp 15085 15457 2533
= 316 316
= 1560 1558
imp 15460 89
spec 15461 1 2533
refl 316
law 15463
mp 15459 15462 15464
intro 15465
subst 12232 316 17 15458 15466
mp 13180 2533 15467
intro 15468
gen 15469
mp 15069 15074 15470
intro 15471
dne 15472
mp 320 2533 15473
intro 15474
gen 15475
mp 136 2533 15476
intro 15477
dne 15478
intro 15479
intro 15480
intro 15481
gen 15482
gen 15483
gen 15484
gen 15485
gen 15486
mp 1224 15067 15487
intro 15488
+ 752 851
= 174 15490
imp 15491 89
all 15492
imp 15493 89
imp 15494 1107
all 15495
all 15496
+ 574 623
s 15498
* 15499 5
s 15500
= 1132 15501
imp 15502 89
all 15503
imp 15504 89
* 1 15501
+ 15506 1130
= 17 15507
imp 15508 89
all 15509
imp 15510 89
imp 15511 89
imp 15505 15512
imp 15513 89
imp 15514 89
imp 15497 15515
imp 15516 89
imp 15517 89
imp 237 15518
imp 15519 89
imp 15520 89
all 15521
imp 15522 89
imp 15523 89
all 15524
imp 15525 89
imp 7211 15526
all 15527
imp 1163 15528
all 15529
imp 241 1006
all 15531
all 15532
imp 15533 947
imp 15534 89
imp 15535 89
imp 237 15536
imp 15537 89
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
all 15542
imp 15543 89
+ 581 0
= 174 15545
imp 15546 89
all 15547
imp 15548 89
imp 15549 1006
all 15550
all 15551
* 2716 5
s 15553
= 7501 15554
imp 15555 89
all 15556
imp 15557 89
* 1 15554
+ 15559 1586
= 17 15560
imp 15561 89
all 15562
imp 15563 89
imp 15564 89
imp 15558 15565
imp 15566 89
imp 15567 89
imp 15552 15568
imp 15569 89
imp 15570 89
imp 237 15571
imp 15572 89
imp 15573 89
all 15574
imp 15575 89
imp 15576 89
all 15577
imp 15578 89
imp 15544 15579
all 15580
ind 1163
+ 752 0
= 174 15583
imp 15584 89
all 15585
imp 15586 89
imp 15587 1107
all 15588
all 15589
+ 574 0
s 15591
* 15592 5
s 15593
= 727 15594
imp 15595 89
all 15596
imp 15597 89
* 1 15594
+ 15599 117
= 17 15600
imp 15601 89
all 15602
imp 15603 89
imp 15604 89
imp 15598 15605
imp 15606 89
imp 15607 89
imp 15590 15608
imp 15609 89
imp 15610 89
imp 237 15611
imp 15612 89
imp 15613 89
all 15614
imp 15615 89
imp 15616 89
all 15617
imp 15618 89
= 1 69
= 70 17
imp 241 1107
all 15622
all 15623
imp 15624 947
imp 15625 89
imp 15626 89
imp 237 15627
imp 15628 89
imp 15629 89
all 15630
imp 15631 89
imp 15632 89
all 15633
imp 15634 89
imp 15635 959
spec 961 117 2533
spec 15636 1 15637
mp 15544 15638 2533
subst 1480 1 51 15639 6022
subst 15621 51 1 15640 8575
refl 59
law 15642
subst 15620 59 5 15641 15643
= 2454 5635
imp 15645 89
all 15646
imp 15647 89
+ 5640 257
= 17 15649
imp 15650 89
all 15651
imp 15652 89
imp 15653 89
imp 15648 15654
imp 15655 89
imp 15656 89
imp 7140 15657
imp 15658 89
imp 15659 89
imp 237 15660
imp 15661 89
imp 15662 89
all 15663
imp 15664 89
imp 15665 89
all 15666
imp 15667 89
subst 15668 17 7425 12319 2533
subst 15619 5 59 15644 15669
intro 15670
gen 15671
mp 15581 15582 15672
imp 1987 7227
all 15674
all 15675
imp 15676 2007
imp 15677 89
imp 15678 89
imp 237 15679
imp 15680 89
imp 15681 89
all 15682
imp 15683 89
imp 15684 89
all 15685
imp 15686 89
imp 1172 7312
all 15688
all 15689
imp 15690 3076
imp 15691 89
imp 15692 89
imp 237 15693
imp 15694 89
imp 15695 89
all 15696
imp 15697 89
imp 15698 89
all 15699
imp 15700 89
= 5 6592
imp 15702 89
imp 15701 15703
imp 15704 89
imp 15705 89
all 15706
imp 15707 89
imp 15687 15708
imp 14921 975
imp 15710 89
imp 15711 89
imp 237 15712
imp 15713 89
imp 15714 89
all 15715
imp 15716 89
imp 15717 89
all 15718
imp 15719 89
= 5 11541
imp 15721 89
imp 14841 15722
imp 15723 89
imp 15724 89
all 15725
imp 15726 89
imp 15720 15727
all 15728
spec 1047 132 2533
spec 15729 5 15730
spec 15709 1 15731
mp 7211 15732 2533
+ 785 1983
= 174 15734
imp 15735 89
all 15736
imp 15737 89
imp 15738 7227
all 15739
all 15740
+ 2210 1
+ 581 625
s 15743
* 15744 5
s 15745
= 15742 15746
imp 15747 89
all 15748
imp 15749 89
* 1 15746
+ 15751 2209
= 17 15752
imp 15753 89
all 15754
imp 15755 89
imp 15756 89
imp 15750 15757
imp 15758 89
imp 15759 89
imp 15741 15760
imp 15761 89
imp 15762 89
imp 237 15763
imp 15764 89
imp 15765 89
all 15766
imp 15767 89
imp 15768 89
all 15769
imp 15770 89
+ 2416 2426
= 174 15772
imp 15773 89
all 15774
imp 15775 89
imp 15776 7312
all 15777
all 15778
s 15490
* 15780 5
s 15781
= 727 15782
imp 15783 89
all 15784
imp 15785 89
* 1 15782
+ 15787 117
= 17 15788
imp 15789 89
all 15790
imp 15791 89
imp 15792 89
imp 15786 15793
imp 15794 89
imp 15795 89
imp 15779 15796
imp 15797 89
imp 15798 89
imp 237 15799
imp 15800 89
imp 15801 89
all 15802
imp 15803 89
imp 15804 89
all 15805
imp 15806 89
* 316 257
* 1558 574
= 15809 1
* 117 2611
* 132 916
= 15812 1560
subst 1460 5 2611 2533 6086
refl 15811
law 15815
subst 15813 2611 5 15814 15816
* 1 859
= 1 15812
= 15812 1
* 1037 257
* 2594 1
* 5 1560
= 15822 15823
spec 85 117 6603
spec 15824 257 15825
= 15809 6592
refl 15808
law 15828
subst 15827 316 1037 13234 15829
= 1 15809
* 1640 1
* 257 59
= 15832 15833
all 15834
spec 86 117 2533
spec 15835 1 15836
spec 6670 257 15837
subst 15831 15808 15811 15838 15829
subst 15820 15808 15821 15830 15839
subst 15820 15821 15818 15826 15840
subst 15819 15811 15818 15841 15816
subst 15810 15821 15818 15826 15830
subst 15810 15818 15811 15842 15843
subst 15810 15811 153 15817 15844
* 10860 785
s 15846
+ 15847 1
= 15848 5635
imp 15849 89
all 15850
imp 15851 89
+ 5640 15846
= 17 15853
imp 15854 89
all 15855
imp 15856 89
imp 15857 89
imp 15852 15858
imp 15859 89
imp 15860 89
imp 7347 15861
imp 15862 89
imp 15863 89
imp 237 15864
imp 15865 89
imp 15866 89
all 15867
imp 15868 89
imp 15869 89
all 15870
imp 15871 89
s 138
+ 132 173
s 7869
= 15875 1
+ 51 1639
+ 257 361
= 1 15878
= 15878 1
+ 132 5438
+ 257 4051
= 15882 1
+ 51 138
+ 51 7869
= 15885 294
refl 15884
law 15887
subst 15886 138 1639 7967 15888
+ 257 294
+ 51 2705
= 15890 15891
spec 11570 51 11571
spec 15892 17 15893
subst 15883 15884 15877 15889 15894
= 15878 2705
refl 15874
law 15897
subst 15896 173 5438 7439 15898
subst 15880 15881 15877 15895 15899
subst 15879 15874 15877 15900 15898
+ 1639 51
+ 7937 51
= 15903 1
+ 17 2668
+ 117 294
+ 51 118
= 15906 15907
spec 7886 51 7887
spec 15908 132 15909
+ 17 2704
+ 117 2710
= 15912 118
refl 15911
law 15914
subst 15913 2704 2668 2709 15915
spec 7955 51 7956
subst 15904 15911 15905 15916 15917
subst 15904 15905 15877 15910 15918
s 1639
= 1 15903
+ 1639 0
s 15922
+ 7937 0
s 15924
= 15925 198
add0 1639
law 15927
refl 15923
law 15929
subst 15926 15922 1639 15928 15930
addS 1639 0
law 15932
subst 15904 15923 15920 15931 15933
refl 15902
law 15935
subst 15921 15902 15920 15934 15936
= 15875 198
refl 15873
law 15939
subst 15938 138 1639 7967 15940
subst 15876 15920 15902 15937 15941
subst 15876 15902 15877 15919 15942
subst 15876 15877 15874 15901 15943
+ 785 581
= 174 15945
imp 15946 89
all 15947
imp 15948 89
imp 15949 7227
all 15950
all 15951
+ 581 257
s 15953
* 15954 5
s 15955
= 15087 15956
imp 15957 89
all 15958
imp 15959 89
* 1 15956
+ 15961 6589
= 17 15962
imp 15963 89
all 15964
imp 15965 89
imp 15966 89
imp 15960 15967
imp 15968 89
imp 15969 89
imp 15952 15970
imp 15971 89
imp 15972 89
imp 237 15973
imp 15974 89
imp 15975 89
all 15976
imp 15977 89
imp 15978 89
all 15979
imp 15980 89
+ 2416 752
= 174 15982
imp 15983 89
all 15984
imp 15985 89
imp 15986 7312
all 15987
all 15988
s 1122
* 15990 5
s 15991
= 727 15992
imp 15993 89
all 15994
imp 15995 89
* 1 15992
+ 15997 117
= 17 15998
imp 15999 89
all 16000
imp 16001 89
imp 16002 89
imp 15996 16003
imp 16004 89
imp 16005 89
imp 15989 16006
imp 16007 89
imp 16008 89
imp 237 16009
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
imp 16014 89
all 16015
imp 16016 89
s 15982
= 174 16018
imp 16019 89
all 16020
imp 16021 89
imp 16022 7312
all 16023
all 16024
s 15990
* 16026 5
s 16027
= 14923 16028
imp 16029 89
all 16030
imp 16031 89
* 1 16028
+ 16033 11690
= 17 16034
imp 16035 89
all 16036
imp 16037 89
imp 16038 89
imp 16032 16039
imp 16040 89
imp 16041 89
imp 16025 16042
imp 16043 89
imp 16044 89
imp 237 16045
imp 16046 89
imp 16047 89
all 16048
imp 16049 89
imp 16050 89
all 16051
imp 16052 89
imp 16017 16053
imp 855 7547
all 16055
all 16056
* 117 2416
s 16058
+ 16059 1
= 16060 864
imp 16061 89
all 16062
imp 16063 89
+ 869 16058
= 17 16065
imp 16066 89
all 16067
imp 16068 89
imp 16069 89
imp 16064 16070
imp 16071 89
imp 16072 89
imp 16057 16073
imp 16074 89
imp 16075 89
imp 237 16076
imp 16077 89
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
all 16082
imp 16083 89
imp 7561 16084
all 16085
spec 892 257 2533
spec 16086 138 16087
spec 16054 316 16088
= 15251 15992
imp 16090 89
all 16091
imp 16092 89
+ 15997 7857
= 17 16094
imp 16095 89
all 16096
imp 16097 89
imp 16098 89
imp 16093 16099
imp 16100 89
imp 16101 89
imp 15989 16102
imp 16103 89
imp 16104 89
imp 237 16105
imp 16106 89
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
all 16111
imp 16112 89
imp 15701 16113
spec 16114 1 2533
mp 7241 16115 2533
mp 15981 16089 16116
subst 15872 15873 15874 15944 16117
subst 15807 15808 153 15845 16118
intro 16119
mp 7242 2533 2533
intro 16121
intro 16122
mp 7244 2533 16123
intro 16124
dne 16125
mp 7242 16120 16126
intro 16127
mp 7241 2533 2533
intro 16129
intro 16130
mp 7244 2533 16131
intro 16132
dne 16133
mp 7241 16128 16134
intro 16135
mp 7245 16136 2533
mp 15771 2533 16137
intro 16138
gen 16139
mp 7247 15733 16140
intro 16141
dne 16142
intro 16143
gen 16144
intro 16145
gen 16146
mp 15530 15673 16147
intro 16148
gen 16149
gen 16150
gen 16151
mp 1168 15489 16152
intro 16153
= 624 1993
imp 16155 89
all 16156
imp 16157 89
+ 1998 132
= 17 16159
imp 16160 89
all 16161
imp 16162 89
imp 16163 89
imp 16158 16164
imp 16165 89
imp 16166 89
imp 1990 16167
imp 16168 89
imp 16169 89
imp 237 16170
imp 16171 89
imp 16172 89
all 16173
imp 16174 89
imp 16175 89
all 16176
imp 16177 89
imp 2018 109
imp 16178 16179
all 16180
all 16181
imp 1089 16182
all 16183
= 624 224
imp 16185 89
all 16186
imp 16187 89
+ 229 132
= 17 16189
imp 16190 89
all 16191
imp 16192 89
imp 16193 89
imp 16188 16194
imp 16195 89
imp 16196 89
imp 7121 16197
imp 16198 89
imp 16199 89
imp 237 16200
imp 16201 89
imp 16202 89
all 16203
imp 16204 89
imp 16205 89
all 16206
imp 16207 89
imp 7132 109
imp 16208 16209
all 16210
all 16211
ind 1089
imp 15544 959
spec 961 17 2533
spec 16214 1 16215
mp 7132 16216 2533
subst 1480 1 51 16217 6022
spec 16214 5 16215
mp 16208 16219 2533
subst 1602 51 1 16218 16220
intro 16221
intro 16222
gen 16223
gen 16224
mp 16212 16213 16225
= 17 6869
imp 16227 89
imp 7189 16228
imp 16229 89
imp 16230 89
all 16231
imp 14625 7243
imp 16233 89
imp 16234 89
all 16235
imp 16236 89
imp 8813 16237
imp 8934 975
imp 16239 89
imp 16240 89
imp 237 16241
imp 16242 89
imp 16243 89
all 16244
imp 16245 89
imp 16246 89
all 16247
imp 16248 89
imp 8881 15703
imp 16250 89
imp 16251 89
all 16252
imp 16253 89
imp 16249 16254
all 16255
spec 1047 117 2533
spec 16256 17 16257
spec 16238 5 16258
mp 16178 16259 2533
= 17 2611
imp 16261 89
imp 14625 16262
imp 16263 89
imp 16264 89
all 16265
imp 7490 15703
imp 16267 89
imp 16268 89
all 16269
imp 16270 89
imp 8853 16271
spec 15729 117 15730
spec 16272 5 16273
mp 8802 16274 2533
= 6717 1
mp 16261 2533 2533
intro 16277
intro 16278
mp 16263 2533 16279
intro 16280
dne 16281
subst 1441 17 2611 16282 13313
= 6717 6592
imp 7452 8372
imp 16285 89
imp 16286 89
imp 237 16287
imp 16288 89
imp 16289 89
all 16290
imp 16291 89
imp 16292 89
all 16293
imp 16294 89
imp 7479 2467
imp 16296 89
imp 16297 89
imp 237 16298
imp 16299 89
imp 16300 89
all 16301
imp 16302 89
imp 16303 89
all 16304
imp 16305 89
imp 7490 1602
imp 16306 16307
imp 15357 109
imp 15027 16309
all 16310
spec 16311 5 2533
spec 16308 1 16312
= 117 258
imp 16314 89
imp 16295 16315
mp 16295 2533 2533
intro 16317
intro 16318
mp 16316 2533 16319
intro 16320
dne 16321
mp 16295 16313 16322
mp 14625 2533 2533
intro 16324
intro 16325
mp 16263 2533 16326
intro 16327
dne 16328
mp 14625 16323 16329
refl 258
law 16331
subst 16284 5 1 16330 16332
subst 16276 2611 17 16283 16333
mp 16314 2533 2533
intro 16335
intro 16336
mp 16316 2533 16337
intro 16338
dne 16339
subst 2588 258 17 16334 16340
mp 10802 2533 16341
intro 16342
gen 16343
mp 16266 16275 16344
intro 16345
dne 16346
mp 37 2533 16347
intro 16348
gen 16349
mp 16232 16260 16350
intro 16351
dne 16352
intro 16353
intro 16354
gen 16355
gen 16356
intro 16357
gen 16358
mp 16184 16226 16359
gen 16360
mp 1091 16154 16361
intro 16362
= 12611 17
imp 16364 89
all 16365
imp 16366 89
= 118 153
imp 16368 89
all 16369
imp 16370 89
= 133 151
imp 16372 89
all 16373
imp 16374 89
= 152 5
imp 16376 89
all 16377
imp 16378 89
imp 16379 697
imp 16375 16380
imp 113 12190
imp 13346 16382
all 16383
spec 130 17 2533
spec 16384 70 16385
spec 16381 5 16386
= 133 1558
imp 16388 89
all 16389
imp 16390 89
imp 307 16391
spec 337 17 2533
spec 16392 1 16393
mp 307 16394 13699
mp 16371 16387 16395
imp 12481 16379
spec 115 70 2533
spec 16397 5 16398
mp 1054 16399 2533
mp 16367 16396 16400
intro 16401
= 153 316
subst 16403 1 0 2533 12496
subst 12481 7165 0 7169 16404
subst 1602 70 0 16405 12497
mp 1408 2533 16406
intro 16407
mp 197 16402 16408
mp 122 2533 16409
intro 16410
gen 16411
mp 1056 2533 16412
intro 16413
dne 16414
intro 16415
intro 16416
gen 16417
gen 16418
mp 1061 16363 16419
intro 16420
imp 986 307
all 16422
imp 1050 16423
all 16424
imp 958 307
all 16426
ind 1050
spec 97 51 2533
subst 307 51 1 7137 16429
intro 16430
gen 16431
mp 16427 16428 16432
subst 1460 5 1037 7814 6086
spec 314 1 2533
spec 313 117 16435
imp 7189 307
spec 16437 1 2533
mp 1036 16438 7822
mp 307 16436 16439
mp 422 16440 2533
subst 307 1037 5 16434 16441
mp 303 2533 16442
intro 16443
gen 16444
mp 1043 7254 16445
intro 16446
dne 16447
intro 16448
gen 16449
intro 16450
gen 16451
mp 16425 16433 16452
intro 16453
gen 16454
mp 1053 16421 16455
intro 16456
imp 16232 89
= 117 2611
imp 16459 89
imp 14625 16460
imp 16461 89
imp 16462 89
all 16463
imp 16464 89
s 2591
= 7 16466
imp 16467 89
all 16468
imp 16469 89
* 1 16466
+ 16471 5
= 117 16472
imp 16473 89
all 16474
imp 16475 89
imp 16476 89
imp 16470 16477
imp 16478 89
imp 16479 89
all 16480
= 257 249
imp 16482 89
all 16483
imp 16484 89
imp 16485 89
imp 247 16486
imp 16487 89
imp 16488 89
all 16489
imp 16490 89
all 16491
spec 398 5 2533
spec 16492 1 16493
spec 396 117 16494
= 132 6592
imp 16496 89
imp 7490 16497
imp 16498 89
imp 16499 89
all 16500
imp 16501 89
spec 16500 1 2533
= 132 230
imp 16504 89
all 16505
imp 16506 89
imp 16507 89
imp 228 16508
imp 16509 89
= 574 249
imp 16511 89
all 16512
imp 16513 89
imp 16514 89
imp 247 16515
imp 16516 89
= 574 1099
imp 16518 89
all 16519
imp 16520 89
imp 16521 89
imp 1098 16522
imp 16523 89
imp 16517 16524
imp 1172 16525
all 16526
all 16527
= 174 1177
imp 16529 89
all 16530
imp 16531 89
+ 1182 17
= 132 16533
imp 16534 89
all 16535
imp 16536 89
imp 16537 89
imp 16532 16538
imp 16539 89
imp 16540 89
imp 16528 16541
imp 16542 89
imp 16543 89
imp 16510 16544
imp 16545 89
imp 16546 89
all 16547
imp 16548 89
spec 14623 17 2533
= 222 14502
imp 16551 89
all 16552
imp 16553 89
* 1 14502
+ 16555 51
= 117 16556
imp 16557 89
all 16558
imp 16559 89
imp 16560 89
imp 16554 16561
imp 16562 89
* 261 132
s 16564
= 993 16565
imp 16566 89
all 16567
imp 16568 89
* 1 16565
+ 16570 991
= 257 16571
imp 16572 89
all 16573
imp 16574 89
imp 16575 89
imp 16569 16576
imp 16577 89
imp 809 16578
imp 990 16579
all 16580
all 16581
imp 16582 16480
imp 16583 89
imp 16584 89
imp 16563 16585
imp 16586 89
spec 16547 5 2533
mp 16563 2533 2533
= 727 2426
imp 16590 89
all 16591
imp 16592 89
= 7 446
imp 16594 89
all 16595
imp 16596 89
* 1 446
+ 16598 5
= 574 16599
imp 16600 89
all 16601
imp 16602 89
imp 16603 89
imp 16597 16604
imp 16605 89
* 1298 257
s 16607
= 1094 16608
imp 16609 89
all 16610
imp 16611 89
* 1 16608
+ 16613 1092
= 574 16614
imp 16615 89
all 16616
imp 16617 89
imp 16618 89
imp 16612 16619
imp 16620 89
imp 16606 16621
imp 16593 16622
* 261 574
s 16624
= 7214 16625
imp 16626 89
all 16627
imp 16628 89
* 1 16625
+ 16630 7212
= 581 16631
imp 16632 89
all 16633
imp 16634 89
imp 16635 89
imp 16629 16636
imp 16637 89
imp 590 16638
imp 8680 16639
all 16640
spec 16641 5 2533
spec 16623 1 16642
= 11810 1983
imp 16644 89
all 16645
imp 16646 89
= 11865 5
imp 16648 89
all 16649
imp 16650 89
imp 16651 9837
imp 10859 16652
spec 11982 574 11983
spec 16653 851 16654
mp 990 16655 2533
spec 107 574 2533
mp 16647 16656 16657
mp 1987 16643 16658
mp 809 16659 2533
intro 16660
intro 16661
gen 16662
gen 16663
mp 16582 2533 16664
mp 16479 16665 2533
intro 16666
mp 16584 16589 16667
intro 16668
mp 16587 16588 16669
intro 16670
mp 16549 16550 16671
intro 16672
mp 14625 2533 16673
* 1991 17
s 16675
= 918 16676
imp 16677 89
all 16678
imp 16679 89
* 1 16676
+ 16681 916
= 117 16682
imp 16683 89
all 16684
imp 16685 89
imp 16686 89
imp 16680 16687
imp 16688 89
= 624 16676
imp 16690 89
all 16691
imp 16692 89
+ 16681 132
= 117 16694
imp 16695 89
all 16696
imp 16697 89
imp 16698 89
imp 16693 16699
imp 16700 89
* 5545 117
s 16702
= 2454 16703
imp 16704 89
all 16705
imp 16706 89
* 1 16703
+ 16708 257
= 132 16709
imp 16710 89
all 16711
imp 16712 89
imp 16713 89
imp 16707 16714
imp 16715 89
= 7 16703
imp 16717 89
all 16718
imp 16719 89
+ 16708 5
= 132 16721
imp 16722 89
all 16723
imp 16724 89
imp 16725 89
imp 16720 16726
imp 16727 89
imp 16728 2588
imp 16716 16729
* 2424 132
s 16731
= 174 16732
imp 16733 89
all 16734
imp 16735 89
* 1 16732
+ 16737 17
= 257 16738
imp 16739 89
all 16740
imp 16741 89
imp 16742 89
imp 16736 16743
imp 16744 89
= 7 16732
imp 16746 89
all 16747
imp 16748 89
+ 16737 5
= 257 16750
imp 16751 89
all 16752
imp 16753 89
imp 16754 89
imp 16749 16755
imp 16756 89
imp 16757 109
imp 16745 16758
all 16759
= 174 446
imp 16761 89
all 16762
imp 16763 89
+ 16598 17
= 574 16765
imp 16766 89
all 16767
imp 16768 89
imp 16769 89
imp 16764 16770
imp 16771 89
imp 16606 109
imp 16772 16773
all 16774
all 16775
= 581 524
imp 16777 89
all 16778
imp 16779 89
imp 16780 89
imp 522 16781
imp 16782 89
= 581 679
imp 16784 89
all 16785
imp 16786 89
imp 16787 89
imp 678 16788
imp 16789 89
imp 16790 109
imp 16783 16791
all 16792
all 16793
all 16794
spec 692 17 2533
spec 16795 5 16796
spec 16776 623 16797
spec 16760 117 16798
spec 16730 2611 16799
mp 16701 16800 2533
= 2454 625
imp 16802 89
all 16803
imp 16804 89
= 2749 851
imp 16806 89
all 16807
imp 16808 89
* 851 117
s 16810
= 7 16811
imp 16812 89
all 16813
imp 16814 89
* 1 16811
+ 16816 5
= 132 16817
imp 16818 89
all 16819
imp 16820 89
imp 16821 89
imp 16815 16822
imp 16823 89
= 822 16703
imp 16825 89
all 16826
imp 16827 89
+ 16708 820
= 132 16829
imp 16830 89
all 16831
imp 16832 89
imp 16833 89
imp 16828 16834
imp 16835 89
imp 16824 16836
imp 16809 16837
imp 1987 16579
all 16839
spec 16840 132 2533
spec 16838 1 16841
spec 97 623 2533
mp 16805 16842 16843
mp 16479 16844 2533
mp 16689 16801 16845
mp 16459 16674 16846
intro 16847
mp 16462 16503 16848
intro 16849
mp 16502 2533 16850
intro 16851
gen 16852
mp 16481 16495 16853
intro 16854
dne 16855
intro 16856
mp 974 2533 2533
intro 16858
intro 16859
mp 976 2533 16860
intro 16861
dne 16862
mp 974 16857 16863
intro 16864
mp 858 2533 2533
intro 16866
intro 16867
mp 976 2533 16868
intro 16869
dne 16870
mp 858 16865 16871
intro 16872
mp 977 2533 2533
intro 16874
intro 16875
mp 979 2533 16876
intro 16877
dne 16878
mp 977 16873 16879
intro 16880
mp 237 2533 2533
intro 16882
intro 16883
mp 979 2533 16884
intro 16885
dne 16886
mp 237 16881 16887
intro 16888
mp 980 16889 2533
mp 16465 2533 16890
intro 16891
gen 16892
mp 982 2533 16893
intro 16894
dne 16895
mp 16458 2533 16896
intro 16897
gen 16898
mp 985 2533 16899
intro 16900
dne 16901
intro 16902
gen 16903
gen 16904
gen 16905
mp 1048 16457 16906
intro 16907
= 624 14502
imp 16909 89
all 16910
imp 16911 89
+ 16555 132
= 117 16913
imp 16914 89
all 16915
imp 16916 89
imp 16917 89
imp 16912 16918
imp 16919 89
= 7 14502
imp 16921 89
all 16922
imp 16923 89
+ 16555 5
= 117 16925
imp 16926 89
all 16927
imp 16928 89
imp 16929 89
imp 16924 16930
imp 16931 89
imp 16932 2802
imp 16920 16933
= 174 14513
imp 16935 89
all 16936
imp 16937 89
* 1 14513
+ 16939 17
= 132 16940
imp 16941 89
all 16942
imp 16943 89
imp 16944 89
imp 16938 16945
imp 16946 89
= 7 14513
imp 16948 89
all 16949
imp 16950 89
+ 16939 5
= 132 16952
imp 16953 89
all 16954
imp 16955 89
imp 16956 89
imp 16951 16957
imp 16958 89
imp 16959 109
imp 16947 16960
all 16961
= 574 524
imp 16963 89
all 16964
imp 16965 89
imp 16966 89
imp 522 16967
imp 16968 89
= 574 679
imp 16970 89
all 16971
imp 16972 89
imp 16973 89
imp 678 16974
imp 16975 89
imp 16976 109
imp 16969 16977
all 16978
all 16979
all 16980
spec 692 5 2533
spec 16981 1 16982
spec 690 0 16983
spec 16962 17 16984
spec 16934 51 16985
mp 946 16986 2533
mp 237 16987 2533
intro 16988
mp 946 2533 2533
intro 16990
intro 16991
mp 948 2533 16992
intro 16993
dne 16994
mp 946 16989 16995
intro 16996
mp 934 2533 2533
intro 16998
intro 16999
mp 948 2533 17000
intro 17001
dne 17002
mp 934 16997 17003
intro 17004
mp 949 2533 2533
intro 17006
intro 17007
mp 951 2533 17008
intro 17009
dne 17010
mp 949 17005 17011
intro 17012
mp 951 2533 16884
intro 17014
dne 17015
mp 237 17013 17016
intro 17017
mp 952 17018 2533
mp 5331 2533 17019
intro 17020
gen 17021
mp 954 2533 17022
intro 17023
dne 17024
mp 5325 2533 17025
intro 17026
gen 17027
mp 957 2533 17028
intro 17029
dne 17030
intro 17031
gen 17032
gen 17033
mp 962 16908 17034
intro 17035
* 623 17
+ 17037 1
= 17038 153
imp 17039 89
all 17040
imp 17041 89
= 904 17037
imp 17043 89
all 17044
imp 17045 89
* 625 117
= 1132 17047
imp 17048 89
all 17049
imp 17050 89
+ 17047 1
= 17052 5
imp 17053 89
all 17054
imp 17055 89
= 1132 5
imp 17057 89
all 17058
imp 17059 89
imp 17056 17060
imp 17051 17061
= 15742 17
imp 17063 89
all 17064
imp 17065 89
= 15742 5
imp 17067 89
all 17068
imp 17069 89
imp 113 17070
imp 17066 17071
all 17072
s 153
spec 130 17074 2533
spec 17073 5634 17075
spec 17062 70 17076
+ 151 51
+ 17078 1
= 17079 17037
imp 17080 89
all 17081
imp 17082 89
= 904 17078
imp 17084 89
all 17085
imp 17086 89
+ 1130 51
= 1132 17088
imp 17089 89
all 17090
imp 17091 89
+ 17088 1
= 17093 5
imp 17094 89
all 17095
imp 17096 89
imp 17097 17060
imp 17092 17098
+ 153 51
spec 17073 17100 17075
spec 17099 5634 17101
= 17074 17100
= 903 1
imp 17104 17060
spec 115 17074 2533
spec 17105 17100 17106
+ 51 2019
= 1 17078
= 17078 1
+ 2019 51
+ 2259 1
+ 1 2259
= 17112 17113
spec 15 2019 2533
spec 17114 51 17115
= 17078 4756
spec 6870 5 6871
refl 17100
law 17119
subst 17117 153 2019 17118 17120
subst 17110 17111 17108 17116 17121
subst 17109 17100 17108 17122 17120
s 2019
+ 2259 51
= 1 17125
= 17125 1
+ 2019 0
s 17128
+ 2259 0
s 17130
= 17131 198
add0 2019
law 17133
refl 17129
law 17135
subst 17132 17128 2019 17134 17136
addS 2019 0
law 17138
subst 17127 17129 17124 17137 17139
refl 17111
law 17141
subst 17126 17111 17124 17140 17142
= 903 198
refl 17074
law 17145
subst 17144 153 2019 17118 17146
subst 17104 17124 17111 17143 17147
subst 17104 17111 17108 17116 17148
subst 17104 17108 17100 17123 17149
mp 17103 17107 17150
mp 17087 17102 17151
+ 151 17
+ 17153 1
= 17154 17037
imp 17155 89
all 17156
imp 17157 89
= 17079 17153
imp 17159 89
all 17160
imp 17161 89
+ 1130 117
= 17093 17163
imp 17164 89
all 17165
imp 17166 89
+ 17163 1
= 17168 5
imp 17169 89
all 17170
imp 17171 89
imp 17172 17097
imp 17167 17173
+ 2209 51
+ 17175 1
= 17176 17
imp 17177 89
all 17178
imp 17179 89
= 17176 5
imp 17181 89
all 17182
imp 17183 89
imp 113 17184
imp 17180 17185
all 17186
+ 153 5
spec 130 17100 2533
spec 17187 17188 17189
spec 17174 5634 17190
= 152 151
imp 17192 89
all 17193
imp 17194 89
+ 1130 1
= 17196 1130
imp 17197 89
all 17198
imp 17199 89
+ 1130 5
= 17093 17201
imp 17202 89
all 17203
imp 17204 89
imp 307 17205
imp 17200 17206
+ 2209 1
= 17208 2209
imp 17209 89
all 17210
imp 17211 89
+ 2209 17
+ 17213 1
+ 2209 5
= 17214 17215
imp 17216 89
all 17217
imp 17218 89
imp 113 17219
imp 17212 17220
all 17221
+ 6339 1
= 17223 117
imp 17224 89
all 17225
imp 17226 89
+ 6339 17
+ 17228 1
= 17229 140
imp 17230 89
all 17231
imp 17232 89
imp 113 17233
imp 17227 17234
all 17235
all 17236
spec 149 153 2533
spec 17237 153 17238
spec 17222 51 17239
spec 17207 5 17240
spec 97 153 2533
mp 17195 17241 17242
mp 303 17243 2533
mp 17162 17191 17244
= 17188 5634
= 17153 1
imp 17247 17172
spec 115 17188 2533
spec 17248 5634 17249
+ 5 2019
= 1 17037
= 17037 1
* 4051 5
* 2668 17
= 17255 1
+ 223 153
+ 2674 151
= 17258 1
+ 5 153
+ 17 151
= 17261 25
refl 17260
law 17263
subst 17262 153 2019 17118 17264
+ 1 151
= 17258 17266
refl 17257
law 17268
subst 17267 223 5 2684 17269
subst 17259 17260 17251 17265 17270
* 2668 1
+ 55 1560
= 17272 17273
spec 2696 117 2697
spec 17274 5 17275
subst 17256 17257 17251 17271 17276
= 17037 2701
refl 5634
law 17279
subst 17278 361 4051 5292 17280
subst 17253 17254 17251 17277 17281
subst 17252 5634 17251 17282 17280
+ 2019 5
spec 17114 5 17115
= 17153 42
refl 17188
law 17287
subst 17286 153 2019 17118 17288
subst 17247 17284 17251 17285 17289
subst 17247 17251 5634 17283 17290
mp 17246 17250 17291
mp 17158 17245 17292
mp 17083 17152 17293
mp 17046 17077 17294
= 17052 1558
imp 17296 89
all 17297
imp 17298 89
imp 126 17299
imp 14317 17300
* 851 17
+ 17302 1
= 17303 1640
imp 17304 89
all 17305
imp 17306 89
imp 113 17307
imp 14324 17308
all 17309
* 1983 17
+ 17311 1
= 17312 153
imp 17313 89
all 17314
imp 17315 89
imp 113 17316
imp 14331 17317
all 17318
all 17319
spec 162 361 2533
spec 17320 17 17321
spec 17310 5 17322
spec 17301 1 17323
mp 902 17324 2533
mp 113 17325 2533
mp 17042 17295 17326
intro 17327
intro 17328
intro 17329
gen 17330
gen 17331
gen 17332
gen 17333
mp 915 17036 17334
intro 17335
imp 986 89
all 17337
imp 17338 89
imp 896 17339
all 17340
imp 958 89
all 17342
imp 17343 89
ind 896
spec 17342 51 2533
mp 292 17346 8527
intro 17347
mp 17344 17345 17348
imp 2018 89
all 17350
imp 17351 89
spec 17350 2701 2533
s 6887
+ 17354 1
= 17355 1993
imp 17356 89
all 17357
imp 17358 89
+ 1998 6887
= 17 17360
imp 17361 89
all 17362
imp 17363 89
imp 17364 89
imp 17359 17365
imp 17366 89
imp 17367 89
imp 1990 17368
imp 17369 89
imp 17370 89
imp 237 17371
imp 17372 89
imp 17373 89
all 17374
imp 17375 89
imp 17376 89
all 17377
imp 17378 89
imp 1036 17379
= 8892 864
imp 17381 89
all 17382
imp 17383 89
+ 869 6956
= 17 17385
imp 17386 89
all 17387
imp 17388 89
imp 17389 89
imp 17384 17390
imp 17391 89
imp 17392 89
imp 7200 17393
imp 17394 89
imp 17395 89
imp 237 17396
imp 17397 89
imp 17398 89
all 17399
imp 17400 89
imp 17401 89
all 17402
imp 17403 89
imp 1121 17404
all 17405
spec 892 17 2533
spec 17406 5 17407
spec 17380 1 17408
mp 850 17409 2533
mp 889 17353 17410
intro 17411
mp 17352 2533 17412
intro 17413
gen 17414
mp 895 2533 17415
intro 17416
dne 17417
intro 17418
gen 17419
mp 17341 17349 17420
gen 17421
mp 898 17336 17422
intro 17423
* 257 581
s 17425
+ 17426 1
= 17427 8648
imp 17428 89
all 17429
imp 17430 89
+ 8653 17425
= 17 17432
imp 17433 89
all 17434
imp 17435 89
imp 17436 89
imp 17431 17437
imp 17438 89
imp 17439 89
imp 8778 17440
imp 17441 89
imp 17442 89
imp 237 17443
imp 17444 89
imp 17445 89
all 17446
imp 17447 89
imp 17448 89
all 17449
imp 17450 89
= 7 443
imp 17452 89
all 17453
imp 17454 89
* 1 443
+ 17456 5
= 574 17457
imp 17458 89
all 17459
imp 17460 89
imp 17461 89
imp 17455 17462
imp 17463 89
imp 17464 256
imp 8643 17465
all 17466
all 17467
imp 17468 89
imp 17439 17469
imp 17470 89
imp 17471 89
all 17472
imp 17473 89
imp 17474 89
all 17475
imp 590 256
imp 8680 17477
all 17478
all 17479
imp 17480 89
imp 8698 17481
imp 17482 89
imp 17483 89
all 17484
imp 17485 89
imp 17486 89
all 17487
imp 17488 89
= 785 754
imp 17490 89
all 17491
imp 17492 89
imp 17493 89
imp 751 17494
imp 17495 89
imp 17496 256
imp 745 17497
all 17498
all 17499
imp 17500 89
imp 741 17501
imp 17502 89
imp 17503 89
all 17504
imp 17505 89
imp 17506 89
all 17507
imp 17508 89
all 17509
all 17510
spec 777 5 2533
spec 17511 1 17512
spec 775 361 17513
spec 17489 2259 17514
* 574 752
s 17516
+ 17517 1
= 17518 8685
imp 17519 89
all 17520
imp 17521 89
+ 8690 17516
= 17 17523
imp 17524 89
all 17525
imp 17526 89
imp 17527 89
imp 17522 17528
imp 17529 89
imp 17530 89
imp 8818 17531
imp 17532 89
imp 17533 89
imp 237 17534
imp 17535 89
imp 17536 89
all 17537
imp 17538 89
imp 17539 89
all 17540
imp 17541 89
* 581 785
s 17543
+ 17544 1
= 17545 14743
imp 17546 89
all 17547
imp 17548 89
+ 14748 17543
= 17 17550
imp 17551 89
all 17552
imp 17553 89
imp 17554 89
imp 17549 17555
imp 17556 89
imp 17557 89
imp 14740 17558
imp 17559 89
imp 17560 89
imp 237 17561
imp 17562 89
imp 17563 89
all 17564
imp 17565 89
imp 17566 89
all 17567
imp 17568 89
= 117 230
imp 17570 89
all 17571
imp 17572 89
imp 17573 89
imp 228 17574
imp 17575 89
= 257 7219
imp 17577 89
all 17578
imp 17579 89
imp 17580 89
imp 7218 17581
imp 17582 89
imp 16488 17583
imp 8680 17584
all 17585
all 17586
= 117 17523
imp 17588 89
all 17589
imp 17590 89
imp 17591 89
imp 17522 17592
imp 17593 89
imp 17594 89
imp 17587 17595
imp 17596 89
imp 17597 89
imp 17576 17598
imp 17599 89
imp 17600 89
all 17601
imp 17602 89
spec 17567 5 2533
spec 17601 1 2533
= 222 14513
imp 17606 89
all 17607
imp 17608 89
+ 16939 51
= 132 17610
imp 17611 89
all 17612
imp 17613 89
imp 17614 89
imp 17609 17615
imp 17616 89
= 294 851
imp 17618 89
all 17619
imp 17620 89
= 294 1983
imp 17622 89
all 17623
imp 17624 89
= 7 14558
imp 17626 89
all 17627
imp 17628 89
* 1 14558
+ 17630 5
= 257 17631
imp 17632 89
all 17633
imp 17634 89
imp 17635 89
imp 17629 17636
imp 17637 89
imp 17638 16932
imp 17625 17639
spec 17467 0 2533
spec 17640 51 17641
spec 298 257 2533
mp 17621 17642 17643
mp 17617 17644 2533
mp 237 2533 17645
= 5 581
imp 17647 89
* 261 257
s 17649
= 1094 17650
imp 17651 89
all 17652
imp 17653 89
* 1 17650
+ 17655 1092
= 574 17656
imp 17657 89
all 17658
imp 17659 89
imp 17660 89
imp 17654 17661
imp 17662 89
= 14425 2426
imp 17664 89
all 17665
imp 17666 89
= 1299 2750
imp 17668 89
all 17669
imp 17670 89
* 1298 574
s 17672
= 7 17673
imp 17674 89
all 17675
imp 17676 89
* 1 17673
+ 17678 5
= 581 17679
imp 17680 89
all 17681
imp 17682 89
imp 17683 89
imp 17677 17684
imp 17685 89
* 1298 132
s 17687
= 7 17688
imp 17689 89
all 17690
imp 17691 89
* 1 17688
+ 17693 5
= 257 17694
imp 17695 89
all 17696
imp 17697 89
imp 17698 89
imp 17692 17699
imp 17700 89
imp 17686 17701
imp 17671 17702
imp 761 17464
imp 14737 17704
all 17705
spec 17706 6 2533
spec 17703 11586 17707
imp 9837 14433
spec 180 6 2533
spec 17709 581 17710
mp 1172 17711 2533
mp 17667 17708 17712
* 361 574
s 17714
= 7 17715
imp 17716 89
all 17717
imp 17718 89
* 1 17715
+ 17720 5
= 581 17721
imp 17722 89
all 17723
imp 17724 89
imp 17725 89
imp 17719 17726
imp 17727 89
= 7214 17673
imp 17729 89
all 17730
imp 17731 89
+ 17678 7212
= 581 17733
imp 17734 89
all 17735
imp 17736 89
imp 17737 89
imp 17732 17738
imp 17739 89
imp 17728 17740
imp 10885 17741
* 261 581
s 17743
= 7299 17744
imp 17745 89
all 17746
imp 17747 89
* 1 17744
+ 17749 7297
= 752 17750
imp 17751 89
all 17752
imp 17753 89
imp 17754 89
imp 17748 17755
imp 17756 89
imp 761 17757
imp 2420 17758
all 17759
spec 17760 5 2533
spec 17742 1 17761
mp 1172 17762 2533
all 17706
imp 14796 795
all 17765
all 17766
= 727 2750
imp 17768 89
all 17769
imp 17770 89
imp 686 17728
imp 17771 17772
imp 17767 17773
s 2805
= 174 17775
imp 17776 89
all 17777
imp 17778 89
* 173 785
s 17780
= 7 17781
imp 17782 89
all 17783
imp 17784 89
* 1 17781
+ 17786 5
= 2416 17787
imp 17788 89
all 17789
imp 17790 89
imp 17791 89
imp 17785 17792
imp 17793 89
imp 17794 761
imp 17779 17795
all 17796
all 17797
imp 17464 761
imp 14737 17799
imp 17798 17800
all 17801
* 173 2416
s 17803
= 7 17804
imp 17805 89
all 17806
imp 17807 89
* 1 17804
+ 17809 5
= 2741 17810
imp 17811 89
all 17812
imp 17813 89
imp 17814 89
imp 17808 17815
imp 17816 89
imp 17817 794
imp 573 17818
all 17819
all 17820
imp 590 794
imp 802 17822
imp 17821 17823
all 17824
all 17825
* 173 2741
s 17827
= 7 17828
imp 17829 89
all 17830
imp 17831 89
* 1 17828
+ 17833 5
= 2805 17834
imp 17835 89
all 17836
imp 17837 89
imp 17838 89
imp 17832 17839
imp 17840 89
= 2416 583
imp 17842 89
all 17843
imp 17844 89
imp 17845 89
imp 580 17846
imp 17847 89
imp 17841 17848
imp 573 17849
all 17850
all 17851
= 752 705
imp 17853 89
all 17854
imp 17855 89
imp 17856 89
imp 703 17857
imp 17858 89
imp 17859 17794
imp 802 17860
imp 17852 17861
all 17862
all 17863
all 17864
* 173 2805
s 17866
= 7 17867
imp 17868 89
all 17869
imp 17870 89
* 1 17867
+ 17872 5
= 7673 17873
imp 17874 89
all 17875
imp 17876 89
imp 17877 89
imp 17871 17878
imp 17879 89
imp 17880 590
imp 573 17881
all 17882
all 17883
imp 809 17817
imp 802 17885
imp 17884 17886
all 17887
all 17888
all 17889
all 17890
= 7746 787
imp 17892 89
all 17893
imp 17894 89
imp 17895 89
imp 784 17896
imp 17897 89
imp 17898 590
imp 573 17899
all 17900
all 17901
= 2805 583
imp 17903 89
all 17904
imp 17905 89
imp 17906 89
imp 580 17907
imp 17908 89
imp 809 17909
imp 802 17910
imp 17902 17911
all 17912
all 17913
all 17914
all 17915
all 17916
spec 818 257 2533
spec 17917 132 17918
spec 17891 117 17919
spec 17865 17 17920
spec 17826 1983 17921
spec 17802 5 17922
spec 17774 1 17923
mp 17764 17924 2533
mp 8643 17925 2533
mp 256 17926 2533
mp 17464 17763 17927
mp 17663 17713 17928
intro 17929
= 25 752
imp 17931 89
all 17932
imp 17933 89
imp 1603 9837
imp 126 17935
spec 215 5 2533
spec 17936 581 17937
spec 14358 581 14359
mp 8643 17939 2533
mp 17934 17938 17940
mp 17648 17941 2533
mp 1172 17930 17942
mp 1106 2533 17943
intro 17944
* 17 2416
s 17946
+ 17947 1
s 6
* 17949 132
s 17950
= 17948 17951
imp 17952 89
all 17953
imp 17954 89
* 1 17951
+ 17956 17946
= 257 17957
imp 17958 89
all 17959
imp 17960 89
imp 17961 89
imp 17955 17962
imp 17963 89
subst 1460 5 581 2533 6086
* 14800 132
s 17966
= 7214 17967
imp 17968 89
all 17969
imp 17970 89
* 1 17967
+ 17972 7212
= 257 17973
imp 17974 89
all 17975
imp 17976 89
imp 17977 89
imp 17971 17978
imp 17979 89
* 2426 117
s 17981
= 7 17982
imp 17983 89
all 17984
imp 17985 89
* 1 17982
+ 17987 5
= 132 17988
imp 17989 89
all 17990
imp 17991 89
imp 17992 89
imp 17986 17993
imp 17994 89
= 13025 17982
imp 17996 89
all 17997
imp 17998 89
+ 17987 581
= 132 18000
imp 18001 89
all 18002
imp 18003 89
imp 18004 89
imp 17999 18005
imp 18006 89
+ 2426 1
* 2750 132
s 18009
= 18008 18010
imp 18011 89
all 18012
imp 18013 89
* 1 18010
+ 18015 752
= 257 18016
imp 18017 89
all 18018
imp 18019 89
imp 18020 89
imp 18014 18021
imp 18022 89
= 7 18010
imp 18024 89
all 18025
imp 18026 89
+ 18015 5
= 257 18028
imp 18029 89
all 18030
imp 18031 89
imp 18032 89
imp 18027 18033
imp 18034 89
imp 18035 13052
imp 18023 18036
* 2813 257
s 18038
= 174 18039
imp 18040 89
all 18041
imp 18042 89
* 1 18039
+ 18044 17
= 574 18045
imp 18046 89
all 18047
imp 18048 89
imp 18049 89
imp 18043 18050
imp 18051 89
= 7 18039
imp 18053 89
all 18054
imp 18055 89
+ 18044 5
= 574 18057
imp 18058 89
all 18059
imp 18060 89
imp 18061 89
imp 18056 18062
imp 18063 89
imp 18064 109
imp 18052 18065
all 18066
= 174 17715
imp 18068 89
all 18069
imp 18070 89
+ 17720 17
= 581 18072
imp 18073 89
all 18074
imp 18075 89
imp 18076 89
imp 18071 18077
imp 18078 89
imp 17728 109
imp 18079 18080
all 18081
all 18082
= 752 524
imp 18084 89
all 18085
imp 18086 89
imp 18087 89
imp 522 18088
imp 18089 89
= 752 679
imp 18091 89
all 18092
imp 18093 89
imp 18094 89
imp 678 18095
imp 18096 89
imp 18097 109
imp 18090 18098
all 18099
all 18100
all 18101
spec 692 117 2533
spec 18102 17 18103
spec 18083 581 18104
spec 18067 574 18105
spec 18037 1 18106
* 2426 257
s 18108
= 13025 18109
imp 18110 89
all 18111
imp 18112 89
* 1 18109
+ 18114 581
= 574 18115
imp 18116 89
all 18117
imp 18118 89
imp 18119 89
imp 18113 18120
imp 18121 89
= 18008 2426
imp 18123 89
all 18124
imp 18125 89
+ 2750 1
= 18127 2750
imp 18128 89
all 18129
imp 18130 89
* 2750 574
s 18132
= 7 18133
imp 18134 89
all 18135
imp 18136 89
* 1 18133
+ 18138 5
= 581 18139
imp 18140 89
all 18141
imp 18142 89
imp 18143 89
imp 18137 18144
imp 18145 89
imp 18146 18035
imp 18131 18147
spec 17706 581 2533
spec 18148 574 18149
spec 97 1983 2533
mp 18126 18150 18151
mp 18122 18152 2533
mp 18007 18107 18153
= 174 487
imp 18155 89
all 18156
imp 18157 89
* 1 487
+ 18159 17
= 257 18160
imp 18161 89
all 18162
imp 18163 89
imp 18164 89
imp 18158 18165
imp 18166 89
subst 18167 5 581 2533 2533
mp 17995 18154 18168
subst 17980 574 1 18169 2533
subst 17964 581 5 17965 18170
mp 1106 2533 18171
intro 18172
mp 17648 17945 18173
intro 18174
dne 18175
intro 18176
intro 18177
gen 18178
gen 18179
mp 8778 2533 18180
mp 17439 18181 2533
intro 18182
mp 17442 17646 18183
intro 18184
mp 17445 17605 18185
intro 18186
mp 17603 17604 18187
intro 18188
intro 18189
mp 17468 2533 2533
intro 18191
intro 18192
mp 17470 2533 18193
intro 18194
dne 18195
mp 17468 18190 18196
intro 18197
mp 17439 2533 2533
intro 18199
intro 18200
mp 17470 2533 18201
intro 18202
dne 18203
mp 17439 18198 18204
intro 18205
mp 17471 18206 2533
mp 17569 2533 18207
intro 18208
gen 18209
mp 17473 2533 18210
intro 18211
dne 18212
mp 17542 2533 18213
intro 18214
gen 18215
mp 17476 17515 18216
intro 18217
dne 18218
intro 18219
mp 741 2533 2533
intro 18221
intro 18222
mp 840 2533 18223
intro 18224
dne 18225
mp 741 18220 18226
intro 18227
mp 838 2533 2533
intro 18229
intro 18230
mp 840 2533 18231
intro 18232
dne 18233
mp 838 18228 18234
intro 18235
mp 841 2533 2533
intro 18237
intro 18238
mp 843 2533 18239
intro 18240
dne 18241
mp 841 18236 18242
intro 18243
mp 843 2533 16884
intro 18245
dne 18246
mp 237 18244 18247
intro 18248
mp 844 18249 2533
mp 17451 2533 18250
intro 18251
gen 18252
mp 846 2533 18253
intro 18254
dne 18255
mp 8775 2533 18256
intro 18257
gen 18258
mp 849 2533 18259
intro 18260
dne 18261
intro 18262
gen 18263
gen 18264
gen 18265
mp 893 17424 18266
intro 18267
* 361 581
s 18269
= 7 18270
imp 18271 89
all 18272
imp 18273 89
* 1 18270
+ 18275 5
= 752 18276
imp 18277 89
all 18278
imp 18279 89
imp 18280 89
imp 18274 18281
imp 18282 89
imp 18283 89
all 18284
imp 794 89
all 18286
imp 18287 89
= 2416 249
imp 18289 89
all 18290
imp 18291 89
imp 18292 89
imp 247 18293
imp 18294 89
imp 18295 89
all 18296
imp 18297 89
all 18298
spec 398 574 2533
spec 18299 257 18300
spec 18288 5 18301
= 174 18270
imp 18303 89
all 18304
imp 18305 89
+ 18275 17
= 752 18307
imp 18308 89
all 18309
imp 18310 89
imp 18311 89
imp 18306 18312
imp 18313 89
* 623 752
s 18315
= 7 18316
imp 18317 89
all 18318
imp 18319 89
* 1 18316
+ 18321 5
= 785 18322
imp 18323 89
all 18324
imp 18325 89
imp 18326 89
imp 18320 18327
imp 18328 89
* 623 574
s 18330
= 174 18331
imp 18332 89
all 18333
imp 18334 89
* 1 18331
+ 18336 17
= 581 18337
imp 18338 89
all 18339
imp 18340 89
imp 18341 89
imp 18335 18342
imp 18343 89
= 7 18331
imp 18345 89
all 18346
imp 18347 89
+ 18336 5
= 581 18349
imp 18350 89
all 18351
imp 18352 89
imp 18353 89
imp 18348 18354
imp 18355 89
imp 18356 109
imp 18344 18357
* 625 581
s 18359
= 174 18360
imp 18361 89
all 18362
imp 18363 89
* 1 18360
+ 18365 17
= 752 18366
imp 18367 89
all 18368
imp 18369 89
imp 18370 89
imp 18364 18371
imp 18372 89
= 7 18360
imp 18374 89
all 18375
imp 18376 89
+ 18365 5
= 752 18378
imp 18379 89
all 18380
imp 18381 89
imp 18382 89
imp 18377 18383
imp 18384 89
imp 18385 109
imp 18373 18386
all 18387
* 361 752
s 18389
= 174 18390
imp 18391 89
all 18392
imp 18393 89
* 1 18390
+ 18395 17
= 785 18396
imp 18397 89
all 18398
imp 18399 89
imp 18400 89
imp 18394 18401
imp 18402 89
= 7 18390
imp 18404 89
all 18405
imp 18406 89
+ 18395 5
= 785 18408
imp 18409 89
all 18410
imp 18411 89
imp 18412 89
imp 18407 18413
imp 18414 89
imp 18415 109
imp 18403 18416
all 18417
all 18418
= 2416 524
imp 18420 89
all 18421
imp 18422 89
imp 18423 89
imp 522 18424
imp 18425 89
= 2416 679
imp 18427 89
all 18428
imp 18429 89
imp 18430 89
imp 678 18431
imp 18432 89
imp 18433 109
imp 18426 18434
all 18435
all 18436
all 18437
spec 692 257 2533
spec 18438 132 18439
spec 18419 17 18440
spec 18388 1 18441
spec 18358 5 18442
imp 18329 18356
imp 10810 18444
imp 745 17795
all 18446
spec 18447 17 2533
spec 18445 1 18448
mp 10492 18449 2533
mp 18283 18450 2533
mp 16606 18443 18451
mp 16772 18452 2533
subst 18329 1 5 18453 2533
mp 18314 2533 18454
intro 18455
gen 18456
mp 18285 18302 18457
intro 18458
dne 18459
intro 18460
intro 18461
intro 18462
gen 18463
gen 18464
gen 18465
gen 18466
gen 18467
gen 18468
gen 18469
mp 819 18268 18470
intro 18471
imp 426 346
imp 307 18473
all 18474
= 12202 5
imp 18476 89
all 18477
imp 18478 89
imp 18479 89
imp 18475 18480
imp 18481 89
imp 18482 89
imp 307 18483
imp 18484 89
imp 18485 89
all 18486
+ 574 117
+ 18488 1
= 18489 5
imp 18490 89
all 18491
imp 18492 89
imp 18493 89
imp 349 18494
imp 18495 89
imp 18496 89
imp 307 18497
imp 18498 89
imp 18499 89
all 18500
imp 18501 89
spec 359 118 2533
spec 18502 5 18503
imp 794 256
imp 990 18505
all 18506
all 18507
imp 18508 89
imp 1073 18509
imp 18510 89
imp 18511 89
all 18512
imp 18513 89
imp 18514 89
all 18515
imp 18516 89
imp 761 712
imp 745 18518
all 18519
all 18520
imp 18521 89
all 18522
= 8 257
imp 18524 89
all 18525
imp 18526 89
imp 18527 346
imp 307 18528
all 18529
imp 794 712
imp 990 18531
all 18532
all 18533
imp 18534 89
all 18535
imp 18536 89
imp 12927 18537
imp 18530 18538
imp 307 18539
= 11810 5
imp 18541 89
all 18542
imp 18543 89
imp 17794 712
imp 573 18545
all 18546
all 18547
imp 18548 89
all 18549
imp 18550 89
imp 18544 18551
imp 349 18552
imp 307 18553
all 18554
= 2741 583
imp 18556 89
all 18557
imp 18558 89
imp 18559 89
imp 580 18560
imp 18561 89
imp 18562 712
imp 573 18563
all 18564
all 18565
imp 18566 89
all 18567
imp 18568 89
imp 16651 18569
imp 349 18570
imp 307 18571
all 18572
all 18573
spec 725 132 2533
spec 18574 117 18575
spec 18555 17 18576
spec 18540 1 18577
mp 307 18578 2533
mp 18475 18579 2533
= 2705 12201
imp 18581 89
all 18582
imp 18583 89
= 11567 18488
imp 18585 89
all 18586
imp 18587 89
imp 18493 12927
imp 18588 18589
= 11810 17
imp 18591 89
all 18592
imp 18593 89
imp 113 18544
imp 18594 18595
all 18596
spec 130 132 2533
spec 18597 7910 18598
spec 18590 1 18599
= 7910 7910
spec 18582 5 2533
refl 7910
law 18603
mp 18601 18602 18604
intro 18605
mp 18584 18600 18606
mp 18479 18607 2533
mp 12190 18580 18608
= 2454 1177
imp 18610 89
all 18611
imp 18612 89
+ 1182 257
= 17 18614
imp 18615 89
all 18616
imp 18617 89
imp 18618 89
imp 18613 18619
imp 18620 89
imp 17794 256
imp 1172 18622
all 18623
all 18624
imp 18625 89
imp 18621 18626
imp 18627 89
imp 18628 89
all 18629
imp 18630 89
imp 18631 89
all 18632
imp 18633 89
s 17047
= 624 18635
imp 18636 89
all 18637
imp 18638 89
* 1 18635
+ 18640 132
= 5 18641
imp 18642 89
all 18643
imp 18644 89
imp 18645 89
imp 18639 18646
imp 18647 89
= 132 17457
imp 18649 89
all 18650
imp 18651 89
imp 18652 89
imp 17455 18653
imp 18654 89
= 117 17457
imp 18656 89
all 18657
imp 18658 89
imp 18659 89
imp 17455 18660
imp 18661 89
imp 18655 18662
imp 990 18663
all 18664
all 18665
imp 18666 89
imp 18648 18667
imp 18668 89
imp 18669 89
all 18670
imp 18527 478
imp 307 18672
all 18673
imp 12931 559
imp 307 18675
all 18676
* 851 132
s 18678
= 174 18679
imp 18680 89
all 18681
imp 18682 89
* 1 18679
+ 18684 17
= 5 18685
imp 18686 89
all 18687
imp 18688 89
imp 18689 89
imp 18683 18690
imp 18691 89
= 257 583
imp 18693 89
all 18694
imp 18695 89
imp 18696 89
imp 580 18697
imp 18698 89
imp 18699 597
imp 1172 18700
all 18701
all 18702
imp 18703 89
imp 18692 18704
imp 18705 89
imp 18706 89
all 18707
imp 18708 89
imp 342 18709
imp 18677 18710
imp 555 18711
imp 342 430
imp 307 18713
all 18714
= 5 16765
imp 18716 89
all 18717
imp 18718 89
imp 18719 89
imp 16764 18720
imp 18721 89
= 574 754
imp 18723 89
all 18724
imp 18725 89
imp 18726 89
imp 751 18727
imp 18728 89
= 117 754
imp 18730 89
all 18731
imp 18732 89
imp 18733 89
imp 751 18734
imp 18735 89
imp 18729 18736
imp 573 18737
all 18738
all 18739
imp 18740 89
imp 18722 18741
imp 18742 89
imp 18743 89
all 18744
imp 18745 89
imp 426 18746
imp 18715 18747
imp 422 18748
all 18749
spec 613 1 2533
spec 612 5 18751
spec 18750 117 18752
spec 18712 17 18753
mp 303 18754 2533
mp 18674 18755 2533
= 18489 17
imp 18757 89
all 18758
imp 18759 89
= 118 18488
imp 18761 89
all 18762
imp 18763 89
+ 581 132
= 133 18765
imp 18766 89
all 18767
imp 18768 89
+ 18765 1
= 18770 5
imp 18771 89
all 18772
imp 18773 89
imp 18774 697
imp 18769 18775
spec 16384 12201 16385
spec 18776 5 18777
= 12083 12201
spec 18762 257 2533
spec 7420 257 7421
mp 18779 18780 18781
intro 18782
mp 18764 18778 18783
mp 18760 18784 2533
mp 122 18756 18785
imp 17817 256
imp 3126 18787
all 18788
all 18789
imp 18790 89
imp 7464 18791
imp 18792 89
imp 18793 89
all 18794
imp 18795 89
imp 18796 89
all 18797
imp 18798 89
spec 18797 1 2533
imp 794 18662
imp 990 18801
all 18802
all 18803
imp 18804 89
imp 18648 18805
imp 18806 89
spec 18629 17 2533
mp 18648 2533 2533
= 257 17721
imp 18810 89
all 18811
imp 18812 89
imp 18813 89
imp 17719 18814
imp 18815 89
= 132 17721
imp 18817 89
all 18818
imp 18819 89
imp 18820 89
imp 17719 18821
imp 18822 89
imp 18816 18823
imp 10859 18824
= 257 754
imp 18826 89
all 18827
imp 18828 89
imp 18829 89
imp 751 18830
imp 18831 89
imp 18729 18832
imp 3126 18833
all 18834
spec 18835 5 2533
spec 18825 1 18836
mp 990 18837 2533
* 361 785
s 18839
= 7 18840
imp 18841 89
all 18842
imp 18843 89
* 1 18840
+ 18845 5
= 2416 18846
imp 18847 89
all 18848
imp 18849 89
imp 18850 89
imp 18844 18851
imp 18852 89
imp 18853 18816
imp 10859 18854
imp 17817 18729
imp 3126 18856
all 18857
spec 18858 5 2533
spec 18855 1 18859
mp 990 18860 2533
mp 794 18861 2533
mp 18655 18838 18862
intro 18863
intro 18864
gen 18865
gen 18866
mp 18804 18809 18867
intro 18868
mp 18807 18808 18869
intro 18870
mp 18631 18800 18871
intro 18872
intro 18873
mp 18666 2533 2533
intro 18875
intro 18876
mp 18668 2533 18877
intro 18878
dne 18879
mp 18666 18874 18880
intro 18881
intro 18809
intro 18883
mp 18668 2533 18884
intro 18885
dne 18886
mp 18648 18882 18887
intro 18888
mp 18669 18889 2533
mp 18799 2533 18890
intro 18891
gen 18892
mp 18671 18786 18893
intro 18894
dne 18895
mp 18634 2533 18896
intro 18897
gen 18898
mp 18523 18609 18899
intro 18900
dne 18901
intro 18902
mp 18479 2533 2533
intro 18904
intro 18905
mp 18481 2533 18906
intro 18907
dne 18908
mp 18479 18903 18909
intro 18910
mp 18475 2533 2533
intro 18912
intro 18913
mp 18481 2533 18914
intro 18915
dne 18916
mp 18475 18911 18917
intro 18918
mp 18482 2533 2533
intro 18920
intro 18921
mp 18484 2533 18922
intro 18923
dne 18924
mp 18482 18919 18925
intro 18926
mp 307 2533 2533
intro 18928
intro 18929
mp 18484 2533 18930
intro 18931
dne 18932
mp 307 18927 18933
intro 18934
mp 18485 18935 2533
mp 18517 2533 18936
intro 18937
gen 18938
mp 18487 18504 18939
intro 18940
dne 18941
gen 18942
gen 18943
gen 18944
gen 18945
mp 778 18472 18946
intro 18947
imp 761 18662
imp 10216 18949
all 18950
all 18951
imp 18952 89
all 18953
imp 18954 89
imp 342 18955
all 18956
spec 18956 5 2533
mp 14577 18958 14656
intro 18959
= 174 623
imp 18961 89
all 18962
imp 18963 89
imp 18964 18949
all 18965
all 18966
imp 18967 89
all 18968
imp 18969 89
imp 485 18970
imp 18956 18971
all 18972
imp 241 713
all 18974
all 18975
imp 18976 89
all 18977
imp 18978 89
imp 9077 18979
ind 18956
= 0 249
imp 18982 89
all 18983
imp 18984 89
imp 18985 89
imp 247 18986
imp 18987 89
imp 17464 18988
imp 241 18989
all 18990
all 18991
spec 18977 0 2533
= 727 0
imp 18994 89
all 18995
imp 18996 89
imp 102 9837
imp 18997 18998
spec 11982 0 11983
spec 18999 5 19000
mp 241 19001 2533
mp 9077 19002 9079
mp 12060 12061 19003
intro 19004
dne 19005
intro 19006
intro 19007
gen 19008
gen 19009
mp 18992 18993 19010
intro 19011
intro 19012
mp 18980 18981 19013
mp 342 2533 2533
imp 794 597
imp 9099 19016
all 19017
all 19018
imp 19019 89
all 19020
imp 19021 89
imp 17728 89
all 19023
imp 761 89
all 19025
imp 19026 89
= 785 249
imp 19028 89
all 19029
imp 19030 89
imp 19031 89
imp 247 19032
imp 19033 89
imp 19034 89
all 19035
imp 19036 89
all 19037
spec 398 257 2533
spec 19038 132 19039
spec 19027 5 19040
imp 17794 18736
imp 855 19042
all 19043
all 19044
imp 19045 89
all 19046
imp 19047 89
* 623 257
s 19049
= 174 19050
imp 19051 89
all 19052
imp 19053 89
* 1 19050
+ 19055 17
= 5 19056
imp 19057 89
all 19058
imp 19059 89
imp 19060 89
imp 19054 19061
imp 19062 89
imp 18832 18736
imp 745 19064
all 19065
all 19066
imp 19067 89
imp 19063 19068
imp 19069 89
imp 19070 89
all 19071
= 59 574
imp 19073 89
all 19074
imp 19075 89
imp 18527 19076
imp 307 19077
all 19078
* 625 574
s 19080
= 174 19081
imp 19082 89
all 19083
imp 19084 89
* 1 19081
+ 19086 17
= 5 19087
imp 19088 89
all 19089
imp 19090 89
imp 19091 89
imp 19085 19092
imp 19093 89
= 574 787
imp 19095 89
all 19096
imp 19097 89
imp 19098 89
imp 784 19099
imp 19100 89
= 117 787
imp 19102 89
all 19103
imp 19104 89
imp 19105 89
imp 784 19106
imp 19107 89
imp 19101 19108
imp 990 19109
all 19110
all 19111
imp 19112 89
imp 19094 19113
imp 19114 89
imp 19115 89
all 19116
imp 19117 89
imp 18527 19118
imp 19079 19119
imp 1228 19120
= 59 581
imp 19122 89
all 19123
imp 19124 89
imp 342 19125
imp 307 19126
all 19127
= 5 18307
imp 19129 89
all 19130
imp 19131 89
imp 19132 89
imp 18306 19133
imp 19134 89
= 581 17787
imp 19136 89
all 19137
imp 19138 89
imp 19139 89
imp 17785 19140
imp 19141 89
= 117 17787
imp 19143 89
all 19144
imp 19145 89
imp 19146 89
imp 17785 19147
imp 19148 89
imp 19142 19149
imp 573 19150
all 19151
all 19152
imp 19153 89
imp 19135 19154
imp 19155 89
imp 19156 89
all 19157
imp 19158 89
imp 12931 19159
imp 19128 19160
imp 10567 19161
all 19162
= 752 583
imp 19164 89
all 19165
imp 19166 89
imp 19167 89
imp 580 19168
imp 19169 89
imp 19170 597
imp 573 19171
all 19172
all 19173
imp 19174 89
imp 569 19175
imp 19176 89
imp 19177 89
all 19178
imp 19179 89
imp 342 19180
imp 562 19181
imp 555 19182
all 19183
all 19184
spec 613 5 2533
spec 19185 117 19186
spec 19163 17 19187
spec 19121 1 19188
mp 422 19189 2533
= 8 581
imp 19191 89
all 19192
imp 19193 89
imp 19194 19076
imp 307 19195
spec 19196 1 2533
mp 307 19197 2533
= 133 574
imp 19199 89
all 19200
imp 19201 89
= 25 257
imp 19203 89
all 19204
imp 19205 89
imp 12190 113
imp 19206 19207
spec 130 1 2533
spec 129 117 19209
spec 19208 257 19210
mp 426 19211 2533
mp 19202 19212 2533
mp 12931 19198 19213
intro 19214
intro 19215
gen 19216
mp 433 19190 19217
= 11810 132
imp 19219 89
all 19220
imp 19221 89
imp 16651 113
imp 17934 19223
spec 129 574 19209
spec 19224 117 19225
* 623 581
s 19227
= 7 19228
imp 19229 89
all 19230
imp 19231 89
* 1 19228
+ 19233 5
= 752 19234
imp 19235 89
all 19236
imp 19237 89
imp 19238 89
imp 19232 19239
imp 19240 89
= 8 752
imp 19242 89
all 19243
imp 19244 89
imp 19241 19245
= 8 785
imp 19247 89
all 19248
imp 19249 89
imp 794 19250
all 19251
= 8 2416
imp 19253 89
all 19254
imp 19255 89
imp 18295 19256
all 19257
all 19258
spec 618 574 2533
spec 19259 257 19260
spec 19252 17 19261
spec 19246 1 19262
mp 17728 19263 2533
mp 19194 19226 19264
mp 19222 19265 2533
mp 426 19218 19266
imp 17817 19108
imp 1987 19268
all 19269
all 19270
imp 19271 89
all 19272
imp 19273 89
spec 19272 1 2533
imp 3968 89
= 727 581
imp 19277 89
all 19278
imp 19279 89
= 574 18408
imp 19281 89
all 19282
imp 19283 89
imp 19284 89
imp 18407 19285
imp 19286 89
= 132 18408
imp 19288 89
all 19289
imp 19290 89
imp 19291 89
imp 18407 19292
imp 19293 89
imp 19287 19294
imp 19280 19295
= 257 17787
imp 19297 89
all 19298
imp 19299 89
imp 19300 89
imp 17785 19301
imp 19302 89
imp 19142 19303
imp 1172 19304
all 19305
spec 19306 5 2533
spec 19296 1 19307
mp 745 19308 2533
* 361 2416
s 19310
= 7 19311
imp 19312 89
all 19313
imp 19314 89
* 1 19311
+ 19316 5
= 2741 19317
imp 19318 89
all 19319
imp 19320 89
imp 19321 89
imp 19315 19322
imp 19323 89
imp 19324 19287
imp 19280 19325
imp 17841 19142
imp 1172 19327
all 19328
spec 19329 5 2533
spec 19326 1 19330
mp 745 19331 2533
mp 17794 19332 2533
mp 18832 19309 19333
intro 19334
= 25 574
imp 19336 89
all 19337
imp 19338 89
spec 17936 257 17937
spec 14358 257 14359
mp 855 19341 2533
mp 19339 19340 19342
mp 19276 19343 2533
mp 745 19335 19344
mp 18736 2533 19345
intro 19346
* 6 752
s 19348
= 174 19349
imp 19350 89
all 19351
imp 19352 89
* 1 19349
+ 19354 17
= 132 19355
imp 19356 89
all 19357
imp 19358 89
imp 19359 89
imp 19353 19360
imp 19361 89
subst 1460 5 257 2533 6086
* 851 785
s 19364
= 7 19365
imp 19366 89
all 19367
imp 19368 89
* 1 19365
+ 19370 5
= 2416 19371
imp 19372 89
all 19373
imp 19374 89
imp 19375 89
imp 19369 19376
imp 19377 89
* 1983 752
s 19379
= 7 19380
imp 19381 89
all 19382
imp 19383 89
* 1 19380
+ 19385 5
= 132 19386
imp 19387 89
all 19388
imp 19389 89
imp 19390 89
imp 19384 19391
imp 19392 89
= 624 19365
imp 19394 89
all 19395
imp 19396 89
+ 19370 132
= 2416 19398
imp 19399 89
all 19400
imp 19401 89
imp 19402 89
imp 19397 19403
imp 19404 89
* 1983 2416
s 19406
= 2454 19407
imp 19408 89
all 19409
imp 19410 89
* 1 19407
+ 19412 257
= 2741 19413
imp 19414 89
all 19415
imp 19416 89
imp 19417 89
imp 19411 19418
imp 19419 89
= 7 19407
imp 19421 89
all 19422
imp 19423 89
+ 19412 5
= 2741 19425
imp 19426 89
all 19427
imp 19428 89
imp 19429 89
imp 19424 19430
imp 19431 89
imp 19432 2588
imp 19420 19433
* 2426 2741
s 19435
= 174 19436
imp 19437 89
all 19438
imp 19439 89
* 1 19436
+ 19441 17
= 2805 19442
imp 19443 89
all 19444
imp 19445 89
imp 19446 89
imp 19440 19447
imp 19448 89
= 7 19436
imp 19450 89
all 19451
imp 19452 89
+ 19441 5
= 2805 19454
imp 19455 89
all 19456
imp 19457 89
imp 19458 89
imp 19453 19459
imp 19460 89
imp 19461 109
imp 19449 19462
all 19463
* 361 2805
s 19465
= 174 19466
imp 19467 89
all 19468
imp 19469 89
* 1 19466
+ 19471 17
= 7673 19472
imp 19473 89
all 19474
imp 19475 89
imp 19476 89
imp 19470 19477
imp 19478 89
= 7 19466
imp 19480 89
all 19481
imp 19482 89
+ 19471 5
= 7673 19484
imp 19485 89
all 19486
imp 19487 89
imp 19488 89
imp 19483 19489
imp 19490 89
imp 19491 109
imp 19479 19492
all 19493
all 19494
= 7746 524
imp 19496 89
all 19497
imp 19498 89
imp 19499 89
imp 522 19500
imp 19501 89
= 7746 679
imp 19503 89
all 19504
imp 19505 89
imp 19506 89
imp 678 19507
imp 19508 89
imp 19509 109
imp 19502 19510
all 19511
all 19512
all 19513
spec 692 785 2533
spec 19514 752 19515
spec 19495 257 19516
spec 19464 117 19517
spec 19434 1 19518
mp 19405 19519 2533
mp 19378 19520 2533
subst 19393 117 1 19521 2533
intro 19522
* 6 2416
s 19524
= 174 19525
imp 19526 89
all 19527
imp 19528 89
* 1 19525
+ 19530 17
= 2741 19531
imp 19532 89
all 19533
imp 19534 89
imp 19535 89
imp 19529 19536
imp 19537 89
refl 257
law 19539
subst 2968 257 5 19363 19540
subst 19538 5 257 19541 2533
mp 19378 19523 19542
subst 19362 257 5 19363 19543
mp 18736 2533 19544
intro 19545
mp 19276 19347 19546
intro 19547
dne 19548
intro 19549
intro 19550
gen 19551
gen 19552
mp 19045 19275 19553
intro 19554
intro 19555
mp 19067 2533 2533
intro 19557
intro 19558
mp 19069 2533 19559
intro 19560
dne 19561
mp 19067 19556 19562
intro 19563
mp 19063 2533 2533
intro 19565
intro 19566
mp 19069 2533 19567
intro 19568
dne 19569
mp 19063 19564 19570
intro 19571
mp 19070 19572 2533
mp 19274 2533 19573
intro 19574
gen 19575
mp 19072 19267 19576
intro 19577
dne 19578
mp 19048 2533 19579
intro 19580
gen 19581
mp 19024 19041 19582
intro 19583
dne 19584
mp 19022 2533 19585
intro 19586
gen 19587
mp 18954 19015 19588
intro 19589
dne 19590
intro 19591
imp 191 113
imp 12115 19593
spec 129 198 19209
spec 19594 17 19595
spec 107 1 2533
mp 107 19596 19597
mp 485 19598 2533
mp 342 19592 19599
intro 19600
intro 19601
gen 19602
mp 18973 19014 19603
mp 18957 18960 19604
intro 19605
intro 19606
intro 19607
gen 19608
gen 19609
gen 19610
gen 19611
mp 726 18948 19612
intro 19613
+ 532 5
= 19615 257
imp 19616 89
all 19617
imp 19618 89
imp 19619 89
imp 678 19620
imp 19621 89
+ 532 17
= 19623 257
imp 19624 89
all 19625
imp 19626 89
imp 19627 89
imp 522 19628
imp 19629 89
= 727 19050
imp 19631 89
all 19632
imp 19633 89
* 19050 1
+ 19635 117
= 19636 574
imp 19637 89
all 19638
imp 19639 89
imp 19640 89
imp 19634 19641
imp 19642 89
= 7 19050
imp 19644 89
all 19645
imp 19646 89
+ 19635 5
= 19648 574
imp 19649 89
all 19650
imp 19651 89
imp 19652 89
imp 19647 19653
imp 19654 89
imp 19655 1602
imp 19643 19656
* 19081 1
+ 19658 17
= 19659 581
imp 19660 89
all 19661
imp 19662 89
imp 19663 89
imp 19085 19664
imp 19665 89
= 7 19081
imp 19667 89
all 19668
imp 19669 89
+ 19658 5
= 19671 581
imp 19672 89
all 19673
imp 19674 89
imp 19675 89
imp 19670 19676
imp 19677 89
imp 19678 109
imp 19666 19679
all 19680
= 649 752
imp 19682 89
all 19683
imp 19684 89
imp 19685 89
imp 648 19686
imp 19687 89
= 367 752
imp 19689 89
all 19690
imp 19691 89
imp 19692 89
imp 365 19693
imp 19694 89
imp 19695 109
imp 19688 19696
all 19697
all 19698
spec 668 132 2533
spec 19699 242 19700
spec 19681 5 19701
spec 19657 1 19702
+ 19055 5
= 574 19704
imp 19705 89
all 19706
imp 19707 89
imp 19708 89
imp 19647 19709
imp 19710 89
imp 19711 19655
* 576 1
+ 19713 5
= 19714 581
imp 19715 89
all 19716
imp 19717 89
imp 19718 89
imp 580 19719
imp 19720 89
imp 590 19721
all 19722
= 752 249
imp 19724 89
all 19725
imp 19726 89
imp 19727 89
imp 247 19728
imp 19729 89
= 381 752
imp 19731 89
all 19732
imp 19733 89
imp 19734 89
imp 247 19735
imp 19736 89
imp 19730 19737
all 19738
all 19739
spec 673 132 2533
spec 19740 117 19741
spec 19723 17 19742
spec 19712 5 19743
mp 531 19744 2533
mp 19630 19703 19745
spec 19712 1 19743
mp 686 19747 2533
mp 19622 19746 19748
intro 19749
intro 19750
gen 19751
gen 19752
gen 19753
gen 19754
gen 19755
mp 693 19614 19756
intro 19757
mp 247 2533 2533
intro 19759
intro 19760
mp 255 2533 19761
intro 19762
dne 19763
mp 247 2533 19764
mp 253 2533 2533
intro 19766
intro 19767
mp 255 2533 19768
intro 19769
dne 19770
spec 19625 1 2533
* 490 5
+ 19773 17
= 19774 1
subst 2941 132 249 2533 5665
= 19774 42
= 532 523
spec 66 243 2533
spec 19778 1 19779
refl 381
law 19781
subst 19777 380 248 19780 19782
subst 19775 249 132 19776 19783
mp 382 19772 19784
intro 19785
mp 19627 2533 19786
intro 19787
gen 19788
mp 252 19771 19789
intro 19790
dne 19791
mp 385 19765 19792
intro 19793
intro 19794
gen 19795
gen 19796
gen 19797
gen 19798
mp 674 19758 19799
intro 19800
imp 635 89
all 19802
+ 630 17
= 631 19804
= 4054 7419
= 132 117
imp 19806 19807
spec 4063 17 4064
spec 19808 630 19809
+ 2591 132
= 19811 1
= 574 1
* 625 1
+ 19814 117
+ 2591 117
= 19815 19816
= 727 625
imp 19818 89
all 19819
imp 19820 89
= 624 851
imp 19822 89
all 19823
imp 19824 89
+ 1010 117
= 19826 574
+ 19814 132
= 19828 574
imp 19829 209
imp 19827 19830
imp 19825 19831
= 2454 1983
imp 19833 89
all 19834
imp 19835 89
+ 1176 132
= 19837 581
* 851 1
+ 19839 257
= 19840 581
imp 19841 209
imp 19838 19842
imp 19836 19843
all 19844
= 2749 2426
imp 19846 89
all 19847
imp 19848 89
+ 3130 257
= 19850 752
* 1983 1
+ 19852 17
= 19853 752
imp 19854 209
imp 19851 19855
imp 19849 19856
all 19857
all 19858
= 624 2750
imp 19860 89
all 19861
imp 19862 89
+ 2427 117
= 19864 785
* 2426 1
+ 19866 17
= 19867 785
imp 19868 209
imp 19865 19869
imp 19863 19870
all 19871
all 19872
all 19873
all 12981
spec 643 257 2533
spec 19875 132 19876
spec 19874 17 19877
spec 19859 117 19878
spec 19845 1 19879
spec 19832 5 19880
mp 19821 19881 2533
mp 635 19882 2533
mp 632 19883 2533
mp 113 11950 19884
= 2454 851
imp 19886 89
all 19887
imp 19888 89
= 19811 574
= 19815 574
imp 19891 342
imp 19890 19892
imp 19889 19893
= 2749 1983
imp 19895 89
all 19896
imp 19897 89
+ 1176 257
= 19899 581
+ 19839 132
= 19901 581
imp 19902 209
imp 19900 19903
imp 19898 19904
all 19905
= 13025 2426
imp 19907 89
all 19908
imp 19909 89
+ 3130 574
= 19911 752
imp 19912 19855
imp 19910 19913
all 19914
all 19915
spec 19874 117 19877
spec 19916 17 19917
spec 19906 5 19918
spec 19894 1 19919
mp 629 19920 2533
mp 632 19921 2533
mp 635 19922 2533
mp 209 19885 19923
subst 1460 5 1 19924 6086
subst 1480 1 5 19925 6022
refl 19804
law 19927
subst 19817 5 1 19926 19928
= 1 19826
refl 634
law 19931
subst 19930 634 257 2533 19932
subst 19813 634 19804 19929 19933
subst 19812 257 19804 19934 2533
mp 19805 19810 19935
mp 10802 2533 19936
intro 19937
gen 19938
mp 19803 2533 19939
intro 19940
dne 19941
mp 37 2533 19942
intro 19943
gen 19944
mp 652 2533 19945
intro 19946
dne 19947
intro 19948
mp 660 2533 2533
intro 19950
intro 19951
mp 662 2533 19952
intro 19953
dne 19954
mp 660 19949 19955
intro 19956
mp 365 2533 2533
intro 19958
intro 19959
mp 662 2533 19960
intro 19961
dne 19962
mp 365 19957 19963
intro 19964
mp 663 19965 2533
intro 19966
mp 653 2533 2533
intro 19968
intro 19969
mp 655 2533 19970
intro 19971
dne 19972
mp 653 19967 19973
intro 19974
intro 13969
intro 19976
mp 655 2533 19977
intro 19978
dne 19979
mp 648 19975 19980
intro 19981
mp 656 19982 2533
intro 19983
intro 19984
gen 19985
gen 19986
gen 19987
gen 19988
mp 669 19801 19989
intro 19990
s 19811
+ 19992 1
= 19993 19811
imp 19994 89
all 19995
imp 19996 89
spec 186 631 2533
+ 19826 1
= 19999 19811
imp 20000 89
all 20001
imp 20002 89
= 19993 19826
imp 20004 89
all 20005
imp 20006 89
+ 16810 257
s 20008
+ 20009 1
+ 17302 132
= 20010 20011
imp 20012 89
all 20013
imp 20014 89
+ 20011 1
= 20016 5
imp 20017 89
all 20018
imp 20019 89
= 20010 5
imp 20021 89
all 20022
imp 20023 89
imp 20020 20024
imp 20015 20025
* 1983 132
+ 20027 574
s 20028
+ 20029 1
= 20030 17
imp 20031 89
all 20032
imp 20033 89
= 20030 5
imp 20035 89
all 20036
imp 20037 89
imp 113 20038
imp 20034 20039
all 20040
s 631
spec 130 20042 2533
spec 20041 634 20043
spec 20026 631 20044
+ 2591 625
+ 20046 1
= 20047 19826
imp 20048 89
all 20049
imp 20050 89
= 19993 20046
imp 20052 89
all 20053
imp 20054 89
+ 16810 851
= 20010 20056
imp 20057 89
all 20058
imp 20059 89
+ 20056 1
= 20061 5
imp 20062 89
all 20063
imp 20064 89
imp 20065 20024
imp 20060 20066
+ 630 623
spec 20041 20068 20043
spec 20067 634 20069
+ 2591 623
+ 20071 1
= 20072 20046
imp 20073 89
all 20074
imp 20075 89
= 19993 20071
imp 20077 89
all 20078
imp 20079 89
+ 16810 625
= 20010 20081
imp 20082 89
all 20083
imp 20084 89
+ 20081 1
= 20086 5
imp 20087 89
all 20088
imp 20089 89
imp 20090 20024
imp 20085 20091
+ 630 361
spec 20041 20093 20043
spec 20092 20068 20094
= 20042 20093
= 19992 1
imp 20097 20024
spec 115 20042 2533
spec 20098 20093 20099
= 1 20071
addS 630 117
law 20102
refl 20093
law 20104
subst 20101 20093 20042 20103 20105
mp 20096 20100 20106
mp 20080 20095 20107
+ 2591 1
= 20109 2591
imp 20110 89
all 20111
imp 20112 89
+ 16810 1
= 20114 16810
imp 20115 89
all 20116
imp 20117 89
+ 16810 5
= 20086 20119
imp 20120 89
all 20121
imp 20122 89
imp 13109 20123
imp 20118 20124
+ 20027 1
= 20126 20027
imp 20127 89
all 20128
imp 20129 89
+ 20027 17
+ 20131 1
+ 20027 5
= 20132 20133
imp 20134 89
all 20135
imp 20136 89
imp 113 20137
imp 20130 20138
all 20139
+ 18108 1
= 20141 117
imp 20142 89
all 20143
imp 20144 89
+ 18108 17
+ 20146 1
= 20147 140
imp 20148 89
all 20149
imp 20150 89
imp 113 20151
imp 20145 20152
all 20153
all 20154
spec 149 630 2533
spec 20155 630 20156
spec 20140 361 20157
spec 20125 623 20158
spec 97 630 2533
mp 20113 20159 20160
mp 629 20161 2533
mp 20076 20108 20162
mp 20055 20070 20163
+ 1010 1
= 20165 19826
imp 20166 89
all 20167
imp 20168 89
= 20047 1010
imp 20170 89
all 20171
imp 20172 89
= 20061 17302
imp 20174 89
all 20175
imp 20176 89
= 17303 5
imp 20178 89
all 20179
imp 20180 89
imp 20181 20065
imp 20177 20182
+ 20027 1983
+ 20184 1
= 20185 17
imp 20186 89
all 20187
imp 20188 89
= 20185 5
imp 20190 89
all 20191
imp 20192 89
imp 113 20193
imp 20189 20194
all 20195
spec 130 20068 2533
spec 20196 633 20197
spec 20183 634 20198
* 625 173
+ 20200 1
= 20201 1010
imp 20202 89
all 20203
imp 20204 89
= 20047 20200
imp 20206 89
all 20207
imp 20208 89
* 851 361
= 20061 20210
imp 20211 89
all 20212
imp 20213 89
+ 20210 1
= 20215 5
imp 20216 89
all 20217
imp 20218 89
imp 20219 20065
imp 20214 20220
* 623 6
spec 20196 20222 20197
spec 20221 633 20223
= 20068 20222
= 20046 1
imp 20226 20065
spec 115 20068 2533
spec 20227 20222 20228
= 1 20200
mulS 623 5
law 20231
refl 20222
law 20233
subst 20230 20222 20068 20232 20234
mp 20225 20229 20235
mp 20209 20224 20236
= 20215 1176
imp 20238 89
all 20239
imp 20240 89
imp 9837 20241
imp 16809 20242
= 13025 1983
imp 20244 89
all 20245
imp 20246 89
= 17312 3130
imp 20248 89
all 20249
imp 20250 89
imp 113 20251
imp 20247 20252
all 20253
= 18008 117
imp 20255 89
all 20256
imp 20257 89
* 2426 17
+ 20259 1
= 20260 153
imp 20261 89
all 20262
imp 20263 89
imp 113 20264
imp 20258 20265
all 20266
all 20267
spec 162 623 2533
spec 20268 623 20269
spec 20254 6 20270
spec 20243 1 20271
mp 16805 20272 16843
mp 191 20273 2533
mp 20205 20237 20274
mp 20173 20199 20275
= 634 634
spec 20167 17 2533
mp 20277 20278 19932
intro 20279
mp 20169 20276 20280
mp 20051 20164 20281
mp 20007 20045 20282
= 634 631
= 19826 1
imp 20285 20020
spec 115 634 2533
spec 20286 631 20287
= 1 19811
refl 631
law 20290
subst 20289 631 257 2533 20291
subst 20285 257 631 20292 2533
mp 20284 20288 20293
mp 20003 20283 20294
mp 19997 19998 20295
intro 20296
mp 191 20297 9867
intro 20298
dne 20299
intro 20300
intro 20301
intro 20302
gen 20303
gen 20304
gen 20305
gen 20306
gen 20307
gen 20308
mp 644 19991 20309
intro 20310
imp 1480 89
spec 215 1 2533
spec 214 5 20313
mp 209 20314 13539
imp 1602 126
spec 115 5 2533
spec 20316 1 20317
subst 1480 1 5 2533 6022
mp 109 20318 20319
mp 113 2533 20320
intro 20321
mp 20312 20315 20322
intro 20323
gen 20324
gen 20325
mp 622 20311 20326
intro 20327
+ 5 248
= 20329 132
spec 19204 248 2533
* 5 490
+ 17 20332
= 20333 1
spec 2620 248 2621
subst 20334 249 132 19776 20335
mp 20330 20331 20336
intro 20337
mp 19206 2533 20338
intro 20339
gen 20340
mp 252 19771 20341
intro 20342
dne 20343
intro 20344
gen 20345
gen 20346
gen 20347
gen 20348
mp 619 20328 20349
intro 20350
s 13005
* 20352 1
* 19050 17
s 20354
= 20353 20355
imp 20356 89
all 20357
imp 20358 89
imp 1413 20359
all 20360
imp 20361 89
all 20362
imp 209 430
imp 307 20364
all 20365
* 6 574
s 20367
* 20368 1
* 17715 17
s 20370
= 20369 20371
imp 20372 89
all 20373
imp 20374 89
imp 485 20375
all 20376
imp 20377 89
all 20378
imp 20379 89
imp 20366 20380
imp 422 20381
spec 504 17 2533
spec 20382 5 20383
mp 555 20384 2533
mp 562 20385 2533
+ 19055 117
= 5 20387
imp 20388 89
all 20389
imp 20390 89
imp 20391 89
imp 19634 20392
imp 20393 89
imp 761 18736
imp 745 20395
all 20396
all 20397
imp 20398 89
imp 20394 20399
imp 20400 89
imp 20401 89
all 20402
imp 20403 89
s 19773
* 489 257
+ 20406 17
* 20405 20407
+ 257 20408
= 20409 524
imp 20410 89
all 20411
imp 20412 89
imp 20413 89
imp 522 20414
imp 20415 89
* 19081 117
s 20417
* 19080 581
+ 20419 132
* 20418 20420
+ 581 20421
= 20422 583
imp 20423 89
all 20424
imp 20425 89
imp 20426 89
imp 580 20427
imp 20428 89
imp 590 20429
imp 573 20430
all 20431
all 20432
imp 20433 89
imp 20416 20434
imp 20435 89
s 380
* 242 132
+ 20438 5
* 20437 20439
+ 132 20440
spec 20402 20441 2533
= 25 489
imp 20443 89
all 20444
imp 20445 89
imp 126 14357
spec 180 5 2533
spec 20447 242 20448
= 133 489
imp 20450 89
all 20451
imp 20452 89
= 25 132
imp 20454 89
all 20455
imp 20456 89
imp 12190 126
imp 12919 20458
spec 12128 117 12129
spec 20459 242 20460
mp 20457 20461 2533
+ 14557 1
= 20463 489
imp 20464 89
all 20465
imp 20466 89
= 133 14557
imp 20468 89
all 20469
imp 20470 89
* 51 257
= 2705 20472
imp 20473 89
all 20474
imp 20475 89
+ 20472 1
= 20477 5
imp 20478 89
all 20479
imp 20480 89
imp 20481 12190
imp 20476 20482
= 11567 17
imp 20484 89
all 20485
imp 20486 89
imp 113 12927
imp 20487 20488
all 20489
spec 130 117 2533
spec 20490 14512 20491
spec 20483 242 20492
= 117 14512
spec 13414 14512 13415
= 1 14557
spec 56 117 2533
refl 14512
law 20498
subst 20496 14512 117 20497 20499
mp 20494 20495 20500
mp 20471 20493 20501
= 20477 630
imp 20503 89
all 20504
imp 20505 89
imp 12190 20506
imp 10319 20507
= 294 625
imp 20509 89
all 20510
imp 20511 89
+ 2674 1
= 20513 1010
imp 20514 89
all 20515
imp 20516 89
imp 113 20517
imp 20512 20518
all 20519
= 20513 153
imp 20521 89
all 20522
imp 20523 89
imp 113 20524
imp 555 20525
all 20526
all 20527
spec 162 51 2533
spec 20528 173 20529
spec 20520 117 20530
spec 20508 117 20531
mp 3861 20532 3865
spec 97 117 2533
mp 12186 20533 20534
mp 20467 20502 20535
mp 20453 20462 20536
mp 20446 20449 20537
mp 522 2533 20538
* 1 20439
+ 20540 132
* 20541 243
+ 20542 5
= 20441 20543
spec 20411 20541 2533
s 532
* 20546 20407
+ 257 20547
* 1 20407
+ 20549 257
* 20550 490
+ 20551 17
= 20548 20552
s 19635
* 19049 574
+ 20555 5
* 20554 20556
+ 574 20557
* 1 20556
+ 20559 574
* 20560 19050
+ 20561 5
= 20558 20562
all 20563
s 19658
* 19080 17
+ 20566 5
* 20565 20567
+ 17 20568
* 1 20567
+ 20570 17
* 20571 19081
+ 20572 5
= 20569 20573
all 20574
all 20575
spec 517 242 2533
spec 20576 132 20577
spec 20564 5 20578
spec 20553 1 20579
mp 20544 20545 20580
intro 20581
mp 20413 20539 20582
intro 20583
mp 20416 2533 20584
= 19713 20421
imp 20586 89
all 20587
imp 20588 89
* 18270 1
= 20590 5
imp 20591 89
all 20592
imp 20593 89
+ 752 5
= 20595 18307
imp 20596 89
all 20597
imp 20598 89
imp 20599 89
imp 18306 20600
imp 20601 89
imp 20594 20602
imp 18314 20603
+ 20555 117
* 20355 20605
= 174 18316
imp 20607 89
all 20608
imp 20609 89
+ 18321 17
= 785 20611
imp 20612 89
all 20613
imp 20614 89
imp 20615 89
imp 20610 20616
imp 20617 89
* 18316 1
= 20619 5
imp 20620 89
all 20621
imp 20622 89
+ 785 5
= 20624 20611
imp 20625 89
all 20626
imp 20627 89
imp 20628 89
imp 20610 20629
imp 20630 89
imp 20623 20631
imp 20618 20632
all 20633
= 174 18840
imp 20635 89
all 20636
imp 20637 89
+ 18845 17
= 2416 20639
imp 20640 89
all 20641
imp 20642 89
imp 20643 89
imp 20638 20644
imp 20645 89
* 18840 1
= 20647 5
imp 20648 89
all 20649
imp 20650 89
+ 2416 5
= 20652 20639
imp 20653 89
all 20654
imp 20655 89
imp 20656 89
imp 20638 20657
imp 20658 89
imp 20651 20659
imp 20646 20660
all 20661
all 20662
= 2741 524
imp 20664 89
all 20665
imp 20666 89
imp 20667 89
imp 522 20668
imp 20669 89
+ 2741 5
= 20671 524
imp 20672 89
all 20673
imp 20674 89
imp 20675 89
imp 522 20676
imp 20677 89
imp 536 20678
imp 20670 20679
all 20680
all 20681
all 20682
spec 550 574 2533
spec 20683 257 20684
spec 20663 5 20685
spec 20634 1 20686
spec 20604 20606 20687
mp 590 20688 2533
= 19713 20418
imp 20690 89
all 20691
imp 20692 89
* 851 581
s 20694
* 20695 132
s 20696
= 20590 20697
imp 20698 89
all 20699
imp 20700 89
* 20697 5
= 20590 20702
imp 20703 89
all 20704
imp 20705 89
imp 20701 20706
= 20619 17
imp 20708 89
all 20709
imp 20710 89
= 20619 69
imp 20712 89
all 20713
imp 20714 89
imp 20711 20715
all 20716
spec 327 20352 2533
spec 20717 20355 20718
spec 20707 20605 20719
* 6 581
s 20721
* 20722 1
= 20723 20697
imp 20724 89
all 20725
imp 20726 89
imp 2928 20727
spec 20728 5 2533
mp 573 20729 2533
mp 20693 20720 20730
mp 20589 20689 20731
intro 20732
intro 20733
gen 20734
gen 20735
mp 20433 20585 20736
intro 20737
mp 20436 20442 20738
intro 20739
mp 20404 2533 20740
intro 20741
gen 20742
mp 20363 20386 20743
intro 20744
dne 20745
intro 20746
intro 20747
intro 20748
gen 20749
gen 20750
gen 20751
gen 20752
mp 614 20351 20753
intro 20754
mp 522 2533 2533
intro 20756
intro 20757
mp 530 2533 20758
intro 20759
dne 20760
mp 522 2533 20761
mp 528 2533 2533
intro 20763
intro 20764
mp 530 2533 20765
intro 20766
dne 20767
= 5436 20387
imp 20769 89
all 20770
imp 20771 89
= 19635 17
imp 20773 89
all 20774
+ 581 117
+ 19086 132
= 20776 20777
imp 20778 89
all 20779
imp 20780 89
* 8 19050
+ 20782 117
= 5436 20783
spec 20779 8 2533
* 18 19081
+ 20786 132
= 7419 20787
* 5 19050
+ 20789 117
= 1 581
refl 574
law 20792
subst 20791 574 20790 2533 20793
* 17 19081
+ 20795 132
+ 20796 1
= 20797 20787
* 19081 5
= 1 20799
refl 19635
law 20801
subst 20800 19635 17 2533 20802
subst 1441 17 19635 20803 13313
+ 20796 20799
= 20805 1
* 1 6540
* 5 6540
+ 258 117
+ 20808 20809
+ 5 20810
+ 2611 20811
+ 20807 20812
+ 1 20813
= 1 20787
= 20787 1
+ 20808 258
+ 5 20817
+ 2611 20818
+ 20807 20819
+ 1 20820
+ 20821 117
* 257 574
* 5 20823
* 17 20823
+ 20825 6717
+ 17 20826
+ 916 20827
+ 20824 20828
+ 5 20829
+ 20830 132
= 20831 1
+ 20820 117
+ 1 20833
+ 20829 132
+ 5 20835
= 20836 8
= 20835 1
+ 20819 117
+ 20807 20839
+ 20828 132
+ 20824 20841
+ 20824 1
= 20842 20843
= 20841 1
+ 20818 117
+ 2611 20846
+ 20827 132
+ 916 20848
= 20849 6681
= 20848 1
+ 20817 117
+ 5 20852
+ 20826 132
+ 17 20854
= 20855 25
+ 20826 1
+ 20825 6756
= 20857 20858
* 574 581
* 117 20860
+ 20861 5
+ 20862 1
+ 20861 8
= 20863 20864
all 20865
spec 23 20808 2533
spec 20866 258 20867
spec 20859 117 20868
refl 20853
law 20870
subst 20856 20852 20810 20869 20871
+ 20827 1
+ 17 20857
= 20873 20874
spec 2660 20817 2661
spec 20875 117 20876
subst 20851 20853 20811 20872 20877
refl 20847
law 20879
subst 20850 20846 20811 20878 20880
+ 20828 1
+ 916 20873
= 20882 20883
+ 6907 1
+ 6906 8
= 20885 20886
all 20887
spec 23 2611 2533
spec 20888 20818 20889
spec 20884 117 20890
subst 20845 20847 20812 20881 20891
refl 20840
law 20893
subst 20844 20839 20812 20892 20894
+ 20829 1
+ 20824 20882
= 20896 20897
* 17 20860
+ 20899 5
+ 20900 1
+ 20899 8
= 20901 20902
all 20903
spec 23 20807 2533
spec 20904 20819 20905
spec 20898 117 20906
subst 20838 20840 20813 20895 20907
refl 20834
law 20909
subst 20837 20833 20813 20908 20910
+ 20830 1
+ 5 20896
= 20912 20913
spec 22 20820 2605
spec 20914 117 20915
subst 20832 20834 20814 20911 20916
= 20787 4054
= 20786 1
+ 6540 257
+ 51 20920
* 13 20921
+ 20823 574
+ 51 20923
* 2602 20924
= 20925 1
+ 20807 2611
+ 1 20927
+ 20928 20818
+ 20824 916
+ 5 20930
+ 20931 20827
= 20932 1
+ 20927 20818
+ 1 20934
+ 20930 20827
+ 5 20936
= 20937 8
+ 20930 1
+ 20824 6681
= 20939 20940
spec 20904 2611 20905
spec 20941 20818 20942
refl 20935
law 20944
subst 20938 20934 20820 20943 20945
+ 20931 1
+ 5 20939
= 20947 20948
spec 22 20927 2605
spec 20949 20818 20950
subst 20933 20935 20821 20946 20951
* 1 20921
* 5 20921
+ 20953 20954
* 5 20924
* 17 20924
+ 20956 20957
= 20958 1
+ 20928 20954
+ 20931 20957
= 20961 20947
= 20957 1
* 5 20920
+ 8567 20964
* 17 20923
+ 8569 20966
= 20967 1
+ 5 20964
+ 17 20966
= 20970 25
+ 20823 1
* 17 20972
+ 20825 70
= 20973 20974
spec 8591 6540 8592
spec 20975 257 20976
refl 20969
law 20978
subst 20971 20964 20817 20977 20979
+ 1 20966
= 20967 20981
refl 20965
law 20983
subst 20982 8567 5 8575 20984
subst 20968 20969 20818 20980 20985
spec 8587 20920 8593
subst 20963 20965 20818 20986 20987
refl 20960
law 20989
subst 20962 20954 20818 20988 20990
+ 1 20957
= 20958 20992
= 20956 1
* 1 20920
+ 52 20995
* 5 20923
+ 8567 20997
= 20998 1
+ 1 20995
+ 5 20997
= 21001 8
* 5 20972
+ 20824 59
= 21003 21004
spec 73 6540 9261
spec 21005 257 21006
refl 21000
law 21008
subst 21002 20995 20927 21007 21009
+ 1 20997
= 20998 21011
refl 20996
law 21013
subst 21012 52 1 9248 21014
subst 20999 21000 20928 21010 21015
spec 9260 20920 9262
subst 20994 20996 20928 21016 21017
refl 20955
law 21019
subst 20993 20953 20928 21018 21020
subst 20959 20960 20929 20991 21021
* 2602 1
+ 59 70
= 21023 21024
spec 80 1 2533
spec 79 5 21026
spec 21025 20921 21027
subst 20926 20955 20929 21022 21028
subst 20926 20929 20821 20952 21029
* 13 19050
* 2602 19081
= 21032 21023
= 19081 1
+ 20920 51
+ 20923 51
= 21036 1
+ 6540 2670
+ 20823 294
+ 51 20972
= 21039 21040
+ 20860 8
+ 20860 1
+ 5 21043
= 21042 21044
all 21045
spec 34 6540 2533
spec 21046 51 21047
spec 21041 257 21048
+ 6540 2710
+ 20823 5500
= 21051 20972
spec 11681 51 11682
refl 21050
law 21054
subst 21052 2710 2670 21053 21055
+ 20923 1
+ 20823 11567
= 21057 21058
+ 20860 5
+ 21060 1
= 21061 21042
all 21062
spec 23 6540 2533
spec 21063 257 21064
spec 21059 51 21065
subst 21037 21050 21038 21056 21066
subst 21037 21038 20921 21049 21067
s 20920
= 1 21036
+ 20920 0
s 21071
+ 20923 0
s 21073
= 21074 198
add0 20920
law 21076
refl 21072
law 21078
subst 21075 21071 20920 21077 21079
addS 20920 0
law 21081
subst 21037 21072 21069 21080 21082
refl 21035
law 21084
subst 21070 21035 21069 21083 21085
= 19081 198
= 19080 1
* 2668 257
* 2670 574
= 21090 1
+ 257 6540
spec 11681 6540 11682
+ 20472 6540
* 51 574
+ 21095 20823
+ 1 20823
= 21096 21097
spec 56 257 2533
refl 21094
law 21100
subst 21098 20472 257 21099 21101
spec 2691 257 2698
subst 21091 21094 21092 21102 21103
subst 21091 21092 20920 21093 21104
= 19080 6592
refl 19049
law 21107
subst 21106 623 2668 2729 21108
subst 21088 21089 20920 21105 21109
refl 19050
law 21111
subst 21087 19049 20920 21110 21112
subst 21034 21069 21035 21086 21113
subst 21034 21035 20921 21068 21114
refl 21031
law 21116
subst 21033 19050 20921 21115 21117
= 20786 19086
refl 20782
law 21120
subst 21119 8 13 2622 21121
subst 20919 21031 20922 21118 21122
subst 20919 20922 20821 21030 21123
refl 20783
law 21125
subst 20918 20782 20821 21124 21126
subst 20816 20822 20814 20917 21127
subst 20815 20783 20814 21128 21126
+ 20811 20928
+ 6717 132
+ 20825 21131
+ 17 21132
+ 21133 20931
= 21134 1
+ 2611 20810
+ 20807 21136
+ 1 21137
+ 5 21138
+ 916 21132
+ 20824 21140
+ 5 21141
+ 17 21142
= 21143 1
+ 5 21137
+ 1 21145
+ 17 21141
+ 5 21147
= 21148 8
= 21147 1
+ 5 21136
+ 20807 21151
+ 17 21140
+ 20824 21153
= 21154 20843
+ 17 6681
+ 916 25
= 21156 21157
spec 2639 2611 2640
spec 21158 20810 21159
refl 21152
law 21161
subst 21155 21151 20812 21160 21162
+ 17 20843
+ 20824 25
= 21164 21165
spec 2639 20807 2640
spec 21166 21136 21167
subst 21150 21152 20813 21163 21168
refl 21146
law 21170
subst 21149 21145 20813 21169 21171
spec 32 21137 2641
subst 21144 21146 20814 21172 21173
+ 20810 20928
+ 5 21175
+ 21132 20931
+ 17 21177
= 21178 25
= 21177 1
+ 2611 20809
+ 20807 21181
+ 1 21182
+ 20808 21183
+ 916 21131
+ 20824 21185
+ 5 21186
+ 20825 21187
= 21188 1
+ 20808 21182
+ 1 21190
+ 20825 21186
+ 5 21192
= 21193 8
= 21192 1
+ 20808 21181
+ 20807 21196
+ 20825 21185
+ 20824 21198
= 21199 20843
+ 20825 6681
+ 20825 1
+ 916 21202
= 21201 21203
+ 20861 1
+ 5 21205
= 20864 21206
all 21207
spec 34 20808 2533
spec 21208 2611 21209
spec 21204 20809 21210
refl 21197
law 21212
subst 21200 21196 21136 21211 21213
+ 20825 20843
+ 20824 21202
= 21215 21216
spec 21208 20807 21209
spec 21217 21181 21218
subst 21195 21197 21137 21214 21219
refl 21191
law 21221
subst 21194 21190 21137 21220 21222
+ 20825 8
+ 5 21202
= 21224 21225
spec 21208 1 21209
spec 21226 21182 21227
subst 21189 21191 21138 21223 21228
+ 20809 20928
+ 20808 21230
+ 21131 20931
+ 20825 21232
= 21233 21202
= 21232 1
+ 20807 6641
+ 1 21236
+ 258 21237
+ 20824 6643
+ 5 21239
+ 6717 21240
= 21241 1
+ 258 21236
+ 1 21243
+ 6717 21239
+ 5 21245
= 21246 8
= 21245 1
+ 258 6641
+ 20807 21249
+ 6717 6643
+ 20824 21251
= 21252 20843
+ 6717 6681
+ 916 6756
= 21254 21255
+ 6956 8
+ 6956 1
+ 5 21258
= 21257 21259
all 21260
spec 34 258 2533
spec 21261 2611 21262
spec 21256 117 21263
refl 21250
law 21265
subst 21253 21249 21181 21264 21266
+ 6717 20843
+ 20824 6756
= 21268 21269
spec 21261 20807 21262
spec 21270 6641 21271
subst 21248 21250 21182 21267 21272
refl 21244
law 21274
subst 21247 21243 21182 21273 21275
+ 6717 8
+ 5 6756
= 21277 21278
spec 21261 1 21262
spec 21279 21236 21280
subst 21242 21244 21183 21276 21281
+ 117 20928
+ 258 21283
+ 132 20931
+ 6717 21285
= 21286 6756
= 21285 1
+ 117 20927
+ 1 21289
+ 132 20930
+ 5 21291
= 21292 8
= 21291 1
+ 20807 6695
+ 20824 7901
= 21296 20843
refl 21295
law 21298
subst 21297 6695 6641 6696 21299
+ 132 20843
+ 20824 133
= 21301 21302
+ 257 8
+ 5 2705
= 21304 21305
all 21306
spec 34 117 2533
spec 21307 20807 21308
spec 21303 2611 21309
subst 21294 21295 21236 21300 21310
refl 21290
law 21312
subst 21293 21289 21236 21311 21313
spec 21307 1 21308
spec 7885 20927 21315
subst 21288 21290 21237 21314 21316
refl 21284
law 21318
subst 21287 21283 21237 21317 21319
+ 21131 1
+ 6717 133
= 21321 21322
+ 6957 1
= 21324 21257
all 21325
spec 23 258 2533
spec 21326 117 21327
spec 21323 20928 21328
subst 21235 21284 21238 21320 21329
subst 21235 21238 21183 21282 21330
refl 21231
law 21332
subst 21234 21230 21183 21331 21333
+ 21132 1
+ 20825 21321
= 21335 21336
spec 20866 20809 20867
spec 21337 20928 21338
subst 21180 21231 21184 21334 21339
subst 21180 21184 21138 21229 21340
refl 21176
law 21342
subst 21179 21175 21138 21341 21343
+ 21133 1
+ 17 21335
= 21345 21346
spec 2660 20810 2661
spec 21347 20928 21348
subst 21135 21176 21139 21344 21349
subst 21135 21139 20814 21174 21350
+ 20811 19635
+ 21133 20799
= 21353 21345
= 20799 1
* 20921 1
* 20924 5
= 21357 1
* 20920 1
+ 55 21359
* 20923 5
+ 223 21361
= 21362 1
+ 1 21359
+ 5 21361
= 21365 8
= 21361 1
* 6540 1
+ 21368 1643
* 20823 5
+ 21370 1794
= 21371 1
+ 20807 1643
+ 20824 1794
= 21374 20843
refl 21373
law 21376
subst 21375 1643 2611 6609 21377
= 21371 7924
= 21370 1
* 132 2611
* 257 916
= 21382 1
* 6869 257
* 258 1
* 5 1643
= 21385 21386
spec 85 132 6603
spec 21387 257 21388
* 1560 257
* 1640 574
= 21391 6592
spec 2612 1 2613
refl 21390
law 21394
subst 21392 1560 6869 21393 21395
= 1 21391
all 6616
spec 86 132 2533
spec 21398 1 21399
spec 15834 257 21400
subst 21397 21390 21381 21401 21395
subst 21383 21390 21384 21396 21402
subst 21383 21384 20807 21389 21403
* 132 1643
* 257 1794
= 21406 1643
refl 21405
law 21408
subst 21407 1643 2611 6609 21409
* 20823 1
* 257 1796
= 21411 21412
spec 21398 257 21399
spec 21413 1 21414
subst 21380 21405 21381 21410 21415
subst 21380 21381 20807 21404 21416
refl 21369
law 21418
subst 21379 21368 20807 21417 21419
subst 21372 21373 20927 21378 21420
* 20923 1
+ 21411 1796
= 21422 21423
* 21060 1
* 20860 1
+ 21426 59
= 21425 21427
all 21428
spec 80 6540 2533
spec 21429 257 21430
spec 21424 1 21431
subst 21367 21369 20927 21421 21432
refl 21364
law 21434
subst 21366 21359 20927 21433 21435
+ 1 21361
= 21362 21437
refl 21360
law 21439
subst 21438 55 1 4929 21440
subst 21363 21364 20928 21436 21441
* 20924 1
+ 55 21422
= 21443 21444
spec 2696 20920 2697
spec 21445 1 21446
subst 21358 21360 20928 21442 21447
= 20799 64
subst 21449 19050 20921 21115 20802
subst 21355 21356 20928 21448 21450
refl 21352
law 21452
subst 21354 19635 20928 21451 21453
+ 1 20799
= 20805 21455
= 20796 1
= 20796 4054
= 20795 1
= 20795 70
refl 20789
law 21461
subst 21460 19050 20921 21115 21462
subst 21459 20954 20818 20988 21463
refl 20790
law 21465
subst 21458 20789 20818 21464 21466
subst 21457 20846 20811 20878 21467
+ 20790 19635
refl 21469
law 21470
subst 21456 20790 20811 21468 21471
subst 20806 21352 21130 21454 21472
subst 20806 21130 20814 21351 21473
subst 20806 20814 20783 21129 21474
subst 20798 19635 17 20804 21475
subst 20788 20790 574 20794 21476
mp 20784 20785 21477
intro 21478
mp 20781 2533 21479
intro 21480
gen 21481
mp 20775 2533 21482
intro 21483
dne 21484
mp 20772 2533 21485
intro 21486
gen 21487
mp 527 20768 21488
intro 21489
dne 21490
mp 541 20762 21491
intro 21492
intro 21493
intro 21494
gen 21495
gen 21496
gen 21497
gen 21498
gen 21499
mp 551 20755 21500
intro 21501
* 728 1587
+ 117 21503
= 21504 1
* 1 2019
* 1 2261
* 117 117
* 17 21508
* 1 21509
+ 17 2261
+ 5 21511
+ 21510 21512
+ 21507 21513
+ 21506 21514
+ 64 21515
* 5 1587
+ 21517 117
* 21518 623
+ 21519 17
= 1 21520
= 21520 1
+ 21510 21511
+ 21507 21523
+ 21506 21524
+ 64 21525
+ 21526 5
* 5 2259
* 5 6529
* 132 132
* 117 21530
* 5 21531
+ 117 6529
+ 21532 21533
+ 21529 21534
+ 21528 21535
+ 6728 21536
+ 21537 17
= 21538 1
+ 21525 5
+ 64 21540
+ 21536 17
+ 6728 21542
+ 6728 1
= 21543 21544
= 21542 1
+ 21524 5
+ 21506 21547
+ 21535 17
+ 21528 21549
+ 21528 1
= 21550 21551
= 21549 1
+ 21523 5
+ 21507 21554
+ 21534 17
+ 21529 21556
+ 21529 1
= 21557 21558
= 21556 1
+ 21511 5
+ 21510 21561
+ 21533 17
+ 21532 21563
+ 21532 1
= 21564 21565
= 21563 1
+ 5 2261
+ 17 21568
+ 117 25
+ 17 118
= 21570 21571
spec 7886 5 7887
spec 21572 2261 21573
+ 2261 5
+ 17 21575
+ 6529 17
+ 117 21577
= 21578 118
spec 6580 5 6581
refl 21576
law 21581
subst 21579 21575 21568 21580 21582
+ 21533 1
+ 117 6578
= 21584 21585
spec 7913 2261 7914
spec 21586 5 21587
subst 21567 21576 21569 21583 21588
subst 21567 21569 21512 21574 21589
refl 21562
law 21591
subst 21566 21561 21512 21590 21592
+ 21534 1
+ 21532 21584
= 21594 21595
* 257 257
* 132 21597
* 17 21598
+ 21599 5
+ 21600 1
+ 21599 8
= 21601 21602
all 21603
spec 23 21510 2533
spec 21604 21511 21605
spec 21596 5 21606
subst 21560 21562 21513 21593 21607
refl 21555
law 21609
subst 21559 21554 21513 21608 21610
+ 21535 1
+ 21529 21594
= 21612 21613
* 17 6540
+ 21615 5
+ 21616 1
+ 21615 8
= 21617 21618
all 21619
spec 23 21507 2533
spec 21620 21523 21621
spec 21614 5 21622
subst 21553 21555 21514 21611 21623
refl 21548
law 21625
subst 21552 21547 21514 21624 21626
+ 21536 1
+ 21528 21612
= 21628 21629
* 17 859
+ 21631 5
+ 21632 1
+ 21631 8
= 21633 21634
all 21635
spec 23 21506 2533
spec 21636 21524 21637
spec 21630 5 21638
subst 21546 21548 21515 21627 21639
refl 21541
law 21641
subst 21545 21540 21515 21640 21642
+ 21537 1
+ 6728 21628
= 21644 21645
+ 21575 1
+ 2261 8
= 21647 21648
all 21649
spec 23 64 2533
spec 21650 21525 21651
spec 21646 5 21652
subst 21539 21541 21516 21643 21653
= 21520 42
= 21519 1
+ 21507 17
+ 64 21657
* 21658 4051
+ 21529 117
+ 6728 21660
* 21661 2668
= 21662 1
+ 64 21506
+ 21664 21524
+ 6728 21528
+ 21666 1
+ 6728 21551
= 21667 21668
spec 21650 21506 21651
spec 21669 21524 21670
* 64 4051
* 21657 4051
+ 21672 21673
* 6728 2668
* 21660 2668
+ 21675 21676
= 21677 1
+ 21664 21673
+ 21666 21676
= 21680 21667
= 21676 1
+ 21507 21510
+ 21683 21511
+ 21529 21532
+ 21685 1
+ 21529 21565
= 21686 21687
spec 21620 21510 21621
spec 21688 21511 21689
* 21507 4051
* 17 4051
+ 21691 21692
* 21529 2668
* 117 2668
+ 21694 21695
= 21696 1
+ 21683 21692
+ 21685 21695
= 21699 21686
= 21695 1
+ 8569 2261
* 117 51
+ 21703 6529
= 21704 6579
spec 53 17 2533
refl 21702
law 21707
subst 21705 8569 17 21706 21708
* 117 294
+ 21703 316
= 21710 21711
spec 6688 51 6689
spec 21712 117 21713
subst 21701 21702 21511 21709 21714
refl 21698
law 21716
subst 21700 21692 21511 21715 21717
+ 1 21695
= 21696 21719
= 21694 1
* 21507 51
* 21507 117
+ 21722 21723
* 21529 51
* 21529 132
+ 21725 21726
= 21727 1
+ 21507 21723
+ 21529 21726
= 21730 21558
= 21726 1
* 2261 117
* 1 21733
* 6529 132
* 5 21735
= 21736 59
* 6529 1
* 117 1560
= 21738 21739
spec 6671 117 6672
spec 21740 117 21741
refl 21734
law 21743
subst 21737 21733 21509 21742 21744
* 21529 1
* 5 21738
= 21746 21747
spec 85 2261 6603
spec 21748 117 21749
subst 21732 21734 21510 21745 21750
refl 21729
law 21752
subst 21731 21723 21510 21751 21753
+ 1 21726
= 21727 21755
spec 53 21507 2533
refl 21724
law 21758
subst 21756 21722 21507 21757 21759
subst 21728 21729 21683 21754 21760
* 21529 294
+ 21725 21746
= 21762 21763
* 21615 8
* 21615 5
* 21615 1
+ 21766 21767
= 21765 21768
all 21769
spec 74 21507 2533
spec 21770 51 21771
spec 21764 117 21772
subst 21721 21724 21683 21761 21773
refl 21693
law 21775
subst 21720 21691 21683 21774 21776
subst 21697 21698 21684 21718 21777
* 21660 1
+ 21746 316
= 21779 21780
* 21616 1
+ 21767 59
= 21782 21783
all 21784
spec 80 21507 2533
spec 21785 17 21786
spec 21781 4051 21787
subst 21682 21693 21684 21778 21788
subst 21682 21684 21524 21690 21789
refl 21679
law 21791
subst 21681 21673 21524 21790 21792
+ 1 21676
= 21677 21794
= 21675 1
* 64 51
* 64 117
+ 21797 21798
* 6728 51
* 6728 132
+ 21800 21801
= 21802 1
+ 64 21798
+ 6728 21801
= 21805 21544
* 6728 1
* 5 70
= 21807 21808
spec 85 5 6603
spec 21809 117 21810
refl 21804
law 21812
subst 21806 21798 21506 21811 21813
+ 1 21801
= 21802 21815
spec 53 64 2533
refl 21799
law 21818
subst 21816 21797 64 21817 21819
subst 21803 21804 21664 21814 21820
* 6728 294
+ 21800 21807
= 21822 21823
* 2261 8
* 2261 5
+ 21826 6730
= 21825 21827
all 21828
spec 74 64 2533
spec 21829 51 21830
spec 21824 117 21831
subst 21796 21799 21664 21821 21832
refl 21674
law 21834
subst 21795 21672 21664 21833 21835
subst 21678 21679 21665 21793 21836
* 21661 1
+ 21807 21779
= 21838 21839
* 21575 1
+ 6730 59
= 21841 21842
all 21843
spec 80 64 2533
spec 21844 21657 21845
spec 21840 4051 21846
subst 21663 21674 21665 21837 21847
subst 21663 21665 21526 21671 21848
* 21658 361
* 21661 623
= 21851 21838
refl 21850
law 21853
subst 21852 361 4051 5292 21854
* 1 623
= 21519 21856
= 21518 1
+ 64 21507
+ 21859 17
+ 6728 21529
+ 21861 1
+ 6728 21558
= 21862 21863
spec 21650 21507 21651
spec 21864 17 21865
= 21518 7419
= 21517 1
* 1 21568
* 5 25
+ 6728 59
= 21870 21871
spec 73 5 9261
spec 21872 2261 21873
= 21517 59
= 1587 1
= 1587 42
refl 507
law 21878
subst 21877 411 2261 6872 21879
subst 21876 21575 21568 21580 21880
refl 510
law 21882
subst 21875 507 21568 21881 21883
subst 21868 21869 21859 21874 21884
refl 511
law 21886
subst 21867 510 21859 21885 21887
subst 21858 21860 21658 21866 21888
refl 512
law 21890
subst 21857 511 21658 21889 21891
subst 21656 21850 21659 21855 21892
subst 21656 21659 21526 21849 21893
refl 513
law 21895
subst 21655 512 21526 21894 21896
subst 21522 21527 21516 21654 21897
subst 21521 513 21516 21898 21896
+ 21510 21568
+ 21507 21900
+ 21506 21901
+ 64 21902
+ 17 21903
+ 17 6529
+ 21532 21905
+ 21529 21906
+ 21528 21907
+ 6728 21908
+ 117 21909
= 21910 1
+ 17 21902
+ 64 21912
+ 117 21908
+ 6728 21914
= 21915 21544
= 21914 1
+ 17 21901
+ 21506 21918
+ 117 21907
+ 21528 21920
= 21921 21551
= 21920 1
+ 17 21900
+ 21507 21924
+ 117 21906
+ 21529 21926
= 21927 21558
= 21926 1
+ 21510 21569
+ 117 21905
+ 21532 21931
= 21932 21565
refl 21930
law 21934
subst 21933 21569 21512 21574 21935
+ 117 21565
+ 21532 118
= 21937 21938
spec 7886 21510 7887
spec 21939 21568 21940
subst 21929 21930 21513 21936 21941
refl 21925
law 21943
subst 21928 21924 21513 21942 21944
+ 117 21558
+ 21529 118
= 21946 21947
spec 7886 21507 7887
spec 21948 21900 21949
subst 21923 21925 21514 21945 21950
refl 21919
law 21952
subst 21922 21918 21514 21951 21953
+ 117 21551
+ 21528 118
= 21955 21956
spec 7886 21506 7887
spec 21957 21901 21958
subst 21917 21919 21515 21954 21959
refl 21913
law 21961
subst 21916 21912 21515 21960 21962
+ 117 21544
+ 6728 118
= 21964 21965
spec 7886 64 7887
spec 21966 21902 21967
subst 21911 21913 21516 21963 21968
= 21504 118
= 21503 1
+ 1 1037
+ 51 21972
* 21973 21568
+ 51 2595
* 21975 21905
= 21976 1
+ 21506 21683
+ 64 21978
+ 21568 21979
+ 21528 21685
+ 6728 21981
+ 21905 21982
= 21983 1
+ 21510 2261
+ 21507 21985
+ 21506 21986
+ 64 21987
+ 5 21988
+ 21532 6529
+ 21529 21990
+ 21528 21991
+ 6728 21992
+ 17 21993
= 21994 1
+ 5 21987
+ 64 21996
+ 17 21992
+ 6728 21998
= 21999 21544
= 21998 1
+ 5 21986
+ 21506 22002
+ 17 21991
+ 21528 22004
= 22005 21551
= 22004 1
+ 5 21985
+ 21507 22008
+ 17 21990
+ 21529 22010
= 22011 21558
+ 17 21565
+ 21532 25
= 22013 22014
spec 2639 21510 2640
spec 22015 2261 22016
refl 22009
law 22018
subst 22012 22008 21900 22017 22019
+ 17 21558
+ 21529 25
= 22021 22022
spec 2639 21507 2640
spec 22023 21985 22024
subst 22007 22009 21901 22020 22025
refl 22003
law 22027
subst 22006 22002 21901 22026 22028
+ 17 21551
+ 21528 25
= 22030 22031
spec 2639 21506 2640
spec 22032 21986 22033
subst 22001 22003 21902 22029 22034
refl 21997
law 22036
subst 22000 21996 21902 22035 22037
+ 17 21544
+ 6728 25
= 22039 22040
spec 2639 64 2640
spec 22041 21987 22042
subst 21995 21997 21903 22038 22043
+ 2261 21979
+ 5 22045
+ 6529 21982
+ 17 22047
= 22048 25
= 22047 1
+ 2261 21978
+ 64 22051
+ 6529 21981
+ 6728 22053
= 22054 21544
= 22053 1
+ 2261 21683
+ 21506 22057
+ 6529 21685
+ 21528 22059
= 22060 21551
= 22059 1
+ 2261 21510
+ 21507 22063
+ 6529 21532
+ 21529 22065
= 22066 21558
spec 6580 21510 6581
refl 22064
law 22069
subst 22067 22063 21985 22068 22070
+ 6529 21558
+ 21529 6578
= 22072 22073
+ 6540 8
+ 6540 1
+ 5 22076
= 22075 22077
all 22078
spec 34 2261 2533
spec 22079 21507 22080
spec 22074 21510 22081
subst 22062 22064 21986 22071 22082
refl 22058
law 22084
subst 22061 22057 21986 22083 22085
+ 6529 21551
+ 21528 6578
= 22087 22088
spec 22079 21506 22080
spec 22089 21683 22090
subst 22056 22058 21987 22086 22091
refl 22052
law 22093
subst 22055 22051 21987 22092 22094
+ 6529 21544
+ 6728 6578
= 22096 22097
spec 22079 64 22080
spec 22098 21978 22099
subst 22050 22052 21988 22095 22100
refl 22046
law 22102
subst 22049 22045 21988 22101 22103
+ 21905 1
+ 17 6578
= 22105 22106
spec 2660 2261 2661
spec 22107 21979 22108
subst 21984 22046 21989 22104 22109
subst 21984 21989 21903 22044 22110
* 51 21568
* 21972 21568
+ 22112 22113
* 51 21905
* 2595 21905
+ 22115 22116
= 22117 1
+ 21568 22113
+ 21905 22116
= 22120 22105
= 22116 1
+ 21506 21510
+ 21859 22123
+ 21528 21532
+ 21861 22125
= 22126 1
+ 21507 22123
+ 64 22128
+ 21529 22125
+ 6728 22130
= 22131 21544
+ 21529 21551
+ 21528 21558
= 22133 22134
+ 21615 1
+ 5 22136
= 21618 22137
all 22138
spec 34 21507 2533
spec 22139 21506 22140
spec 22135 21510 22141
refl 22129
law 22143
subst 22132 22128 21978 22142 22144
spec 21864 22123 21865
subst 22127 22129 21979 22145 22146
* 1037 21568
+ 21869 22148
* 5 21905
* 2594 21905
+ 22150 22151
= 22152 1
+ 21859 22148
+ 21861 22151
= 22155 21862
= 22151 1
* 1037 5
* 1037 2261
+ 22158 22159
* 2594 17
* 2594 6529
+ 22161 22162
= 22163 1
+ 21506 22159
+ 21528 22162
= 22166 21551
= 22162 1
* 117 2261
* 1 22169
* 132 6529
* 5 22171
= 22172 59
= 22171 1
* 411 117
* 1586 132
= 22176 6869
refl 22175
law 22178
subst 22177 411 2261 6872 22179
= 1 22176
* 1586 1
* 132 316
= 22182 22183
spec 15835 17 15836
spec 22184 117 22185
subst 22181 22175 22169 22186 22179
subst 22174 22175 21733 22180 22187
subst 22174 21733 21509 21742 22188
refl 22170
law 22190
subst 22173 22169 21509 22189 22191
spec 15824 2261 15825
subst 22168 22170 21510 22192 22193
refl 22165
law 22195
subst 22167 22159 21510 22194 22196
+ 1 22162
= 22163 22198
= 22161 1
* 1 153
* 5 151
= 22202 59
refl 22201
law 22204
subst 22203 153 2019 17118 22205
spec 15824 5 15825
subst 22200 22201 21506 22206 22207
refl 22160
law 22209
subst 22199 22158 21506 22208 22210
subst 22164 22165 22123 22197 22211
* 2594 25
+ 22161 15822
= 22213 22214
* 2630 8
* 2630 5
* 2630 1
+ 22217 22218
= 22216 22219
all 22220
spec 74 1037 2533
spec 22221 5 22222
spec 22215 2261 22223
subst 22157 22160 22123 22212 22224
refl 22154
law 22226
subst 22156 22148 22123 22225 22227
+ 1 22151
= 22152 22229
refl 22149
law 22231
subst 22230 21869 21859 21874 22232
subst 22153 22154 22124 22228 22233
* 2595 1
+ 59 15822
= 22235 22236
spec 79 1037 21026
spec 22237 21568 22238
subst 22122 22149 22124 22234 22239
subst 22122 22124 21979 22147 22240
refl 22119
law 22242
subst 22121 22113 21979 22241 22243
+ 1 22116
= 22117 22245
= 22115 1
* 51 2261
+ 223 22248
* 51 6529
+ 2674 22250
= 22251 1
+ 5 22248
+ 17 22250
= 22254 25
spec 56 2261 2533
refl 22253
law 22257
subst 22255 22248 2261 22256 22258
+ 1 22250
= 22251 22260
refl 22249
law 22262
subst 22261 223 5 2684 22263
subst 22252 22253 21568 22259 22264
* 51 25
+ 2674 55
= 22266 22267
spec 3501 5 3502
spec 22268 2261 22269
subst 22247 22249 21568 22265 22270
refl 22114
law 22272
subst 22246 22112 21568 22271 22273
subst 22118 22119 21980 22244 22274
* 21975 1
+ 55 22235
= 22276 22277
spec 2696 21972 2697
spec 22278 21568 22279
subst 21977 22114 21980 22275 22280
subst 21977 21980 21903 22111 22281
* 21973 507
* 21975 1587
= 22284 22276
refl 22283
law 22286
subst 22285 507 21568 21881 22287
* 1 1587
= 21503 22289
= 728 1
+ 21972 51
+ 2595 51
= 22293 1
+ 51 1037
+ 1 22295
spec 4155 1037 4157
+ 1037 51
+ 1 22298
+ 2594 51
+ 5 22300
= 22301 8
= 2643 2634
spec 15 1037 2533
spec 22303 51 22304
refl 22299
law 22306
subst 22302 22298 22295 22305 22307
= 2629 2644
spec 22 1037 2605
spec 22309 51 22310
subst 22294 22299 22296 22308 22311
subst 22294 22296 21973 22297 22312
s 21972
= 1 22293
+ 21972 0
s 22316
+ 2595 0
s 22318
= 22319 198
add0 21972
law 22321
refl 22317
law 22323
subst 22320 22316 21972 22322 22324
addS 21972 0
law 22326
subst 22294 22317 22314 22325 22327
refl 22292
law 22329
subst 22315 22292 22314 22328 22330
= 728 198
= 630 1
* 4051 1
= 2669 1
+ 55 316
= 2673 1
+ 1 316
= 2677 8
refl 22338
law 22340
subst 22339 316 1037 13234 22341
+ 1 1558
= 2673 22343
refl 22336
law 22345
subst 22344 55 1 4929 22346
subst 22337 22338 21972 22342 22347
spec 17274 1 17275
subst 22335 22336 21972 22348 22349
= 630 64
refl 366
law 22352
subst 22351 361 4051 5292 22353
subst 22333 22334 21972 22350 22354
refl 506
law 22356
subst 22332 366 21972 22355 22357
subst 22291 22314 22292 22331 22358
subst 22291 22292 21973 22313 22359
refl 508
law 22361
subst 22290 506 21973 22360 22362
subst 21971 22283 21974 22288 22363
subst 21971 21974 21903 22282 22364
refl 509
law 22366
subst 21970 508 21903 22365 22367
subst 21505 21904 21516 21969 22368
subst 21505 21516 513 21899 22369
gen 22370
gen 22371
gen 22372
gen 22373
mp 518 21502 22374
intro 22375
imp 485 20359
all 22377
imp 22378 89
all 22379
imp 22380 89
imp 209 22381
all 22382
spec 22382 1 2533
spec 97 1 2533
mp 97 22384 22385
intro 22386
imp 365 20359
all 22388
imp 22389 89
all 22390
imp 22391 89
imp 441 22392
imp 22382 22393
all 22394
= 7 0
imp 22396 89
all 22397
imp 22398 89
imp 22399 496
all 22400
imp 22401 89
all 22402
imp 22403 89
imp 102 22404
ind 22382
s 12940
* 22407 1
* 243 0
s 22409
= 22408 22410
imp 22411 89
all 22412
imp 22413 89
imp 22399 22414
all 22415
spec 22402 0 2533
imp 102 191
imp 241 22418
spec 12036 0 12037
spec 22419 1 22420
mp 22399 22421 2533
mp 102 22422 3855
mp 185 14044 22423
intro 22424
dne 22425
intro 22426
gen 22427
mp 22416 22417 22428
intro 22429
intro 22430
mp 22405 22406 22431
spec 19594 5 19595
mp 107 22433 19597
mp 441 22434 2533
mp 209 2533 22435
* 19081 17
s 22437
= 20369 22438
imp 22439 89
all 22440
imp 22441 89
imp 13939 22442
all 22443
imp 22444 89
all 22445
imp 22446 89
* 446 5
= 22448 20554
imp 22449 89
all 22450
imp 22451 89
imp 22452 89
all 22453
* 576 5
= 22455 20565
imp 22456 89
all 22457
imp 22458 89
imp 22459 89
all 22460
imp 22461 89
imp 1413 22462
imp 12186 22463
imp 19079 22464
imp 1228 22465
imp 12931 19125
imp 307 22467
all 22468
* 747 5
s 20590
= 22470 22471
imp 22472 89
all 22473
imp 22474 89
imp 22475 89
all 22476
imp 22477 89
imp 441 22478
imp 19206 22479
imp 22469 22480
imp 10567 22481
all 22482
= 59 752
imp 22484 89
all 22485
imp 22486 89
imp 426 22487
imp 307 22488
all 22489
* 780 5
* 18390 1
s 22492
= 22491 22493
imp 22494 89
all 22495
imp 22496 89
imp 22497 89
all 22498
imp 22499 89
imp 441 22500
imp 437 22501
imp 22490 22502
imp 10616 22503
all 22504
all 22505
spec 462 117 2533
spec 22506 17 22507
spec 22483 17 22508
spec 22466 5 22509
mp 422 22510 2533
mp 433 22511 2533
mp 12182 22512 12227
mp 802 22513 2533
* 20695 17
s 22515
= 20723 22516
imp 22517 89
all 22518
imp 22519 89
imp 13954 22520
all 22521
imp 22522 89
all 22523
imp 22524 89
= 7 851
imp 22526 89
all 22527
imp 22528 89
* 19349 1
* 19380 17
s 22531
= 22530 22532
imp 22533 89
all 22534
imp 22535 89
imp 22529 22536
all 22537
imp 22538 89
all 22539
imp 22540 89
* 132 22516
+ 22542 17
* 20695 22543
s 22544
= 20723 22545
imp 22546 89
all 22547
imp 22548 89
imp 13954 22549
all 22550
* 17 20554
+ 22552 1
spec 22539 22553 2533
* 780 1
= 22555 5
imp 22556 89
all 22557
imp 22558 89
s 20799
* 20418 22560
* 117 22560
+ 22562 5
* 19081 22563
s 22564
= 1 22545
* 20695 1
s 22567
* 132 22568
+ 22569 1
* 20695 22570
s 22571
* 20697 22568
= 22572 22573
* 19380 1
s 22575
* 5 22576
+ 22577 1
* 19380 22578
s 22579
* 19380 5
s 22581
* 22582 22576
= 22580 22583
all 22584
spec 473 19081 2533
spec 22585 117 22586
spec 22574 5 22587
refl 22565
law 22589
subst 22566 22565 22561 22588 22590
imp 2908 89
* 20697 22516
= 20723 22593
imp 22594 89
all 22595
imp 22596 89
* 19380 257
s 22598
= 22555 22599
imp 22600 89
all 22601
imp 22602 89
* 22599 5
= 22555 22604
imp 22605 89
all 22606
imp 22607 89
imp 22603 22608
= 20647 17
imp 22610 89
all 22611
imp 22612 89
= 20647 69
imp 22614 89
all 22615
imp 22616 89
imp 22613 22617
all 22618
* 198 574
s 22620
spec 327 22621 2533
spec 22619 20418 22622
spec 22609 22560 22623
= 22530 22599
imp 22625 89
all 22626
imp 22627 89
imp 2928 22628
spec 22629 1 2533
spec 214 132 20313
spec 329 132 13680
mp 13954 22632 2533
mp 18527 22631 22633
mp 22592 22634 2533
mp 1595 22630 22635
mp 20727 22624 22636
mp 22597 2533 22637
intro 22638
* 19380 117
s 22640
* 22599 22641
= 22530 22642
imp 22643 89
all 22644
imp 22645 89
subst 1480 1 132 2533 6022
* 851 752
s 22648
* 22649 1
= 22650 5
imp 22651 89
all 22652
imp 22653 89
* 22560 20418
= 1 22593
* 20697 1
* 1 20697
= 22657 22658
spec 66 20418 2533
spec 22659 22560 22660
refl 22561
law 22662
subst 22656 22561 22655 22661 22663
* 18360 1
= 22665 22516
imp 22666 89
all 22667
imp 22668 89
= 22650 22641
imp 22670 89
all 22671
imp 22672 89
* 22641 5
= 22650 22674
imp 22675 89
all 22676
imp 22677 89
imp 22673 22678
* 1983 785
s 22680
* 22681 1
= 22682 17
imp 22683 89
all 22684
imp 22685 89
= 22682 69
imp 22687 89
all 22688
imp 22689 89
imp 22686 22690
all 22691
spec 327 18331 2533
spec 22692 22560 22693
spec 22679 20418 22694
* 18331 17
= 22696 22560
spec 22667 17 2533
mp 22697 22698 2533
intro 22699
mp 22669 22695 22700
subst 22654 22655 22561 22664 22701
subst 22646 132 1 22647 22702
mp 22597 2533 22703
intro 22704
mp 22592 22639 22705
intro 22706
dne 22707
subst 22559 22561 22565 22591 22708
intro 22709
gen 22710
mp 22551 22554 22711
intro 22712
mp 22541 2533 22713
intro 22714
gen 22715
mp 22451 2533 22716
intro 22717
dne 22718
mp 22525 2533 22719
intro 22720
gen 22721
mp 22454 22514 22722
intro 22723
dne 22724
mp 22447 2533 22725
intro 22726
gen 22727
mp 22380 22436 22728
intro 22729
dne 22730
intro 22731
intro 22732
gen 22733
mp 22395 22432 22734
mp 22383 22387 22735
intro 22736
intro 22737
gen 22738
gen 22739
mp 505 22376 22740
intro 22741
* 17 17074
+ 22743 5
* 117 22744
s 22745
= 22746 1
* 17 17
* 5 22748
* 1 22749
+ 2701 6728
+ 22750 22751
+ 51 22752
s 411
* 22754 17074
= 1 22755
= 22755 1
+ 51 6728
+ 51 2701
* 22758 22759
+ 51 2261
* 22761 17108
= 22762 1
+ 22750 6728
+ 22759 22764
* 5 21509
+ 22766 2261
+ 17108 22767
= 22768 1
+ 2701 22764
+ 51 22770
+ 2019 22767
+ 51 22772
= 22773 294
+ 22766 1
+ 2019 22775
+ 2019 1
+ 22766 22777
= 22776 22778
+ 2259 8
+ 5 17112
= 22780 22781
all 22782
spec 34 2701 2533
spec 22783 22750 22784
spec 22779 6728 22785
refl 22771
law 22787
subst 22774 22770 22752 22786 22788
+ 17108 1
+ 51 22777
= 22790 22791
spec 3250 2701 3251
spec 22792 22764 22793
subst 22769 22771 22753 22789 22794
* 51 22759
* 6728 22759
+ 22796 22797
* 51 17108
* 2261 17108
+ 22799 22800
= 22801 1
+ 22759 22797
+ 17108 22800
= 22804 22790
= 22800 1
+ 6728 22750
+ 2261 1
+ 1 2261
= 22808 22809
spec 15 6728 2533
spec 22810 22750 22811
* 6728 2701
+ 21800 22813
* 2261 51
* 2261 2019
+ 22815 22816
= 22817 1
+ 6728 22813
+ 2261 22816
= 22820 22808
= 22816 1
* 1 22748
* 5 22823
* 5 21508
* 17 22825
= 22826 1
* 64 22748
spec 21809 22748 21810
* 59 22748
* 69 21508
* 1 21508
= 22831 22832
= 70 2701
spec 66 5 2533
spec 22834 1 22835
refl 22830
law 22837
subst 22833 59 64 22836 22838
= 1 22831
spec 6733 1 6734
spec 84 22748 22841
subst 22840 22830 22824 22842 22838
subst 22827 22830 22828 22839 22843
subst 22827 22828 22750 22829 22844
* 17 2701
* 5 22846
* 117 2019
* 17 22848
= 22849 70
= 22848 1
* 2701 17
spec 6655 17 6656
* 70 17
* 153 117
= 22855 1037
refl 22854
law 22857
subst 22856 70 2701 6631 22858
= 1 22855
spec 6667 17 6673
subst 22860 22854 22846 22861 22858
subst 22851 22854 22852 22859 22862
subst 22851 22852 22823 22853 22863
refl 22847
law 22865
subst 22850 22846 22823 22864 22866
spec 6732 2701 6735
subst 22822 22847 22824 22867 22868
subst 22822 22824 22750 22845 22869
refl 22819
law 22871
subst 22821 22813 22750 22870 22872
+ 1 22816
= 22817 22874
spec 53 6728 2533
refl 22814
law 22877
subst 22875 21800 6728 22876 22878
subst 22818 22819 22807 22873 22879
* 2261 294
+ 22815 6730
= 22881 22882
* 6529 8
* 6529 5
+ 22885 21738
= 22884 22886
all 22887
spec 74 6728 2533
spec 22888 51 22889
spec 22883 2701 22890
subst 22806 22814 22807 22880 22891
subst 22806 22807 22764 22812 22892
refl 22803
law 22894
subst 22805 22797 22764 22893 22895
+ 1 22800
= 22801 22897
= 22799 1
* 51 2701
+ 3480 22900
* 51 2019
+ 3480 22902
= 22903 1
+ 51 22900
+ 51 22902
= 22906 294
spec 56 2701 2533
refl 22905
law 22909
subst 22907 22900 2701 22908 22910
+ 1 22902
= 22903 22912
refl 22901
law 22914
subst 22913 3480 51 3485 22915
subst 22904 22905 22759 22911 22916
spec 3497 2701 3503
subst 22899 22901 22759 22917 22918
refl 22798
law 22920
subst 22898 22796 22759 22919 22921
subst 22802 22803 22765 22896 22922
* 22761 1
+ 55 6730
= 22924 22925
spec 2696 6728 2697
spec 22926 22759 22927
subst 22763 22798 22765 22923 22928
subst 22763 22765 22753 22795 22929
* 22758 464
* 22761 17074
= 22932 22924
= 17074 1
+ 2701 51
+ 1 2019
= 22777 22936
spec 15 2701 2533
spec 22937 51 22938
s 2701
= 1 17111
= 17111 1
+ 2701 0
s 22943
= 17129 198
add0 2701
law 22946
refl 22944
law 22948
subst 22945 22943 2701 22947 22949
addS 2701 0
law 22951
subst 22942 22944 22940 22950 22952
refl 22935
law 22954
subst 22941 22935 22940 22953 22955
= 17074 198
refl 464
law 22958
subst 22957 70 2701 6631 22959
subst 22934 22940 22935 22956 22960
subst 22934 22935 22759 22939 22961
refl 22931
law 22963
subst 22933 464 22759 22962 22964
* 1 17074
= 22755 22966
= 22754 1
+ 6728 51
spec 22810 51 22811
s 6728
+ 2261 51
= 1 22972
= 22972 1
+ 6728 0
s 22975
+ 2261 0
s 22977
= 22978 198
add0 6728
law 22980
refl 22976
law 22982
subst 22979 22975 6728 22981 22983
addS 6728 0
law 22985
subst 22974 22976 22971 22984 22986
refl 22969
law 22988
subst 22973 22969 22971 22987 22989
= 22754 198
refl 469
law 22992
subst 22991 69 6728 6740 22993
subst 22968 22971 22969 22990 22994
subst 22968 22969 22758 22970 22995
refl 470
law 22997
subst 22967 469 22758 22996 22998
subst 22757 22931 22760 22965 22999
subst 22757 22760 22753 22930 23000
subst 22756 470 22753 23001 22998
+ 22752 51
+ 2019 2261
+ 22766 23004
+ 23005 51
= 23006 1
+ 51 22751
+ 22750 23008
+ 22766 294
+ 51 22775
= 23010 23011
* 17 21531
+ 23013 8
+ 23013 1
+ 5 23015
= 23014 23016
all 23017
spec 34 22750 2533
spec 23018 51 23019
spec 23012 22751 23020
+ 22751 51
+ 22750 23022
+ 23004 51
+ 22766 23024
= 23025 22775
= 23024 1
+ 2701 22758
+ 2019 294
= 23029 22791
spec 22783 51 22784
spec 23030 6728 23031
+ 2701 22969
+ 2019 22972
= 23034 22777
refl 23033
law 23036
subst 23035 22969 22758 22970 23037
+ 23004 1
+ 2019 22808
= 23039 23040
+ 2259 5
+ 23042 1
= 23043 22780
all 23044
spec 23 2701 2533
spec 23045 6728 23046
spec 23041 51 23047
subst 23027 23033 23028 23038 23048
subst 23027 23028 23008 23032 23049
refl 23023
law 23051
subst 23026 23022 23008 23050 23052
+ 23005 1
+ 22766 23039
= 23054 23055
+ 23013 5
+ 23057 1
= 23058 23014
all 23059
spec 23 22750 2533
spec 23060 22751 23061
spec 23056 51 23062
subst 23007 23023 23009 23053 23063
subst 23007 23009 22753 23021 23064
s 22752
= 1 23006
+ 22752 0
s 23068
+ 23005 0
s 23070
= 23071 198
add0 22752
law 23073
refl 23069
law 23075
subst 23072 23068 22752 23074 23076
addS 22752 0
law 23078
subst 23007 23069 23066 23077 23079
refl 23003
law 23081
subst 23067 23003 23066 23080 23082
= 22746 198
= 22745 1
* 1 6728
+ 23086 5
+ 1 23087
* 17 23088
* 5 2261
+ 23090 17
+ 5 23091
* 117 23092
= 23093 1
* 17 23087
+ 70 23095
* 117 23091
+ 153 23097
= 23098 1
+ 2701 23095
+ 2019 23097
= 23101 22777
= 23097 1
* 17 23086
+ 23104 69
* 117 23090
+ 23106 411
= 23107 1
+ 22750 69
+ 22766 411
= 23110 22775
refl 23109
law 23112
subst 23111 69 6728 6740 23113
+ 1 411
= 23107 23115
= 23106 1
* 17 6728
* 1 23118
* 5 22169
= 23120 59
= 22169 1
* 6728 17
spec 6732 17 6735
* 69 17
= 22175 1037
refl 23125
law 23127
subst 23126 69 6728 6740 23128
= 1 22175
spec 6747 17 6748
subst 23130 23125 23118 23131 23128
subst 23122 23125 23123 23129 23132
subst 23122 23123 22749 23124 23133
refl 23119
law 23135
subst 23121 23118 22749 23134 23136
* 2701 6728
spec 6655 6728 6656
* 70 6728
* 153 2261
= 23141 21507
refl 23140
law 23143
subst 23142 70 2701 6631 23144
= 1 23141
spec 6667 6728 6673
subst 23146 23140 23104 23147 23144
subst 23117 23140 23138 23145 23148
subst 23117 23138 23119 23139 23149
subst 23117 23119 22750 23137 23150
refl 23105
law 23152
subst 23116 23104 22750 23151 23153
subst 23108 23109 22764 23114 23154
+ 23090 1
* 117 23156
+ 23106 316
= 23157 23158
spec 6688 23086 6689
spec 23159 5 23160
subst 23103 23105 22764 23155 23161
refl 23100
law 23163
subst 23102 23095 22764 23162 23164
+ 1 23097
= 23098 23166
refl 23096
law 23168
subst 23167 70 2701 6631 23169
subst 23099 23100 22770 23165 23170
spec 6688 1 6689
spec 8590 23087 23172
subst 23094 23096 22770 23171 23173
subst 23094 22770 22752 22786 23174
= 22745 316
= 22744 1
+ 23087 1
+ 23091 5
= 23179 1
+ 23086 13
+ 23090 8
+ 5 23156
= 23182 23183
* 17 6529
+ 23185 8
+ 23185 1
+ 5 23187
= 23186 23188
all 23189
spec 34 23086 2533
spec 23190 1 23191
spec 23184 5 23192
+ 23086 8
+ 23090 18
= 23195 23156
refl 23194
law 23197
subst 23196 8 13 2622 23198
+ 23091 1
+ 23090 25
= 23200 23201
+ 23185 5
+ 23203 1
= 23204 23186
all 23205
spec 23 23086 2533
spec 23206 5 23207
spec 23202 1 23208
subst 23180 23194 23181 23199 23209
subst 23180 23181 23088 23193 23210
= 22744 13
= 22743 1
* 5 22759
* 17 17108
= 23215 1
+ 5 23086
spec 2620 23086 2621
* 5 2701
+ 8567 23219
* 17 2019
+ 8569 23221
= 23222 1
+ 5 23219
+ 17 23221
= 23225 25
= 23221 1
* 64 17
spec 21809 17 21810
* 59 17
* 69 117
= 23231 1037
refl 23230
law 23233
subst 23232 59 64 22836 23234
= 1 23231
spec 84 17 22841
subst 23236 23230 23219 23237 23234
subst 23227 23230 23228 23235 23238
subst 23227 23228 23086 23229 23239
refl 23224
law 23241
subst 23226 23219 23086 23240 23242
+ 1 23221
= 23222 23244
refl 23220
law 23246
subst 23245 8567 5 8575 23247
subst 23223 23224 23217 23243 23248
spec 8587 2701 8593
subst 23216 23220 23217 23249 23250
subst 23216 23217 23087 23218 23251
= 22743 70
refl 465
law 23254
subst 23253 464 22759 22962 23255
subst 23213 23214 23087 23252 23256
refl 466
law 23258
subst 23212 465 23087 23257 23259
subst 23177 23178 23088 23211 23260
refl 467
law 23262
subst 23176 466 23088 23261 23263
subst 23085 23089 22752 23175 23264
refl 468
law 23266
subst 23084 467 22752 23265 23267
subst 22747 23066 23003 23083 23268
subst 22747 23003 22753 23065 23269
subst 22747 22753 470 23002 23270
gen 23271
gen 23272
gen 23273
mp 474 22742 23274
intro 23275
* 17715 5
* 18331 1
s 23278
= 23277 23279
imp 23280 89
all 23281
imp 23282 89
imp 23283 89
all 23284
imp 23285 89
= 58 257
imp 23287 89
all 23288
spec 19078 198 2533
spec 298 1 2533
mp 298 23290 23291
spec 12033 117 12038
+ 198 5
= 23294 17
spec 483 5 2533
+ 6 17
= 23297 1
+ 51 13
+ 173 5
= 1 23300
= 23300 1
+ 5438 5
= 23303 1
+ 51 18
= 23305 294
refl 3248
law 23307
subst 23306 8 13 2622 23308
spec 9703 1 9704
subst 23304 3248 23299 23309 23310
= 23300 13
refl 7
law 23313
subst 23312 6 2692 8633 23314
subst 23302 3247 23299 23311 23315
subst 23301 7 23299 23316 23314
+ 294 5
spec 3249 5 5039
= 23297 42
refl 23294
law 23321
subst 23320 198 294 5254 23322
subst 23298 23318 23299 23319 23323
subst 23298 23299 7 23317 23324
subst 23298 7 17 2533 23325
mp 23295 23296 23326
intro 23327
mp 485 23293 23328
mp 14274 23329 2533
mp 1413 23292 23330
* 19228 5
s 22665
= 23332 23333
imp 23334 89
all 23335
imp 23336 89
imp 23337 89
all 23338
imp 23339 89
* 17715 1
* 17714 17714
* 17714 23342
s 23343
= 23341 23344
imp 23345 89
all 23346
= 294 17714
imp 23348 89
all 23349
imp 23350 89
spec 409 442 2533
= 294 630
imp 23353 89
all 23354
imp 23355 89
imp 307 23356
imp 10319 23357
spec 314 173 2533
spec 23358 257 23359
mp 3861 23360 3865
mp 10567 23361 2533
mp 23351 23352 23362
* 625 752
s 23364
* 23365 5
s 22650
= 23366 23367
imp 23368 89
all 23369
imp 23370 89
imp 23371 89
all 23372
imp 23373 89
* 623 19227
* 17037 23375
+ 23376 5
* 19228 23377
= 23378 23333
imp 23379 89
all 23380
imp 23381 89
* 361 17714
* 5634 23383
+ 23384 1
spec 23372 23385 2533
* 17715 23385
* 18331 23384
s 23388
= 23387 23389
spec 23380 23384 2533
= 23378 1
* 17715 23384
+ 23393 23341
* 19228 23376
+ 23395 23332
= 23396 1
+ 23393 23344
* 19227 19227
* 19227 23399
s 23400
+ 23395 23401
= 23402 1
* 575 23384
s 23404
+ 23393 23405
* 18269 23376
s 23407
+ 23395 23408
= 23409 1
+ 17715 575
* 23411 23384
s 23412
+ 19228 18269
* 23414 23376
s 23415
* 1 23376
s 23417
= 23416 23418
= 1 18360
= 18360 1
+ 361 173
* 23422 574
s 23423
+ 623 361
* 23425 581
s 23426
= 23427 1
+ 17714 575
s 23429
= 1 23414
+ 19228 1
+ 19227 1
s 23433
= 23432 23434
spec 11 17714 2533
spec 23435 575 23436
refl 23411
law 23438
subst 23431 23411 23430 23437 23439
= 23427 198
* 23425 1
+ 633 366
= 23442 23443
+ 625 5
* 23445 1
+ 19814 59
= 23446 23447
all 23448
spec 80 361 2533
spec 23449 173 23450
spec 23444 574 23451
refl 23424
law 23453
subst 23441 23423 23429 23452 23454
subst 23428 23430 23411 23440 23455
s 11541
= 18360 23457
+ 361 17
s 23459
= 1 23425
addS 361 17
law 23462
refl 23422
law 23464
subst 23461 23422 23460 23463 23465
= 625 198
+ 623 117
= 1 23468
refl 23459
law 23470
subst 23469 23459 132 2533 23471
refl 623
law 23473
subst 23467 132 23459 23472 23474
subst 2703 23460 23422 23466 23475
refl 18331
law 23477
subst 23458 623 23422 23476 23478
subst 23421 23424 23411 23456 23479
subst 23420 18331 23411 23480 23478
refl 23413
law 23482
subst 23419 23411 18331 23481 23483
+ 23393 23404
s 23485
+ 23395 23407
s 23487
= 23488 198
= 1 23415
* 23414 1
* 19228 1
* 18269 1
+ 23492 23493
= 23491 23494
+ 23365 5
* 23496 1
* 23365 1
+ 23498 59
= 23497 23499
all 23500
spec 80 17715 2533
spec 23501 575 23502
spec 23495 23384 23503
refl 23412
law 23505
subst 23490 23412 23485 23504 23506
refl 23486
law 23508
subst 23489 23485 23412 23507 23509
addS 23393 23404
law 23511
subst 23410 23486 23413 23510 23512
subst 23410 23413 23389 23484 23513
+ 23395 198
= 23402 23515
= 1 23407
= 23407 1
* 173 5634
* 574 23383
* 23519 23520
* 581 23375
* 1 23522
= 23523 23400
* 361 17037
= 1 23525
= 23525 1
* 361 12952
* 361 17
* 623 23529
= 23530 633
refl 23528
law 23532
subst 23531 12952 574 2533 23533
+ 23090 2019
+ 6728 23535
+ 5 23536
= 1 23530
= 23530 1
+ 5 6728
* 4051 23540
* 2668 21511
= 23542 1
+ 23540 23535
+ 21511 1
+ 17 22808
= 23545 23546
spec 2660 6728 2661
spec 23547 23535 23548
* 51 23540
* 117 23540
+ 23550 23551
* 51 21511
* 132 21511
+ 23553 23554
= 23555 1
+ 23540 23551
+ 21511 23554
= 23558 23545
= 23554 1
+ 2019 23090
spec 17114 23090 17115
* 117 6728
+ 153 23563
* 132 2261
+ 151 23565
= 23566 1
+ 2019 23563
+ 2259 23565
= 23569 17112
= 23565 1
* 5 411
* 17 1586
= 23573 70
refl 23572
law 23575
subst 23574 411 2261 6872 23576
* 2019 17
* 2259 1
* 17 1560
= 23579 23580
spec 6733 117 6734
spec 23581 17 23582
* 153 17
* 151 117
= 23585 1037
refl 23584
law 23587
subst 23586 153 2019 17118 23588
= 1 23585
* 151 1
* 132 70
= 23591 23592
spec 15835 5 15836
spec 23593 17 23594
subst 23590 23584 23563 23595 23588
subst 23571 23584 23578 23589 23596
subst 23571 23578 23572 23583 23597
subst 23571 23572 23090 23577 23598
refl 23568
law 23600
subst 23570 23563 23090 23599 23601
+ 1 23565
= 23566 23603
refl 23564
law 23605
subst 23604 153 2019 17118 23606
subst 23567 23568 23561 23602 23607
* 132 25
+ 151 1560
= 23609 23610
* 257 8
+ 1640 1643
= 23612 23613
all 23614
spec 74 117 2533
spec 23615 5 23616
spec 23611 6728 23617
subst 23560 23564 23561 23608 23618
subst 23560 23561 23535 23562 23619
refl 23557
law 23621
subst 23559 23551 23535 23620 23622
+ 1 23554
= 23555 23624
= 23553 1
* 51 6728
+ 223 23627
+ 2674 22248
= 23629 1
+ 5 23627
+ 17 22248
= 23632 25
spec 56 6728 2533
refl 23631
law 23635
subst 23633 23627 6728 23634 23636
+ 1 22248
= 23629 23638
refl 23628
law 23640
subst 23639 223 5 2684 23641
subst 23630 23631 23540 23637 23642
spec 22268 6728 22269
subst 23626 23628 23540 23643 23644
refl 23552
law 23646
subst 23625 23550 23540 23645 23647
subst 23556 23557 23544 23623 23648
spec 17274 23540 17275
subst 23543 23552 23544 23649 23650
subst 23543 23544 23537 23549 23651
* 4051 12952
* 2668 23529
= 23654 17272
= 23529 1
* 5438 5
* 4051 17
= 23658 1
+ 223 69
+ 2674 411
= 23661 1
+ 5 69
+ 17 411
= 23664 25
refl 23663
law 23666
subst 23665 69 6728 6740 23667
= 23661 23115
refl 23660
law 23670
subst 23669 223 5 2684 23671
subst 23662 23663 23540 23668 23672
= 22334 22336
spec 2696 17 2697
spec 23674 5 23675
subst 23659 23660 23540 23673 23676
= 23529 2701
refl 12952
law 23679
subst 23678 173 5438 7439 23680
subst 23656 23657 23540 23677 23681
refl 23653
law 23683
subst 23655 12952 23540 23682 23684
* 1 23529
= 23530 23686
subst 23687 361 4051 5292 23533
subst 23539 23653 23541 23685 23688
subst 23539 23541 23537 23652 23689
subst 23538 23528 23537 23690 23533
* 5438 17251
+ 17 2259
* 4051 23693
= 23694 1
+ 6728 23090
+ 17251 23696
+ 2261 23185
+ 23693 23698
= 23699 1
+ 2019 23696
+ 5 23701
+ 2259 23698
+ 17 23703
= 23704 25
= 23703 1
+ 6728 23561
+ 2259 23185
+ 2261 23708
= 23709 22808
refl 23707
law 23711
subst 23710 23561 23535 23562 23712
+ 2259 22808
+ 2261 17112
= 23714 23715
+ 859 8
+ 5 6776
= 23717 23718
all 23719
spec 34 2019 2533
spec 23720 6728 23721
spec 23716 23090 23722
subst 23706 23707 23536 23713 23723
refl 23702
law 23725
subst 23705 23701 23536 23724 23726
+ 23693 1
+ 17 17112
= 23728 23729
spec 2660 2019 2661
spec 23730 23696 23731
subst 23700 23702 23537 23727 23732
* 51 17251
* 17 17251
+ 23734 23735
* 51 23693
* 117 23693
+ 23737 23738
= 23739 1
+ 17251 23735
+ 23693 23738
= 23742 23728
= 23738 1
+ 69 23221
* 117 2259
+ 411 23746
= 23747 1
+ 6728 23221
+ 2261 23746
= 23750 22808
= 23746 1
* 6728 117
spec 6732 117 6735
* 411 132
= 23755 6869
refl 23231
law 23757
subst 23756 69 6728 6740 23758
= 1 23755
spec 6747 117 6748
subst 23760 23231 23221 23761 23758
subst 23752 23231 23753 23759 23762
subst 23752 23753 23090 23754 23763
refl 23749
law 23765
subst 23751 23221 23090 23764 23766
+ 1 23746
= 23747 23768
refl 23745
law 23770
subst 23769 69 6728 6740 23771
subst 23748 23749 23696 23767 23772
* 117 25
+ 411 316
= 23774 23775
spec 6688 5 6689
spec 23776 2019 23777
subst 23744 23745 23696 23773 23778
refl 23741
law 23780
subst 23743 23735 23696 23779 23781
+ 1 23738
= 23739 23783
= 23737 1
+ 223 22902
* 51 2259
+ 2674 23787
= 23788 1
+ 5 22902
+ 17 23787
= 23791 25
spec 56 2019 2533
refl 23790
law 23794
subst 23792 22902 2019 23793 23795
+ 1 23787
= 23788 23797
refl 23786
law 23799
subst 23798 223 5 2684 23800
subst 23789 23790 17251 23796 23801
spec 22268 2019 22269
subst 23785 23786 17251 23802 23803
refl 23736
law 23805
subst 23784 23734 17251 23804 23806
subst 23740 23741 23697 23782 23807
spec 23674 17251 23675
subst 23695 23736 23697 23808 23809
subst 23695 23697 23537 23733 23810
* 5438 5634
* 4051 17037
= 23813 22334
refl 23812
law 23815
subst 23814 5634 17251 17282 23816
* 1 17037
= 23525 23818
refl 23519
law 23820
subst 23819 173 5438 7439 23821
subst 23527 23812 23692 23817 23822
subst 23527 23692 23537 23811 23823
subst 23527 23537 23528 23691 23824
subst 23527 23528 17714 23534 23825
subst 23526 23519 17714 23826 23821
* 19227 1
= 23828 23400
= 1 23522
= 23522 1
* 574 361
* 23832 17714
* 581 623
* 23834 19227
* 1 19227
= 23835 23836
= 6312 11541
spec 66 574 2533
spec 23838 361 23839
refl 23833
law 23841
subst 23837 23832 17714 23840 23842
= 1 23835
* 23834 1
* 581 633
= 23845 23846
* 6340 1
* 752 59
= 23848 23849
all 23850
spec 86 574 2533
spec 23851 361 23852
spec 23847 17714 23853
subst 23844 23833 23520 23854 23842
subst 23831 23833 23342 23843 23855
refl 23520
law 23857
subst 23830 23520 23342 23856 23858
refl 23343
law 23860
subst 23829 23342 23520 23859 23861
subst 23524 17714 23519 23827 23862
* 17037 1
* 18269 23864
* 23525 6312
= 23865 23866
* 18315 59
* 630 6342
= 23868 23869
all 23870
* 2591 59
* 1010 70
= 23872 23873
all 23874
all 23875
spec 417 173 2533
spec 23876 574 23877
spec 23871 5634 23878
spec 23867 23383 23879
subst 23518 23521 23343 23863 23880
refl 23404
law 23882
subst 23517 23404 23343 23881 23883
refl 23398
law 23885
subst 23516 23343 23404 23884 23886
subst 23403 23406 23389 23514 23887
+ 23395 1
= 23396 23889
refl 23394
law 23891
subst 23890 23341 23344 2533 23892
subst 23397 23398 23389 23888 23893
+ 23376 1
* 19228 23895
+ 23395 23492
= 23896 23897
* 23365 8
+ 23366 23498
= 23899 23900
all 23901
spec 74 17715 2533
spec 23902 23384 23903
spec 23898 1 23904
subst 23392 23394 23389 23894 23905
mp 23390 23391 23906
intro 23907
mp 23382 23386 23908
intro 23909
mp 23374 2533 23910
intro 23911
gen 23912
mp 23347 23363 23913
intro 23914
dne 23915
mp 23340 2533 23916
intro 23917
gen 23918
mp 23289 23331 23919
intro 23920
dne 23921
mp 23286 2533 23922
intro 23923
gen 23924
mp 440 2533 23925
intro 23926
dne 23927
intro 23928
intro 23929
intro 23930
intro 23931
gen 23932
gen 23933
gen 23934
gen 23935
mp 463 23276 23936
intro 23937
* 1586 69
= 23939 1
* 117 83
* 117 69
* 132 23942
= 23943 1
* 117 21808
* 151 153
= 1 23946
spec 23593 70 23594
refl 413
law 23949
subst 23947 413 23945 23948 23950
= 23943 1560
= 23942 1
* 17 153
= 1 23954
= 23954 1
= 23954 70
refl 21808
law 23958
subst 23957 70 2701 6631 23959
subst 23956 23219 23086 23240 23960
subst 23955 21808 23086 23961 23959
* 17 64
= 23563 1
* 1 69
= 23572 59
refl 23965
law 23967
subst 23966 69 6728 6740 23968
* 2701 5
spec 6655 5 6656
* 70 5
= 23584 2701
refl 23972
law 23974
subst 23973 70 2701 6631 23975
= 1 23584
spec 6667 5 6673
subst 23977 23972 23963 23978 23975
subst 23964 23972 23970 23976 23979
subst 23964 23970 23965 23971 23980
subst 23964 23965 23086 23969 23981
= 23942 316
refl 83
law 23984
subst 23983 59 64 22836 23985
subst 23953 23963 23086 23982 23986
subst 23953 23086 21808 23962 23987
refl 23941
law 23989
subst 23952 83 21808 23988 23990
subst 23944 23945 413 23951 23991
spec 22184 59 22185
subst 23940 23941 413 23992 23993
gen 23994
gen 23995
gen 23996
gen 23997
mp 418 23938 23998
intro 23999
* 17 22748
s 24001
= 12955 24002
imp 24003 89
all 24004
imp 24005 89
s 59
* 6 24007
= 24008 404
spec 24004 24007 2533
s 64
* 198 24011
* 1 1
* 1 24013
s 24014
= 24012 24015
* 6 5
s 24017
* 17949 24018
= 24019 1
+ 24013 24014
+ 24013 24021
+ 24013 24022
+ 1 24023
+ 1 24024
+ 1 24025
+ 51 24026
+ 51 24027
* 198 198
* 198 24029
s 24030
* 6 6
* 6 24032
s 24033
= 1 24034
= 24034 1
+ 24027 51
+ 402 403
+ 402 24038
+ 402 24039
+ 5 24040
+ 5 24041
+ 5 24042
+ 51 24043
+ 24044 51
= 24045 1
+ 24026 51
+ 51 24047
+ 24043 51
+ 51 24049
= 24050 294
= 24049 1
+ 51 24025
+ 1 24053
spec 4155 24025 4157
+ 24025 51
+ 1 24056
+ 24042 51
+ 5 24058
= 24059 8
= 24058 1
+ 51 24024
+ 1 24062
spec 4155 24024 4157
+ 24024 51
+ 1 24065
+ 24041 51
+ 5 24067
= 24068 8
= 24067 1
+ 51 24023
+ 1 24071
spec 4155 24023 4157
+ 24023 51
+ 1 24074
+ 24040 51
+ 5 24076
= 24077 8
= 24076 1
+ 51 24022
+ 24013 24080
+ 402 294
+ 402 1
+ 51 24083
= 24082 24084
+ 22748 8
+ 22748 1
+ 5 24087
= 24086 24088
all 24089
spec 34 24013 2533
spec 24090 51 24091
spec 24085 24022 24092
+ 24022 51
+ 24013 24094
+ 24039 51
+ 402 24096
= 24097 24083
= 24096 1
+ 51 24021
+ 24013 24100
spec 24085 24021 24092
+ 24021 51
+ 24013 24103
+ 24038 51
+ 402 24105
= 24106 24083
= 24105 1
+ 51 24014
+ 24013 24109
spec 24085 24014 24092
+ 24014 51
+ 24013 24112
+ 403 51
+ 402 24114
= 24115 24083
+ 403 1
+ 1 403
= 24117 24118
spec 15 24014 2533
spec 24119 51 24120
refl 24113
law 24122
subst 24116 24112 24109 24121 24123
+ 24038 1
+ 402 24117
= 24125 24126
+ 22748 5
+ 24128 1
= 24129 24086
all 24130
spec 23 24013 2533
spec 24131 24014 24132
spec 24127 51 24133
subst 24108 24113 24110 24124 24134
subst 24108 24110 24100 24111 24135
refl 24104
law 24137
subst 24107 24103 24100 24136 24138
+ 24039 1
+ 402 24125
= 24140 24141
spec 24131 24021 24132
spec 24142 51 24143
subst 24099 24104 24101 24139 24144
subst 24099 24101 24080 24102 24145
refl 24095
law 24147
subst 24098 24094 24080 24146 24148
+ 24040 1
+ 402 24140
= 24150 24151
spec 24131 24022 24132
spec 24152 51 24153
subst 24079 24095 24081 24149 24154
subst 24079 24081 24071 24093 24155
refl 24075
law 24157
subst 24078 24074 24071 24156 24158
+ 24041 1
+ 5 24150
= 24160 24161
spec 22 24023 2605
spec 24162 51 24163
subst 24070 24075 24072 24159 24164
subst 24070 24072 24062 24073 24165
refl 24066
law 24167
subst 24069 24065 24062 24166 24168
+ 24042 1
+ 5 24160
= 24170 24171
spec 22 24024 2605
spec 24172 51 24173
subst 24061 24066 24063 24169 24174
subst 24061 24063 24053 24064 24175
refl 24057
law 24177
subst 24060 24056 24053 24176 24178
+ 24043 1
+ 5 24170
= 24180 24181
spec 22 24025 2605
spec 24182 51 24183
subst 24052 24057 24054 24179 24184
subst 24052 24054 24027 24055 24185
refl 24048
law 24187
subst 24051 24047 24027 24186 24188
+ 24044 1
+ 51 24180
= 24190 24191
spec 3250 24026 3251
spec 24192 51 24193
subst 24046 24048 24028 24189 24194
s 24027
= 1 24045
+ 24027 0
s 24198
+ 24044 0
s 24200
= 24201 198
add0 24027
law 24203
refl 24199
law 24205
subst 24202 24198 24027 24204 24206
addS 24027 0
law 24208
subst 24046 24199 24196 24207 24209
refl 24037
law 24211
subst 24197 24037 24196 24210 24212
= 24034 198
= 24033 1
+ 1 24013
+ 1 24216
+ 51 24217
* 294 24218
+ 5 402
+ 5 24220
+ 51 24221
* 2692 24222
= 24223 1
+ 1 24022
+ 24218 24225
+ 5 24039
+ 24222 24227
= 24228 1
+ 24217 24225
+ 51 24230
+ 24221 24227
+ 51 24232
= 24233 294
= 24232 1
+ 24216 24225
+ 1 24236
+ 24220 24227
+ 5 24238
= 24239 8
= 24238 1
+ 24013 24225
+ 1 24242
+ 402 24227
+ 5 24244
= 24245 8
+ 402 8
+ 5 24083
= 24247 24248
spec 24090 1 24091
spec 24249 24022 24250
refl 24243
law 24252
subst 24246 24242 24024 24251 24253
+ 24220 1
= 24255 24248
spec 22 24013 2605
spec 24256 24225 24257
subst 24241 24243 24025 24254 24258
refl 24237
law 24260
subst 24240 24236 24025 24259 24261
+ 24221 1
+ 5 24255
= 24263 24264
spec 22 24216 2605
spec 24265 24225 24266
subst 24235 24237 24026 24262 24267
refl 24231
law 24269
subst 24234 24230 24026 24268 24270
+ 24222 1
+ 51 24263
= 24272 24273
spec 3250 24217 3251
spec 24274 24225 24275
subst 24229 24231 24027 24271 24276
* 51 24218
* 1 24218
+ 24278 24279
* 51 24222
* 5 24222
+ 24281 24282
= 24283 1
+ 24218 24279
+ 24222 24282
= 24286 24272
= 24282 1
* 1 24217
+ 52 24289
* 5 24221
+ 8567 24291
= 24292 1
+ 1 24289
+ 5 24291
= 24295 8
= 24291 1
* 1 24216
+ 24013 24298
* 5 24220
+ 402 24300
= 24301 24083
* 5 8
+ 402 59
= 24303 24304
spec 73 1 9261
spec 24305 24013 24306
refl 24299
law 24308
subst 24302 24298 24021 24307 24309
spec 24305 24216 24306
subst 24297 24299 24022 24310 24311
refl 24294
law 24313
subst 24296 24289 24022 24312 24314
+ 1 24291
= 24292 24316
refl 24290
law 24318
subst 24317 52 1 9248 24319
subst 24293 24294 24225 24315 24320
spec 9260 24217 9262
subst 24288 24290 24225 24321 24322
refl 24285
law 24324
subst 24287 24279 24225 24323 24325
+ 1 24282
= 24283 24327
= 24281 1
* 51 24217
+ 3480 24330
* 51 24221
+ 3480 24332
= 24333 1
+ 51 24330
+ 51 24332
= 24336 294
= 24332 1
* 51 24216
+ 55 24339
* 51 24220
+ 223 24341
= 24342 1
+ 1 24339
+ 5 24341
= 24345 8
= 24341 1
* 51 24013
+ 55 24348
* 51 402
+ 223 24350
= 24351 1
+ 1 24348
+ 5 24350
= 24354 8
spec 56 24013 2533
refl 24353
law 24357
subst 24355 24348 24013 24356 24358
+ 1 24350
= 24351 24360
refl 24349
law 24362
subst 24361 55 1 4929 24363
subst 24352 24353 24216 24359 24364
spec 3501 1 3502
spec 3500 24013 24366
subst 24347 24349 24216 24365 24367
refl 24344
law 24369
subst 24346 24339 24216 24368 24370
+ 1 24341
= 24342 24372
refl 24340
law 24374
subst 24373 55 1 4929 24375
subst 24343 24344 24217 24371 24376
spec 3500 24216 24366
subst 24338 24340 24217 24377 24378
refl 24335
law 24380
subst 24337 24330 24217 24379 24381
+ 1 24332
= 24333 24383
refl 24331
law 24385
subst 24384 3480 51 3485 24386
subst 24334 24335 24218 24382 24387
spec 3497 24217 3503
subst 24329 24331 24218 24388 24389
refl 24280
law 24391
subst 24328 24278 24218 24390 24392
subst 24284 24285 24226 24326 24393
spec 2695 24218 9274
subst 24224 24280 24226 24394 24395
subst 24224 24226 24027 24277 24396
* 294 24029
* 2692 24032
= 24399 2693
= 24032 1
* 294 294
* 2692 2692
= 24403 1
+ 294 24216
spec 3249 24216 5039
* 1 294
+ 3495 24407
* 5 2692
+ 5044 24409
= 24410 1
+ 294 24407
+ 2692 24409
= 24413 3247
= 24409 1
+ 52 24013
+ 8567 402
+ 1 402
= 24417 24418
refl 24416
law 24420
subst 24419 52 1 9248 24421
spec 9260 1 9262
subst 24415 24416 24216 24422 24423
refl 24412
law 24425
subst 24414 24407 24216 24424 24426
+ 1 24409
= 24410 24428
refl 24408
law 24430
subst 24429 3495 294 5148 24431
subst 24411 24412 24405 24427 24432
spec 2695 294 9274
subst 24404 24408 24405 24433 24434
subst 24404 24405 24218 24406 24435
* 294 198
* 2692 6
= 24438 2693
refl 24437
law 24440
subst 24439 198 294 5254 24441
= 24032 5258
refl 24029
law 24444
subst 24443 198 294 5254 24445
subst 24401 24437 24402 24442 24446
subst 24401 24402 24218 24436 24447
refl 24398
law 24449
subst 24400 24029 24218 24448 24450
* 1 24032
= 24033 24452
refl 24030
law 24454
subst 24453 198 294 5254 24455
subst 24215 24398 24219 24451 24456
subst 24215 24219 24027 24397 24457
refl 24031
law 24459
subst 24214 24030 24027 24458 24460
subst 24036 24196 24037 24213 24461
subst 24036 24037 24028 24195 24462
subst 24035 24031 24028 24463 24460
+ 51 24216
* 3245 24465
+ 51 24220
* 4646 24467
= 24468 1
+ 1 24225
+ 51 24470
+ 24465 24471
+ 5 24227
+ 51 24473
+ 24467 24474
= 24475 1
+ 24216 24471
+ 51 24477
+ 24220 24474
+ 51 24479
= 24480 294
= 24479 1
+ 24013 24471
+ 1 24483
+ 402 24474
+ 5 24485
= 24486 8
= 24485 1
+ 24013 24470
+ 51 24489
+ 402 24473
+ 51 24491
= 24492 294
= 24491 1
spec 24249 24225 24250
subst 24494 24243 24025 24254 24495
refl 24490
law 24497
subst 24493 24489 24025 24496 24498
spec 24085 24470 24092
subst 24488 24490 24053 24499 24500
refl 24484
law 24502
subst 24487 24483 24053 24501 24503
spec 24256 24471 24257
subst 24482 24484 24054 24504 24505
subst 24482 24054 24027 24055 24506
refl 24478
law 24508
subst 24481 24477 24027 24507 24509
+ 24467 1
+ 51 24255
= 24511 24512
spec 3250 24216 3251
spec 24513 24471 24514
subst 24476 24478 24028 24510 24515
* 51 24465
* 294 24465
+ 24517 24518
* 51 24467
* 2692 24467
+ 24520 24521
= 24522 1
+ 24465 24518
+ 24467 24521
= 24525 24511
= 24521 1
+ 1 24021
+ 24465 24528
+ 5 24038
+ 24467 24530
= 24531 1
+ 24216 24528
+ 51 24533
+ 24220 24530
+ 51 24535
= 24536 294
= 24535 1
+ 24013 24528
+ 1 24539
+ 402 24530
+ 5 24541
= 24542 8
spec 24249 24021 24250
refl 24540
law 24545
subst 24543 24539 24225 24544 24546
spec 24256 24528 24257
subst 24538 24540 24470 24547 24548
refl 24534
law 24550
subst 24537 24533 24470 24549 24551
spec 24513 24528 24514
subst 24532 24534 24471 24552 24553
* 1 24465
+ 24517 24555
* 5 24467
+ 24520 24557
= 24558 1
+ 24465 24555
+ 24467 24557
= 24561 24511
= 24557 1
+ 52 24298
+ 8567 24300
= 24565 1
+ 1 24298
+ 5 24300
= 24568 8
refl 24567
law 24570
subst 24569 24298 24021 24307 24571
+ 1 24300
= 24565 24573
refl 24564
law 24575
subst 24574 52 1 9248 24576
subst 24566 24567 24528 24572 24577
spec 9260 24216 9262
subst 24563 24564 24528 24578 24579
refl 24560
law 24581
subst 24562 24555 24528 24580 24582
+ 1 24557
= 24558 24584
= 24520 1
+ 3480 24339
+ 3480 24341
= 24588 1
+ 51 24339
+ 51 24341
= 24591 294
refl 24590
law 24593
subst 24592 24339 24216 24368 24594
= 24588 24372
refl 24587
law 24597
subst 24596 3480 51 3485 24598
subst 24589 24590 24465 24595 24599
spec 3497 24216 3503
subst 24586 24587 24465 24600 24601
refl 24556
law 24603
subst 24585 24517 24465 24602 24604
subst 24559 24560 24529 24583 24605
spec 2695 24465 9274
subst 24527 24556 24529 24606 24607
subst 24527 24529 24471 24554 24608
refl 24524
law 24610
subst 24526 24518 24471 24609 24611
+ 1 24521
= 24522 24613
refl 24519
law 24615
subst 24614 24517 24465 24602 24616
subst 24523 24524 24472 24612 24617
* 4646 1
+ 55 2693
= 24619 24620
spec 2696 294 2697
spec 24621 24465 24622
subst 24469 24519 24472 24618 24623
subst 24469 24472 24028 24516 24624
* 198 1
s 24626
* 3245 24627
* 4646 24018
= 24629 24619
= 24018 1
+ 24216 51
+ 24220 51
= 24633 1
+ 51 24013
+ 1 24635
spec 4155 24013 4157
+ 24013 51
+ 1 24638
+ 402 51
+ 5 24640
= 24641 8
= 24083 24418
spec 15 24013 2533
spec 24643 51 24644
refl 24639
law 24646
subst 24642 24638 24635 24645 24647
spec 24256 51 24257
subst 24634 24639 24636 24648 24649
subst 24634 24636 24465 24637 24650
s 24216
= 1 24633
+ 24216 0
s 24654
+ 24220 0
s 24656
= 24657 198
add0 24216
law 24659
refl 24655
law 24661
subst 24658 24654 24216 24660 24662
addS 24216 0
law 24664
subst 24634 24655 24652 24663 24665
refl 24632
law 24667
subst 24653 24632 24652 24666 24668
= 24018 198
= 24017 1
* 294 1
* 2692 5
= 24673 1
+ 55 24013
+ 223 402
= 24676 24418
refl 24675
law 24678
subst 24677 55 1 4929 24679
spec 2695 1 9274
subst 24674 24675 24216 24680 24681
= 24017 64
refl 24626
law 24684
subst 24683 198 294 5254 24685
subst 24671 24672 24216 24682 24686
refl 24627
law 24688
subst 24670 24626 24216 24687 24689
subst 24631 24652 24632 24669 24690
subst 24631 24632 24465 24651 24691
refl 24628
law 24693
subst 24630 24627 24465 24692 24694
* 1 24018
= 24019 24696
s 198
= 17949 1
+ 294 51
+ 2692 51
= 24701 1
spec 3249 51 5039
subst 24702 4757 3245 4765 24703
s 294
= 1 24701
+ 294 0
s 24707
+ 2692 0
s 24709
= 24710 198
add0 294
law 24712
refl 24708
law 24714
subst 24711 24707 294 24713 24715
addS 294 0
law 24717
subst 24702 24708 24705 24716 24718
refl 24700
law 24720
subst 24706 24700 24705 24719 24721
= 17949 198
refl 24698
law 24724
subst 24723 198 294 5254 24725
subst 24699 24705 24700 24722 24726
subst 24699 24700 3245 24704 24727
* 24698 24627
refl 24729
law 24730
subst 24697 24698 3245 24728 24731
subst 24020 24628 24466 24695 24732
subst 24020 24466 24028 24625 24733
subst 24020 24028 24031 24464 24734
subst 24016 198 5 13919 24735
mp 24009 24010 24736
intro 24737
mp 24006 2533 24738
intro 24739
gen 24740
mp 201 13912 24741
intro 24742
dne 24743
intro 24744
gen 24745
mp 410 24000 24746
intro 24747
spec 203 1 2533
mp 197 24749 13771
intro 24750
gen 24751
mp 401 24748 24752
intro 24753
imp 388 89
all 24755
= 19615 17
imp 24757 89
all 24758
imp 24759 89
imp 24760 89
imp 678 24761
imp 24762 89
imp 24763 89
all 24764
imp 24765 89
* 198 5
spec 378 24767 2533
spec 24766 17 24768
imp 686 89
all 24770
imp 24771 89
spec 24770 1 2533
imp 19622 686
* 443 1
+ 24775 5
= 24776 574
imp 24777 89
all 24778
imp 24779 89
imp 24780 89
imp 17455 24781
imp 24782 89
imp 24783 17464
all 24784
= 381 581
imp 24786 89
all 24787
imp 24788 89
imp 24789 89
imp 247 24790
imp 24791 89
= 581 249
imp 24793 89
all 24794
imp 24795 89
imp 24796 89
imp 247 24797
imp 24798 89
imp 24792 24799
all 24800
all 24801
spec 392 117 2533
spec 24802 17 24803
spec 24785 5 24804
spec 24774 1 24805
mp 388 24806 2533
mp 256 24773 24807
intro 24808
mp 24772 2533 24809
intro 24810
gen 24811
mp 24756 24769 24812
intro 24813
dne 24814
gen 24815
gen 24816
gen 24817
mp 399 24754 24818
intro 24819
mp 387 2533 19761
intro 24821
dne 24822
mp 247 2533 24823
mp 385 2533 2533
intro 24825
intro 24826
mp 387 2533 24827
intro 24828
dne 24829
spec 526 1 2533
= 1 19774
subst 24832 381 132 2533 19782
subst 10849 381 249 19783 24833
mp 250 24831 24834
intro 24835
mp 528 2533 24836
intro 24837
gen 24838
mp 384 24830 24839
intro 24840
dne 24841
mp 253 24824 24842
intro 24843
intro 24844
gen 24845
gen 24846
gen 24847
gen 24848
mp 393 24820 24849
intro 24850
= 367 173
imp 24852 89
all 24853
imp 24854 89
imp 24855 89
imp 365 24856
imp 24857 89
imp 24858 89
all 24859
imp 24860 89
imp 377 24861
all 24862
= 13924 0
imp 24864 89
all 24865
imp 24866 89
imp 24867 89
imp 13923 24868
imp 24869 89
imp 24870 89
all 24871
imp 24872 89
ind 377
+ 58 0
= 24875 0
imp 24876 89
all 24877
imp 24878 89
imp 24879 89
imp 298 24880
imp 24881 89
spec 24871 0 2533
mp 298 2533 23291
* 198 0
+ 24885 0
= 24886 0
spec 24877 0 2533
* 6 0
+ 24889 0
= 24890 1
mul0 198
law 24892
add0 24885
law 24894
subst 24891 24885 0 24893 24895
mp 24887 24888 24896
intro 24897
mp 24879 24884 24898
intro 24899
mp 24882 24883 24900
intro 24901
mp 24873 24874 24902
+ 633 5
= 24904 361
imp 24905 89
all 24906
imp 24907 89
imp 24908 89
imp 13939 24909
imp 24910 89
imp 24911 89
all 24912
imp 24913 89
mp 371 2533 2533
intro 24915
intro 24916
mp 373 2533 24917
intro 24918
dne 24919
+ 19814 5
= 24921 623
imp 24922 89
all 24923
imp 24924 89
imp 24925 89
imp 13954 24926
imp 24927 89
imp 24928 89
all 24929
imp 24930 89
= 6 361
imp 24932 89
= 14425 623
imp 24934 89
all 24935
imp 24936 89
+ 633 173
= 24938 361
imp 24939 89
all 24940
imp 24941 89
imp 24942 89
imp 24937 24943
imp 24944 89
spec 24929 6 2533
imp 8357 89
imp 24947 14440
imp 9837 24948
spec 215 6 2533
spec 24949 361 24950
mp 18964 24951 2533
mp 24933 24952 2533
mp 24937 2533 24953
+ 366 6
= 24955 173
spec 24940 1 2533
+ 630 173
= 24958 1
s 367
s 19804
= 24961 198
refl 24960
law 24963
subst 24962 367 17 2533 24964
addS 366 5
law 24966
subst 24959 24960 173 24965 24967
mp 24956 24957 24968
intro 24969
mp 24942 24954 24970
intro 24971
mp 24945 24946 24972
intro 24973
mp 24931 2533 24974
intro 24975
+ 633 0
= 24977 361
imp 24978 89
all 24979
imp 24980 89
imp 24981 89
imp 10319 24982
imp 24983 89
spec 24929 0 2533
spec 298 117 2533
mp 10319 2533 24986
* 361 198
+ 24988 0
= 24989 173
spec 24979 198 2533
+ 20222 0
= 24992 1
+ 366 361
= 20068 1
+ 64 1
+ 64 173
= 24996 24997
= 1 173
refl 6
law 25000
subst 24999 6 361 2533 25001
subst 5274 361 6 25002 5294
+ 58 6
refl 25004
law 25005
subst 24998 6 361 25003 25006
subst 24995 24955 173 24968 25007
mulS 361 1
law 25009
add0 24988
law 25011
subst 24993 24988 24994 25010 25012
subst 24993 24994 173 25008 25013
mp 24990 24991 25014
intro 25015
mp 24981 24987 25016
intro 25017
mp 24984 24985 25018
intro 25019
mp 24931 2533 25020
intro 25021
mp 24933 24976 25022
intro 25023
dne 25024
mp 24931 2533 25025
intro 25026
gen 25027
mp 370 24920 25028
intro 25029
dne 25030
intro 25031
mp 373 2533 19960
intro 25033
dne 25034
mp 365 25032 25035
mp 24914 2533 25036
intro 25037
gen 25038
mp 376 2533 25039
intro 25040
dne 25041
intro 25042
gen 25043
mp 24863 24903 25044
gen 25045
mp 379 24851 25046
intro 25047
= 8 361
imp 25049 89
all 25050
imp 25051 89
imp 25052 346
imp 307 25053
all 25054
imp 25055 350
imp 25056 89
imp 25057 89
imp 307 25058
imp 25059 89
imp 25060 89
all 25061
imp 25062 89
imp 358 25063
all 25064
imp 1525 346
imp 307 25066
all 25067
imp 25068 205
imp 25069 89
imp 25070 89
imp 307 25071
imp 25072 89
imp 25073 89
all 25074
imp 25075 89
ind 358
= 59 173
imp 25078 89
all 25079
imp 25080 89
imp 1525 25081
imp 307 25082
all 25083
imp 107 89
imp 25084 25085
imp 25086 89
imp 25087 89
imp 298 25088
imp 25089 89
spec 25074 198 2533
= 294 0
imp 25092 89
all 25093
imp 25094 89
spec 186 0 2533
spec 10328 1 10329
spec 10327 0 25097
mp 307 25098 2533
mp 1525 25099 2533
mp 25095 25096 25100
intro 25101
dne 25102
intro 25103
intro 25104
gen 25105
mp 25084 2533 25106
mp 107 25107 19597
intro 25108
mp 25087 24884 25109
intro 25110
mp 25090 25091 25111
intro 25112
mp 25076 25077 25113
= 8 623
imp 25115 89
all 25116
imp 25117 89
imp 25118 346
imp 307 25119
all 25120
imp 25121 14276
imp 25122 89
imp 25123 89
imp 307 25124
imp 25125 89
imp 25126 89
all 25127
imp 25128 89
* 5 173
= 294 25130
imp 25131 89
all 25132
imp 25133 89
* 17 361
= 59 25135
imp 25136 89
all 25137
imp 25138 89
imp 25052 25139
imp 307 25140
all 25141
= 118 25130
imp 25143 89
all 25144
imp 25145 89
imp 25146 89
imp 25142 25147
imp 25148 89
imp 25149 89
imp 25134 25150
imp 25151 89
spec 25127 5258 2533
spec 313 6 16435
mp 307 25154 2533
spec 298 5 2533
mp 13791 25155 25156
mp 25134 2533 25157
imp 24999 89
= 70 153
imp 25160 89
all 25161
imp 25162 89
imp 1853 25163
spec 327 1 2533
spec 326 5 25165
spec 25164 173 25166
imp 426 478
imp 307 25168
spec 25169 1 2533
mp 307 25170 2533
spec 329 17 13680
spec 214 173 20313
mp 25052 25173 2533
mp 25159 25174 2533
mp 365 25172 25175
mp 342 25171 25176
mp 346 25167 25177
mp 25139 2533 25178
intro 25179
= 64 25130
spec 25137 5 2533
= 2701 25135
subst 1480 1 173 2533 6022
* 1 361
= 366 25185
spec 66 173 2533
spec 25186 5 25187
subst 25183 173 1 25184 25188
mp 25181 25182 25189
intro 25190
mp 25139 2533 25191
intro 25192
mp 25159 25180 25193
intro 25194
dne 25195
intro 25196
intro 25197
gen 25198
mp 25142 2533 25199
= 8 25130
imp 25201 89
all 25202
imp 25203 89
spec 16384 1 16385
spec 12127 5258 25205
mp 126 25206 2533
spec 337 1 2533
spec 336 6 25208
mp 13791 25209 25156
mp 25204 25207 25210
mp 25146 25200 25211
intro 25212
mp 25149 25158 25213
intro 25214
mp 25152 25153 25215
intro 25216
intro 25217
mp 126 2533 2533
intro 25219
intro 25220
mp 351 2533 25221
intro 25222
dne 25223
mp 126 25218 25224
intro 25225
mp 349 2533 2533
intro 25227
intro 25228
mp 351 2533 25229
intro 25230
dne 25231
mp 349 25226 25232
intro 25233
mp 352 2533 2533
intro 25235
intro 25236
mp 354 2533 25237
intro 25238
dne 25239
mp 352 25234 25240
intro 25241
mp 354 2533 18930
intro 25243
dne 25244
mp 307 25242 25245
intro 25246
mp 355 25247 2533
mp 25129 2533 25248
intro 25249
gen 25250
mp 357 2533 25251
intro 25252
dne 25253
intro 25254
gen 25255
mp 25065 25114 25256
gen 25257
mp 360 25048 25258
intro 25259
+ 8569 1
= 25261 69
imp 25262 89
all 25263
imp 25264 89
= 25 8569
imp 25266 89
all 25267
imp 25268 89
= 118 21703
imp 25270 89
all 25271
imp 25272 89
+ 21703 1
= 25274 5
imp 25275 89
all 25276
imp 25277 89
imp 25278 126
imp 25273 25279
spec 12128 8567 12129
spec 25280 59 25281
= 5 8567
spec 20316 8567 20317
= 1 8569
refl 8567
law 25286
subst 25285 8567 5 8575 25287
mp 25283 25284 25288
mp 25269 25282 25289
= 25274 153
imp 25291 89
all 25292
imp 25293 89
imp 307 25294
imp 12182 25295
= 152 1558
imp 25297 89
all 25298
imp 25299 89
imp 113 25300
imp 12186 25301
all 25302
= 2929 153
imp 25304 89
all 25305
imp 25306 89
imp 113 25307
imp 12923 25308
all 25309
all 25310
spec 162 5 2533
spec 25311 5 25312
spec 25303 51 25313
spec 25296 1 25314
mp 14577 25315 14656
mp 307 25316 2533
mp 25265 25290 25317
intro 25318
gen 25319
gen 25320
mp 338 25260 25321
intro 25322
+ 5680 1
= 25324 4758
imp 25325 89
all 25326
imp 25327 89
= 7911 18
imp 25329 89
all 25330
imp 25331 89
imp 25332 12125
all 25333
spec 171 5 2533
spec 25334 1 25335
spec 169 51 25336
= 174 4758
imp 25338 89
all 25339
imp 25340 89
= 25324 173
imp 25342 89
all 25343
imp 25344 89
+ 5275 1
= 25346 361
imp 25347 89
all 25348
imp 25349 89
= 25346 5
imp 25351 89
all 25352
imp 25353 89
imp 9837 25354
imp 25350 25355
+ 2704 1
= 25357 17
imp 25358 89
all 25359
imp 25360 89
= 25357 5
imp 25362 89
all 25363
imp 25364 89
imp 113 25365
imp 25361 25366
all 25367
spec 130 4758 2533
spec 25368 6 25369
spec 25356 4756 25370
= 4758 6
imp 8620 25354
spec 115 4758 2533
spec 25373 6 25374
subst 24999 6 2692 8633 25001
subst 8620 2692 6 25376 5683
mp 25372 25375 25377
mp 25345 25371 25378
= 7 4758
imp 25380 89
all 25381
imp 25382 89
imp 191 9837
imp 12939 25384
spec 11982 198 11983
spec 25385 4756 25386
mp 178 25387 2533
= 198 4756
spec 14024 4756 14025
subst 5236 4756 294 4762 5252
subst 2145 294 4756 25391 5254
mp 25389 25390 25392
mp 25383 25388 25393
mp 25341 25379 25394
mp 25328 25337 25395
intro 25396
gen 25397
gen 25398
mp 331 25323 25399
intro 25400
= 1560 411
imp 25402 89
all 25403
imp 25404 89
* 117 64
= 25406 69
spec 25403 64 2533
* 132 6728
= 25409 1
* 316 5
* 1558 17
= 25412 2701
refl 25411
law 25414
subst 25413 316 17 2533 25415
= 1 25412
spec 6670 5 15837
subst 25417 25411 25406 25418 25415
subst 25410 25411 69 25416 25419
mp 25407 25408 25420
intro 25421
mp 25405 2533 25422
intro 25423
gen 25424
mp 319 2533 25425
intro 25426
dne 25427
intro 25428
gen 25429
gen 25430
gen 25431
mp 328 25401 25432
intro 25433
+ 3480 1
= 25435 69
imp 25436 89
all 25437
imp 25438 89
= 294 3480
imp 25440 89
all 25441
imp 25442 89
= 25435 5
imp 25444 89
all 25445
imp 25446 89
imp 25447 307
imp 25443 25448
spec 10328 3480 10329
spec 25449 59 25450
= 51 3480
= 51 1
imp 25453 307
spec 115 51 2533
spec 25454 3480 25455
= 1 3480
refl 3480
law 25458
subst 25457 3480 51 3485 25459
mp 25452 25456 25460
mp 25443 25451 25461
= 25435 153
imp 25463 89
all 25464
imp 25465 89
imp 307 25466
imp 555 25467
= 20513 1558
imp 25469 89
all 25470
imp 25471 89
imp 113 25472
imp 422 25473
all 25474
spec 20528 5 20529
spec 25475 51 25476
spec 25468 1 25477
mp 303 25478 2533
mp 307 25479 2533
mp 25439 25462 25480
intro 25481
intro 25482
gen 25483
gen 25484
mp 315 25434 25485
intro 25486
gen 13797
mp 299 25487 25488
intro 25489
= 51 230
imp 25491 89
all 25492
imp 25493 89
imp 25494 89
imp 228 25495
imp 25496 89
= 51 249
imp 25498 89
all 25499
imp 25500 89
imp 25501 89
imp 247 25502
imp 25503 89
s 2594
+ 25505 1
= 25506 263
imp 25507 89
all 25508
imp 25509 89
+ 268 2594
= 51 25511
imp 25512 89
all 25513
imp 25514 89
imp 25515 89
imp 25510 25516
imp 25517 89
imp 25504 25518
imp 241 25519
all 25520
all 25521
imp 25497 89
imp 25522 25523
imp 25524 89
imp 25525 89
imp 25497 25526
imp 25527 89
imp 25528 89
all 25529
imp 25530 89
spec 290 51 2533
s 3480
= 222 25533
imp 25534 89
all 25535
imp 25536 89
* 1 25533
+ 25538 51
= 51 25539
imp 25540 89
all 25541
imp 25542 89
imp 25543 89
imp 25537 25544
imp 25545 89
* 173 51
s 25547
= 7 25548
imp 25549 89
all 25550
imp 25551 89
* 1 25548
+ 25553 5
= 51 25554
imp 25555 89
all 25556
imp 25557 89
imp 25558 89
imp 25552 25559
imp 25560 89
+ 17124 1
* 261 51
s 25563
= 25562 25564
imp 25565 89
all 25566
imp 25567 89
* 1 25564
+ 25569 2019
= 51 25570
imp 25571 89
all 25572
imp 25573 89
imp 25574 89
imp 25568 25575
imp 25576 89
imp 25561 25577
imp 241 25578
all 25579
all 25580
imp 25546 89
imp 25581 25582
imp 25583 89
imp 25584 89
imp 25546 25585
imp 25586 89
spec 25529 51 2533
+ 221 0
= 25589 25533
spec 25535 0 2533
= 25589 1
= 1 25533
= 25533 1
= 25533 198
refl 25533
law 25596
subst 25595 3480 51 3485 25597
subst 25594 221 3214 3422 25598
subst 25593 25533 3214 25599 25597
= 25589 5238
refl 25589
law 25602
subst 25601 221 3214 3422 25603
subst 25592 3392 3214 3396 25604
subst 25592 3214 25533 25600 25605
mp 25590 25591 25606
intro 25607
mp 25537 2533 25608
* 0 25533
+ 25610 51
= 51 25611
spec 25541 0 2533
= 1 25611
= 25611 1
+ 0 51
spec 3 51 2533
= 25611 4756
= 25610 1
* 0 3214
spec 49 3214 2533
= 25610 48
refl 25610
law 25623
subst 25622 25533 3214 25599 25624
subst 25619 25620 0 25621 25625
refl 25611
law 25627
subst 25618 25610 0 25626 25628
subst 25615 25616 51 25617 25629
subst 25614 25611 51 25630 25628
mp 25612 25613 25631
intro 25632
mp 25543 25609 25633
intro 25634
mp 25546 2533 25635
mp 25581 2533 19010
mp 25546 25637 25635
intro 25638
mp 25584 25636 25639
intro 25640
mp 25587 25588 25641
intro 25642
mp 25531 25532 25643
intro 25644
gen 25645
mp 293 25490 25646
intro 25647
spec 17936 1 17937
mp 113 25649 2533
mp 192 25650 2533
mp 191 14281 25651
mp 209 25652 2533
mp 12060 12061 25653
intro 25654
dne 25655
intro 25656
intro 25657
gen 25658
gen 25659
mp 220 25648 25660
intro 25661
mp 197 24749 2533
spec 900 1 2533
+ 623 5
= 25665 1
= 1 138
refl 140
law 25668
subst 25667 140 17 2533 25669
subst 1441 17 140 25670 13313
= 25665 133
+ 51 7419
+ 117 198
+ 132 6
= 1 25675
= 25675 1
+ 132 2692
= 25678 1
+ 51 7910
= 25680 294
spec 5276 1 5277
refl 15907
law 25683
subst 25681 118 7419 25682 25684
+ 132 294
+ 51 133
= 25686 25687
spec 21307 51 21308
spec 25688 1 25689
subst 25679 15907 25673 25685 25690
= 25675 133
refl 25674
law 25693
subst 25692 198 294 5254 25694
subst 25677 15906 25673 25691 25695
subst 25676 25674 25673 25696 25694
+ 4051 1
+ 2668 5
= 25699 1
+ 2668 1
= 25701 25687
spec 3250 117 3251
spec 25702 1 25703
subst 25700 15907 25673 25685 25704
= 25665 13
refl 727
law 25707
subst 25706 361 4051 5292 25708
subst 25666 25698 25673 25705 25709
subst 25666 25673 25674 25697 25710
subst 25672 198 5 13919 25711
subst 25666 140 17 25671 25712
mp 10209 25664 25713
intro 25714
mp 902 2533 25715
intro 25716
gen 25717
mp 201 25663 25718
intro 25719
dne 25720
mp 10212 2533 25721
intro 25722
= 117 118
subst 25724 0 1 12313 12319
subst 2802 25 5 2533 25725
mp 37 2533 25726
intro 25727
dne 25728
mp 10212 2533 25729
intro 25730
mp 197 25723 25731
intro 25732
dne 25733
mp 10212 2533 25734
intro 25735
gen 25736
mp 112 2533 25737
intro 25738
dne 25739
intro 25740
intro 25741
gen 25742
gen 25743
mp 216 25662 25744
intro 25745
= 8 173
imp 25747 89
all 25748
imp 25749 89
imp 1349 25750
all 25751
imp 211 25752
all 25753
imp 102 89
imp 25755 1525
all 25756
ind 211
mp 102 2533 3855
intro 25759
dne 25760
intro 25761
gen 25762
mp 25757 25758 25763
= 25 361
imp 25765 89
all 25766
imp 25767 89
spec 180 1 2533
spec 179 17 25769
imp 14276 426
spec 25771 1 2533
imp 697 12903
spec 180 17 2533
spec 25773 1 25774
mp 126 25775 2533
subst 10323 198 5 13919 25776
mp 10212 2533 25777
intro 25778
mp 350 25772 25779
mp 342 25770 25780
subst 25118 198 5 13919 25781
mp 25768 2533 25782
intro 25783
gen 25784
mp 201 25663 25785
intro 25786
dne 25787
mp 25750 2533 25788
intro 25789
spec 102 6 2533
subst 25052 0 1 12313 25791
mp 25750 2533 25792
intro 25793
mp 197 25790 25794
intro 25795
dne 25796
intro 25797
gen 25798
intro 25799
gen 25800
mp 25754 25764 25801
mp 212 25746 25802
intro 25803
= 198 0
imp 25805 89
= 6 198
imp 25807 89
all 25808
imp 25809 89
imp 25806 25810
imp 203 25811
all 25812
imp 10713 89
= 0 198
imp 25815 89
all 25816
imp 25817 89
imp 25814 25818
ind 203
mp 10713 2533 3892
intro 25821
dne 25822
intro 25823
mp 25819 25820 25824
= 198 198
spec 25808 1 2533
mp 25826 25827 8739
intro 25828
intro 25829
intro 25830
gen 25831
mp 25813 25825 25832
mp 204 25804 25833
intro 25834
spec 115 1 2533
spec 114 5 25836
mp 1480 25837 11391
mp 209 14282 25838
mp 12060 12061 25839
intro 25840
intro 25841
gen 25842
gen 25843
mp 195 25835 25844
intro 25845
nz 1
law 25847
+ 5 198
= 25849 5240
+ 1 6
= 25851 5238
= 6 0
imp 25852 25853
+ 1 173
= 25855 13
= 173 5
imp 25856 25857
all 25858
spec 46 198 2533
spec 25859 0 25860
spec 25854 5 25861
+ 17 6
= 25863 1
subst 23302 5 5240 12404 2533
+ 17 2692
= 25866 1
spec 5676 1 5677
subst 25867 3248 23299 23309 25868
= 25863 25
refl 25849
law 25871
subst 25870 198 294 5254 25872
subst 25864 4154 23299 25869 25873
subst 25864 23299 7 23317 25874
subst 25864 7 5240 25865 25875
mp 25850 25862 25876
mp 25805 25848 25877
mp 89 2533 25878
intro 25879
gen 25880
mp 184 2533 25881
intro 25882
dne 25883
intro 25884
gen 25885
mp 187 25846 25886
intro 25887
spec 12937 1 2533
+ 361 5
= 25890 198
subst 1460 5 25 12292 6086
= 25890 1
+ 51 42
s 25
s 140
= 1 25896
= 25896 1
+ 42 51
+ 1701 51
= 25900 1
+ 1 5438
spec 4155 17 4157
+ 1 5680
+ 5 5275
= 25905 8
refl 25904
law 25907
subst 25906 5680 5438 7422 25908
= 12062 2637
spec 22 17 2605
spec 25910 51 25911
subst 25901 25904 25902 25909 25912
subst 25901 25902 25894 25903 25913
s 42
= 1 25900
+ 42 0
s 25917
+ 1701 0
s 25919
= 25920 198
add0 42
law 25922
refl 25918
law 25924
subst 25921 25917 42 25923 25925
addS 42 0
law 25927
subst 25901 25918 25915 25926 25928
refl 25899
law 25930
subst 25916 25899 25915 25929 25931
= 25896 198
refl 25895
law 25934
subst 25933 25 42 11612 25935
subst 25898 25915 25899 25932 25936
subst 25898 25899 25894 25914 25937
subst 25897 25895 25894 25938 25935
+ 4051 5
= 25940 1
+ 51 140
= 25942 294
refl 5675
law 25944
subst 25943 25 42 11612 25945
= 25698 15907
spec 3250 17 3251
spec 25947 1 25948
subst 25941 5675 25894 25946 25949
= 25890 13
refl 174
law 25952
subst 25951 173 5438 7439 25953
subst 25893 9702 25894 25950 25954
subst 25893 25894 25895 25939 25955
subst 25891 25 5 25892 25956
mp 175 25889 25957
intro 25958
mp 12939 2533 25959
intro 25960
gen 25961
mp 112 2533 25962
intro 25963
dne 25964
intro 25965
gen 25966
gen 25967
mp 181 25888 25968
intro 25969
spec 135 1 2533
+ 118 5
= 25972 18
= 7911 118
= 7910 117
imp 25974 25975
= 12202 8
= 12201 5
imp 25977 25978
all 25979
spec 40 118 2533
spec 25980 17 25981
spec 25976 5 25982
+ 7910 17
= 25984 1
+ 1 1701
+ 138 5
= 1 25987
= 25987 1
+ 1639 5
= 25990 1
+ 5 7419
spec 32 117 2641
+ 17 7910
= 25994 25
refl 2637
law 25996
subst 25995 118 7419 25682 25997
+ 17 133
= 12071 25999
spec 2660 117 2661
spec 26000 1 26001
subst 25991 2637 25992 25998 26002
subst 25991 25992 25986 25993 26003
= 25987 13
refl 164
law 26006
subst 26005 140 1701 11900 26007
subst 25989 12062 25986 26004 26008
subst 25988 164 25986 26009 26007
+ 7419 5
+ 11951 17
= 26012 1
+ 1 140
+ 5 138
= 26015 8
refl 26014
law 26017
subst 26016 140 1701 11900 26018
+ 11951 1
= 26020 7884
spec 22 117 2605
spec 26021 5 26022
subst 26013 26014 25986 26019 26023
= 25984 42
refl 25972
law 26026
subst 26025 118 7419 25682 26027
subst 25985 26011 25986 26024 26028
subst 25985 25986 164 26010 26029
subst 25985 164 18 2533 26030
mp 25973 25983 26031
mp 119 25971 26032
intro 26033
mp 137 2533 26034
intro 26035
gen 26036
mp 167 2533 26037
intro 26038
dne 26039
intro 26040
gen 26041
gen 26042
gen 26043
mp 172 25970 26044
intro 26045
= 17196 151
imp 26047 89
all 26048
imp 26049 89
= 17208 1130
imp 26051 89
all 26052
imp 26053 89
+ 2019 1560
+ 1130 26055
= 26056 151
spec 26052 26055 2533
+ 2259 64
+ 2209 26059
= 26060 1037
= 1 5436
refl 537
law 26063
subst 26062 537 132 2533 26064
subst 2941 132 537 26065 5665
* 5436 5
+ 2259 26067
+ 2209 26068
* 5436 1
= 26069 26070
= 1 7910
refl 118
law 26073
subst 26072 118 17 2533 26074
subst 1441 17 118 26075 13313
= 26069 1
+ 2019 859
+ 2611 26078
+ 64 26079
* 537 118
* 5436 7910
= 1 26082
= 26082 1
* 11958 7419
+ 17 574
* 26086 11951
= 26087 1
+ 64 2019
+ 2611 859
+ 26089 26090
+ 6728 2259
+ 916 6538
+ 26092 26093
= 26094 1
+ 2019 26090
+ 64 26096
+ 2259 26093
+ 6728 26098
= 26099 21544
+ 2259 6681
+ 916 17112
= 26101 26102
spec 23720 2611 23721
spec 26103 859 26104
refl 26097
law 26106
subst 26100 26096 26079 26105 26107
+ 26092 1
+ 6728 17112
= 26109 26110
spec 21650 2019 21651
spec 26111 26090 26112
subst 26095 26097 26080 26108 26113
* 5 7419
* 257 7419
+ 26115 26116
* 17 11951
* 574 11951
+ 26118 26119
= 26120 1
+ 26089 26116
+ 26092 26119
= 26123 26109
= 26119 1
+ 1643 1130
+ 1794 2209
= 26127 1
+ 2611 1130
+ 916 2209
= 26130 6681
spec 6593 117 6594
refl 26129
law 26133
subst 26131 1130 859 26132 26134
+ 1 2209
= 26127 26136
refl 26126
law 26138
subst 26137 1643 2611 6609 26139
subst 26128 26129 26090 26135 26140
spec 13589 1 13590
spec 7410 117 26142
subst 26125 26126 26090 26141 26143
refl 26122
law 26145
subst 26124 26116 26090 26144 26146
+ 1 26119
= 26120 26148
= 26118 1
+ 59 2019
+ 69 2259
= 26152 17113
refl 26151
law 26154
subst 26153 59 64 22836 26155
spec 8591 1 8592
spec 72 117 26157
subst 26150 26151 26089 26156 26158
refl 26117
law 26160
subst 26149 26115 26089 26159 26161
subst 26121 26122 26091 26147 26162
* 26086 1
+ 70 1796
= 26164 26165
* 140 1
+ 316 59
= 26167 26168
all 26169
spec 80 5 2533
spec 26170 257 26171
spec 26166 7419 26172
subst 26088 26117 26091 26163 26173
subst 26088 26091 26080 26114 26174
* 11958 118
* 26086 7910
= 26177 26164
refl 26176
law 26179
subst 26178 118 7419 25682 26180
* 1 7910
= 26082 26182
spec 11681 5 11682
refl 26081
law 26185
subst 26183 537 11958 26184 26186
subst 26084 26176 26085 26181 26187
subst 26084 26085 26080 26175 26188
subst 26083 26081 26080 26189 26186
+ 2611 2019
+ 64 26191
+ 859 26192
+ 916 2259
+ 6728 26194
+ 6538 26195
= 26196 1
+ 859 26191
+ 64 26198
+ 6538 26194
+ 6728 26200
= 26201 21544
= 26200 1
+ 859 2019
+ 2611 26204
+ 6538 2259
+ 916 26206
= 26207 6681
+ 6538 1
+ 1 6538
= 26209 26210
spec 15 859 2533
spec 26211 2019 26212
refl 26205
law 26214
subst 26208 26204 26078 26213 26215
+ 6538 6681
+ 916 26209
= 26217 26218
+ 17425 8
+ 17425 1
+ 5 26221
= 26220 26222
all 26223
spec 34 859 2533
spec 26224 2611 26225
spec 26219 2019 26226
subst 26203 26205 26079 26216 26227
refl 26199
law 26229
subst 26202 26198 26079 26228 26230
+ 6538 21544
+ 6728 26209
= 26232 26233
spec 26224 64 26225
spec 26234 26191 26235
subst 26197 26199 26080 26231 26236
* 537 1
+ 2019 26238
+ 859 26239
+ 6538 26068
= 26241 26209
= 26068 1
+ 64 2611
+ 2019 26244
+ 6728 916
+ 2259 26246
= 26247 1
+ 2019 2611
+ 64 26249
+ 2259 916
+ 6728 26251
= 26252 21544
spec 17114 2611 17115
refl 26250
law 26255
subst 26253 26249 26191 26254 26256
+ 2259 21544
= 26258 26110
spec 23720 64 23721
spec 26259 2611 26260
subst 26248 26250 26192 26257 26261
= 26068 17112
= 26067 1
* 11958 1
* 26086 5
= 26266 1
+ 59 1643
+ 69 1794
= 26269 1
+ 64 1643
+ 6728 1794
= 26272 21544
refl 26271
law 26274
subst 26273 1643 2611 6609 26275
= 26269 7924
refl 26268
law 26278
subst 26277 59 64 22836 26279
subst 26270 26271 26244 26276 26280
spec 26166 1 26172
subst 26267 26268 26244 26281 26282
= 26067 64
refl 26238
law 26285
subst 26284 537 11958 26184 26286
subst 26264 26265 26244 26283 26287
refl 26239
law 26289
subst 26263 26238 26244 26288 26290
subst 26243 26245 26192 26262 26291
refl 26240
law 26293
subst 26242 26239 26192 26292 26294
+ 1 26068
= 26069 26296
+ 1130 26239
refl 26298
law 26299
subst 26297 1130 859 26132 26300
subst 26077 26240 26193 26295 26301
subst 26077 26193 26080 26237 26302
subst 26077 26080 26081 26190 26303
subst 26071 118 17 26076 26304
subst 26061 537 132 26066 26305
mp 26057 26058 26306
intro 26307
mp 26054 2533 26308
intro 26309
gen 26310
mp 121 2533 26311
intro 26312
dne 26313
mp 26050 2533 26314
intro 26315
gen 26316
mp 136 2533 26317
intro 26318
dne 26319
intro 26320
intro 26321
gen 26322
gen 26323
gen 26324
gen 26325
mp 163 26046 26326
intro 26327
+ 7869 1
= 26329 138
imp 26330 89
all 26331
imp 26332 89
+ 1133 1
= 26334 7869
imp 26335 89
all 26336
imp 26337 89
+ 7869 8
= 26339 138
spec 26336 8 2533
+ 1133 18
= 26342 7419
= 26342 12214
= 26342 1
+ 5 7937
+ 1 26346
+ 537 118
+ 5436 7910
= 1 26349
= 26349 1
+ 11958 7419
+ 26086 11951
= 26353 1
+ 1 7937
+ 5 26355
spec 32 7937 2641
+ 257 7419
+ 5 26358
+ 574 11951
+ 17 26360
= 26361 25
= 26360 1
+ 1 7869
+ 5 1133
= 26365 8
spec 11681 117 11682
refl 26364
law 26368
subst 26366 7869 7937 26367 26369
+ 581 8
+ 5 11810
= 26371 26372
all 26373
spec 34 257 2533
spec 26374 1 26375
spec 11569 117 26376
subst 26363 26364 26355 26370 26377
refl 26359
law 26379
subst 26362 26358 26355 26378 26380
+ 26086 1
+ 17 11567
= 26382 26383
spec 2660 257 2661
spec 26384 7419 26385
subst 26354 26359 26356 26381 26386
subst 26354 26356 26347 26357 26387
+ 11958 118
+ 26086 7910
= 26390 26382
refl 26389
law 26392
subst 26391 118 7419 25682 26393
+ 1 7910
= 26349 26395
refl 26348
law 26397
subst 26396 537 11958 26184 26398
subst 26351 26389 26352 26394 26399
subst 26351 26352 26347 26388 26400
subst 26350 26348 26347 26401 26398
+ 7937 13
+ 12529 2602
= 26404 1
+ 1 11958
+ 117 26406
+ 5 26086
+ 132 26408
= 26409 1
+ 117 11958
+ 1 26411
+ 132 26086
+ 5 26413
= 26414 8
+ 132 25
= 26416 25999
spec 21307 5 21308
spec 26417 257 26418
refl 26412
law 26420
subst 26415 26411 26346 26419 26421
spec 7885 11958 21315
subst 26410 26412 26347 26422 26423
+ 257 13
+ 117 26425
+ 574 2602
+ 132 26427
= 26428 133
= 26427 1
+ 1 537
+ 5 5436
= 26432 8
refl 26431
law 26434
subst 26433 537 11958 26184 26435
spec 11569 5 26376
subst 26430 26431 26406 26436 26437
refl 26426
law 26439
subst 26429 26425 26406 26438 26440
+ 12529 1
+ 132 11567
= 26442 26443
= 13338 21304
all 26445
spec 23 117 2533
spec 26446 257 26447
spec 26444 13 26448
subst 26405 26426 26407 26441 26449
subst 26405 26407 26347 26424 26450
+ 7937 8
+ 12529 18
= 26453 26442
refl 26452
law 26455
subst 26454 8 13 2622 26456
+ 1 18
= 26342 26458
refl 26339
law 26460
subst 26459 7869 7937 26367 26461
subst 26345 26452 26403 26457 26462
subst 26345 26403 26347 26451 26463
subst 26345 26347 26348 26402 26464
subst 26344 118 17 26076 26465
subst 26343 537 132 26066 26466
mp 26340 26341 26467
intro 26468
mp 26338 2533 26469
intro 26470
gen 26471
mp 121 2533 26472
intro 26473
dne 26474
mp 26333 2533 26475
intro 26476
gen 26477
mp 136 2533 26478
intro 26479
dne 26480
intro 26481
intro 26482
gen 26483
gen 26484
gen 26485
gen 26486
mp 150 26328 26487
intro 26488
= 7883 17
spec 12921 8 2533
+ 257 18
= 26492 1
= 26492 13
= 1 12201
subst 26495 7910 117 2533 18604
subst 2908 117 7910 26496 5299
+ 1 11951
+ 12201 5
= 1 26499
= 26499 1
+ 12083 5
= 26502 1
+ 5 4054
spec 32 132 2641
+ 17 537
= 26506 25
spec 2707 1 2708
refl 7884
law 26509
subst 26507 133 4054 26508 26510
+ 17 2705
= 12084 26512
spec 2660 132 2661
spec 26513 1 26514
subst 26503 7884 26504 26511 26515
subst 26503 26504 26498 26505 26516
= 26499 13
spec 2707 5 2708
refl 7911
law 26520
subst 26518 7910 11951 26519 26521
subst 26501 26020 26498 26517 26522
subst 26500 7911 26498 26523 26521
+ 132 13
+ 257 2602
= 26526 1
+ 5 12201
= 26528 8
refl 26395
law 26530
subst 26529 7910 11951 26519 26531
spec 11570 1 11571
spec 21306 5 26533
subst 26527 26395 26498 26532 26534
= 26492 2705
refl 7883
law 26537
subst 26536 8 13 2622 26538
subst 26493 26525 26498 26535 26539
subst 26493 26498 7911 26524 26540
subst 26494 7910 117 26497 26541
subst 26493 118 17 26076 26542
mp 26490 26491 26543
intro 26544
mp 12923 2533 26545
intro 26546
gen 26547
mp 121 2533 26548
intro 26549
dne 26550
mp 12125 2533 26551
intro 26552
gen 26553
mp 121 2533 26554
intro 26555
dne 26556
intro 26557
intro 26558
gen 26559
gen 26560
gen 26561
mp 131 26489 26562
intro 26563
= 5240 1
spec 111 0 2533
= 7425 1
subst 26567 5 1 2533 8623
mp 26565 26566 26568
intro 26569
intro 26570
gen 26571
gen 26572
mp 116 26564 26573
intro 26574
= 4756 198
spec 105 51 2533
subst 5237 294 198 8740 4762
mp 26576 26577 26578
intro 26579
gen 26580
mp 108 26575 26581
intro 26582
spec 100 1 2533
mp 3 26584 12739
intro 26585
gen 26586
mp 103 26583 26587
intro 26588
= 5238 1
spec 95 0 2533
mp 26590 26591 5244
intro 26592
gen 26593
mp 98 26589 26594
intro 26595
= 3881 0
spec 90 0 2533
mul0 1
law 26599
mp 26597 26598 26600
intro 26601
gen 26602
mp 93 26596 26603
intro 26604
* 69 198
* 5 198
* 17 26607
= 26606 26608
imp 84 26609
all 26610
* 59 0
* 5 3881
= 26612 26613
ind 84
* 69 0
= 26616 1
= 7165 70
= 1 10766
refl 3881
law 26620
subst 26619 3881 0 26600 26621
refl 10766
law 26623
subst 26618 0 3881 26622 26624
= 1 7165
subst 26626 10766 0 10774 26624
subst 3849 10766 26613 26625 26627
mul0 59
law 26629
subst 26617 0 26613 26628 26630
mp 26614 26615 26631
* 411 6
= 26633 1
+ 82 69
* 411 5
+ 26636 411
= 26637 1
+ 83 69
+ 23942 411
= 26640 1
+ 59 5
* 17 26642
+ 69 17
* 117 26644
= 26645 316
* 17 6
= 1 26647
mulS 5 1
law 26649
refl 26607
law 26651
subst 26648 26607 26642 26650 26652
refl 26643
law 26654
subst 26646 26642 26607 26653 26655
= 1 26645
* 117 1393
+ 23942 316
= 26658 26659
spec 6688 59 6689
spec 26660 5 26661
subst 26657 26643 26639 26662 26655
subst 26641 26643 26608 26656 26663
= 26637 23115
refl 26635
law 26666
subst 26665 82 83 2533 26667
subst 26638 26639 26608 26664 26668
mulS 69 1
law 26670
subst 26634 26635 26608 26669 26671
intro 26672
gen 26673
mp 26611 26632 26674
gen 26675
gen 26676
mp 87 26605 26677
intro 26678
* 1674 5
= 26680 1
* 1 18
* 5 1674
= 26683 1
+ 2701 64
+ 2019 6728
= 26686 1
+ 70 64
+ 153 6728
= 26689 12611
spec 66 1 2533
spec 65 5 26691
refl 26688
law 26693
subst 26690 64 59 26692 26694
+ 1 6728
= 26686 26696
spec 65 17 26691
refl 26685
law 26699
subst 26697 2701 70 26698 26700
subst 26687 26688 77 26695 26701
* 5 118
+ 2019 59
= 26703 26704
spec 73 17 9261
spec 26705 5 26706
subst 26684 26685 77 26702 26707
* 1674 1
* 1 1674
= 26709 26710
spec 66 18 2533
spec 26711 1 26712
subst 26681 26682 77 26708 26713
gen 26714
gen 26715
gen 26716
mp 81 26679 26717
intro 26718
* 17 25849
* 17 198
+ 69 26721
= 26720 26722
imp 72 26723
all 26724
* 5 5238
+ 59 10766
= 26726 26727
ind 72
* 17 5240
= 26730 1
= 69 1
+ 59 0
+ 69 0
= 26734 1393
refl 26733
law 26736
subst 26735 0 10766 26627 26737
= 1 26734
add0 59
law 26740
subst 26739 26733 59 26741 26737
subst 26732 26733 26727 26738 26742
= 26730 70
refl 26726
law 26745
subst 26744 5238 1 5244 26746
subst 26731 59 26727 26743 26747
mp 26728 26729 26748
* 117 25863
= 26750 1
* 17 9
s 18
* 117 26753
= 26754 1
+ 68 17
* 117 18
+ 26757 117
= 26758 1
+ 71 17
+ 411 153
+ 26761 117
= 26762 1
+ 70 17
+ 69 26764
+ 153 117
+ 411 26766
= 26767 1414
* 117 6
= 1 26769
mulS 17 1
law 26771
refl 26721
law 26773
subst 26770 26721 26764 26772 26774
refl 26765
law 26776
subst 26768 26764 26721 26775 26777
+ 26761 1
+ 411 12611
= 26779 26780
+ 12782 1
+ 1586 8
= 26782 26783
all 26784
spec 23 69 2533
spec 26785 70 26786
spec 26781 17 26787
subst 26763 26765 26722 26778 26788
= 26758 7419
refl 26756
law 26791
subst 26790 68 71 2533 26792
subst 26759 26760 26722 26789 26793
mulS 17 8
law 26795
subst 26755 26756 26722 26794 26796
= 26750 316
addS 5 1
law 26799
refl 26720
law 26801
subst 26798 25849 9 26800 26802
subst 26751 26752 26722 26797 26803
intro 26804
gen 26805
mp 26725 26749 26806
gen 26807
gen 26808
mp 75 26719 26809
intro 26810
= 26607 24767
imp 65 26812
all 26813
= 3881 48
ind 65
= 10766 1
= 1 1749
refl 48
law 26819
subst 26818 48 0 11411 26820
subst 26817 0 48 26821 26600
mp 26815 26816 26822
= 26647 1
= 26644 1
+ 64 5
* 6 17
= 1 26827
spec 62 1 2533
spec 61 5 26829
refl 24767
law 26831
subst 26828 24767 26826 26830 26832
= 26644 42
refl 26642
law 26835
subst 26834 59 64 2533 26836
subst 26825 26826 24767 26833 26837
subst 26824 26642 24767 26838 26650
intro 26839
gen 26840
mp 26814 26823 26841
gen 26842
mp 67 26811 26843
intro 26844
* 6 198
+ 26607 198
= 26846 26847
imp 61 26848
all 26849
+ 3881 0
= 24885 26851
ind 61
= 24889 1
= 1 10767
add0 3881
law 26856
refl 26851
law 26858
subst 26855 26851 3881 26857 26859
subst 3849 3881 26851 26860 26622
subst 26854 0 26851 26861 24893
mp 26852 26853 26862
* 173 6
= 26864 1
+ 12952 173
= 26866 1
+ 60 6
+ 69 5
+ 26869 173
= 26870 1
+ 60 5
s 26872
+ 26869 17
s 26874
= 26875 1
+ 26642 1
s 26877
+ 26644 5
s 26879
= 26880 1
+ 26642 198
+ 26644 6
= 26883 25851
refl 26882
law 26885
subst 26884 26642 26607 26653 26886
= 1 26883
addS 26642 1
law 26889
subst 26888 26882 26878 26890 26886
subst 26881 26882 26847 26887 26891
= 26875 198
+ 26869 1
+ 1393 5
= 26894 26895
+ 507 1
+ 1414 5
= 26897 26898
all 26899
spec 29 59 2533
spec 26900 1 26901
spec 26896 5 26902
refl 26873
law 26904
subst 26893 26872 26877 26903 26905
subst 26876 26878 26847 26892 26906
addS 60 5
law 26908
subst 26871 26873 26847 26907 26909
= 26866 25855
subst 26911 58 60 2533 25006
subst 26867 26868 26847 26910 26912
mulS 6 1
law 26914
subst 26865 25004 26847 26913 26915
intro 26916
gen 26917
mp 26850 26863 26918
gen 26919
mp 63 26845 26920
intro 26921
* 51 198
= 26923 198
imp 56 26924
all 26925
* 51 0
= 26927 0
ind 56
mul0 51
law 26930
mp 26928 26929 26931
* 51 6
= 26933 1
+ 55 51
+ 223 51
= 26936 1
+ 55 0
s 26938
+ 223 0
s 26940
= 26941 1
s 55
= 224 198
refl 26943
law 26945
subst 26944 55 1 2533 26946
= 26941 198
add0 55
law 26949
refl 26939
law 26951
subst 26948 26938 55 26950 26952
subst 26942 26943 198 26947 26953
addS 55 0
law 26955
subst 26937 26939 198 26954 26956
mulS 51 1
law 26958
subst 26934 26935 198 26957 26959
intro 26960
gen 26961
mp 26926 26932 26962
mp 57 26922 26963
intro 26964
= 8567 1
+ 3881 1
+ 10766 5
= 26968 1
= 26968 13
refl 26967
law 26971
subst 26970 3881 0 26600 26972
subst 26969 2 1 12739 26973
mulS 1 0
law 26975
subst 26966 26967 1 26974 26976
gen 26977
mp 54 26965 26978
intro 26979
* 0 198
= 26981 0
imp 49 26982
all 26983
* 0 0
= 26985 0
ind 49
mul0 0
law 26988
mp 26986 26987 26989
* 0 6
= 26991 1
+ 48 0
+ 1749 0
= 26994 1
add0 48
law 26996
subst 26995 48 0 2533 26997
mulS 0 1
law 26999
subst 26992 26993 0 26998 27000
intro 27001
gen 27002
mp 26984 26990 27003
mp 50 26980 27004
intro 27005
= 118 25
imp 27007 10802
= 133 8
imp 27009 10875
all 27010
spec 40 17 2533
spec 27011 5 27012
spec 27008 1 27013
= 1701 1
spec 14 5 4761
subst 27015 13 8 27016 2533
subst 12299 42 8 27017 11612
mp 36 27014 27018
intro 27019
gen 27020
gen 27021
gen 27022
mp 47 27006 27023
intro 27024
+ 17 198
= 27026 25849
imp 27027 37
imp 38 27028
all 27029
= 5240 5238
imp 27031 109
ind 38
subst 26567 5238 1 5244 2533
subst 1602 5240 1 27034 12404
intro 27035
mp 27032 27033 27036
= 25895 9
inj 25 8
law 27039
+ 117 6
= 27041 1
subst 27042 25849 9 26800 2533
= 1 27041
addS 17 1
law 27045
refl 27026
law 27047
subst 27044 27026 25895 27046 27048
subst 25898 27026 9 27043 27049
mp 27038 27040 27050
mp 36 2533 27051
intro 27052
intro 27053
gen 27054
mp 27030 27037 27055
gen 27056
gen 27057
mp 41 27025 27058
intro 27059
+ 117 18
= 27061 1
+ 1674 5
= 27063 1
= 1691 21571
spec 2660 17 2661
spec 27065 1 27066
= 27063 13
refl 19
law 27069
subst 27068 18 2602 12043 27070
subst 27064 2603 31 27067 27071
= 1 27063
+ 1674 1
= 27074 21570
spec 7913 5 7914
spec 27075 1 27076
subst 27073 19 20 27077 27070
subst 27062 19 31 27072 27078
gen 27079
gen 27080
gen 27081
mp 35 27060 27082
intro 27083
+ 17 13
+ 140 17
= 1 27086
spec 7913 1 7914
spec 2659 5 27088
refl 26
law 27090
subst 27087 26 27085 27089 27091
= 27061 118
refl 20
law 27094
subst 27093 8 13 2622 27095
subst 27062 27085 26 27092 27096
subst 27064 20 26 27097 27077
gen 27098
gen 27099
gen 27100
mp 30 27084 27101
intro 27102
+ 18 198
+ 17 25849
= 27104 27105
imp 21 27106
all 27107
+ 8 0
+ 5 5238
= 27109 27110
ind 21
+ 18 0
= 27113 1
= 18 25
= 1 5240
refl 5238
law 27117
subst 27116 5238 1 5244 27118
subst 27115 1 5238 27119 12406
add0 8
law 27121
subst 27114 8 27110 27120 27122
mp 27111 27112 27123
+ 1674 6
= 27125 1
s 19
s 27063
= 27128 1
s 20
s 27061
= 27131 1
+ 17 9
+ 117 26753
= 27134 118
= 1 25863
subst 27136 25849 9 26800 25872
refl 27133
law 27138
subst 27135 9 25849 27137 27139
= 1 27134
addS 17 8
law 27142
subst 27141 27133 27130 27143 27139
subst 27132 27133 27105 27140 27144
= 27128 198
refl 27127
law 27147
subst 27146 19 20 2533 27148
subst 27129 27130 27105 27145 27149
addS 18 1
law 27151
subst 27126 27127 27105 27150 27152
intro 27153
gen 27154
mp 27108 27124 27155
gen 27156
gen 27157
mp 24 27103 27158
intro 27159
= 25849 23294
imp 14 27161
all 27162
= 5238 2
ind 14
= 1 13328
refl 2
law 27167
subst 27166 2 1 12739 27168
subst 26565 1 2 27169 5244
mp 27164 27165 27170
= 26753 1
s 13
= 1 23297
spec 11 1 2533
spec 10 5 27175
subst 27174 23294 27173 27176 23322
= 26753 198
refl 9
law 27179
subst 27178 8 13 2533 27180
subst 27172 27173 23294 27177 27181
subst 25864 9 23294 27182 26800
intro 27183
gen 27184
mp 27163 27171 27185
gen 27186
mp 16 27160 27187
intro 27188
+ 6 198
s 25849
= 27190 27191
imp 10 27192
all 27193
+ 198 0
= 27195 5239
ind 10
+ 6 0
= 27198 1
subst 25807 1 5238 27119 8739
add0 198
law 27201
subst 27199 198 5239 27200 27202
mp 27196 27197 27203
+ 173 6
= 27205 1
s 7
s 23300
= 27208 1
s 9
s 26753
= 27211 198
refl 27210
law 27213
subst 27212 9 25849 27137 27214
= 27208 198
refl 27207
law 27217
subst 27216 7 9 2533 27218
subst 27209 27210 27191 27215 27219
addS 6 1
law 27221
subst 27206 27207 27191 27220 27222
intro 27223
gen 27224
mp 27194 27204 27225
gen 27226
mp 12 27189 27227
intro 27228
+ 0 198
= 27230 198
imp 3 27231
all 27232
= 9361 0
ind 3
mp 27234 27235 9366
+ 0 6
= 27237 1
s 2
s 13328
= 27240 198
refl 27239
law 27242
subst 27241 2 1 2533 27243
addS 0 1
law 27245
subst 27238 27239 198 27244 27246
intro 27247
gen 27248
mp 27233 27236 27249
mp 4 27229 27250"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n2)) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + (Nat.succ n2))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n3)) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + (Nat.succ n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n2)) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + (Nat.succ n2))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n3)) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + (Nat.succ n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False)) → ((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False)) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n2)) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + (Nat.succ n2))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n3)) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + (Nat.succ n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)) → False)) → False))))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = 0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (n4 * (Nat.succ (Nat.succ 0)))) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ n0)) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ n0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = 0))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n1)) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + (Nat.succ n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((n0 = 0) → False)) → ((((n0 = 0) → False) → ((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n1)) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + (Nat.succ n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n1)) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + (Nat.succ n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n0)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n2)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + (Nat.succ n2))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n1)) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + (Nat.succ n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False)) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n1)) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + (Nat.succ n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((Nat.succ n1) = n2)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n1)) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + (Nat.succ n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n2 = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n1)) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + (Nat.succ n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n2 = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ (Nat.succ 0))) * n3) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (Nat.succ 0))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n1)) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + (Nat.succ n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → (n2 = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n3) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n1)) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + (Nat.succ n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n3) → False)) → False) → ((((n3 * n4) + n6) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → (n5 = n2)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → (((∀ n6 : Nat, ((((n3 * n6) + n5) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n1 * n6)) = ((n4 + n5) + (n1 * n7))) → False)) → False) → False)) → False))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ n2)) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + (Nat.succ n2))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ n3)) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + (Nat.succ n3))))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ n2)) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + (Nat.succ n2))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ n3)) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + (Nat.succ n3))))))))) → (((∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)) → (∃ n4 : Nat, (((Nat.succ n0) + n4) = n1))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ n2)) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + (Nat.succ n2))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ n3)) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + (Nat.succ n3))))))))) → (((∃ n4 : Nat, ((n2 + n4) = n3)) → (∃ n4 : Nat, ((n0 + n4) = n1))) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (∃ n4 : Nat, ((n2 + n4) = n3)))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = 0)) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → ((∃ n5 : Nat, (((Nat.succ (n4 * (Nat.succ (Nat.succ 0)))) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ n0)) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ n0))))))))) → (n0 = 0))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ n1)) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + (Nat.succ n1))))))))) → (((∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → ((n0 = 0) → False)) ∧ (((n0 = 0) → False) → (∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ n1)) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + (Nat.succ n1))))))))) → (((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n0))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ n1)) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + (Nat.succ n1))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n0))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ n2)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + (Nat.succ n2))))))))) → (n2 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ n1)) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + (Nat.succ n1))))))))) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0))) ∧ ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ n1)) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + (Nat.succ n1))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → ((Nat.succ n1) = n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ n1)) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + (Nat.succ n1))))))))) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n2 = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3) + n2) = n1))))) → (n2 = (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n3) = n0)) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ n1)) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + (Nat.succ n1))))))))) → (((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n2 = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n3) + n2) = n1))))) → (n2 = (Nat.succ 0))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n3) = n0)) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ n1)) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + (Nat.succ n1))))))))) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → (n2 = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n3) + n2) = n1))))) → (n2 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ n1)) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + (Nat.succ n1))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n3)) ∧ (((n3 * n4) + n6) = n2))))) → ((((n3 = 0) → (n5 = n2)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) ∧ (∃ n6 : Nat, (((n3 * n6) + n5) = n2))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n1 * n6)) = ((n4 + n5) + (n1 * n7)))))))))))))))))))))))))))) :=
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
