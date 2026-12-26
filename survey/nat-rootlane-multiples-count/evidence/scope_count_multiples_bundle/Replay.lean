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
* 83 0
s 85
= 84 86
imp 87 10
all 88
imp 89 10
* 2 86
+ 91 82
= 4 92
imp 93 10
all 94
imp 95 10
imp 96 10
imp 90 97
imp 98 10
v n5
= 3 100
imp 101 10
all 102
imp 103 10
* 1 26
s 105
= 25 106
imp 107 10
all 108
imp 109 10
* 2 106
+ 111 14
= 33 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 110 117
imp 118 10
s 1
* 120 26
s 121
= 32 122
imp 123 10
all 124
imp 125 10
* 2 122
+ 127 6
= 33 128
imp 129 10
all 130
imp 131 10
imp 132 10
imp 126 133
imp 134 10
* 40 2
= 136 1
imp 137 10
all 138
imp 139 10
= 2 31
imp 140 141
imp 140 10
= 2 6
imp 143 144
imp 145 10
imp 142 146
imp 147 10
imp 135 148
imp 119 149
imp 104 150
all 151
all 152
all 153
= 4 82
= 2 82
imp 155 156
= 84 100
imp 158 10
all 159
imp 160 10
= 32 26
imp 162 10
all 163
imp 164 10
* 100 6
+ 166 2
= 167 14
imp 168 10
imp 165 169
imp 170 10
imp 171 10
all 172
imp 173 10
imp 161 174
imp 175 10
imp 157 176
imp 177 10
imp 154 178
imp 64 179
imp 99 180
all 181
all 182
all 183
all 184
all 185
imp 186 10
imp 81 187
imp 188 10"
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
= 8 0
imp 722 89
all 723
imp 724 89
imp 725 196
all 726
= 243 18
imp 728 89
all 729
imp 730 89
= 243 5
imp 732 89
all 733
imp 734 89
imp 731 735
imp 247 736
all 737
all 738
all 739
imp 731 247
imp 735 741
all 742
all 743
all 744
+ 17 153
+ 0 243
= 746 747
imp 748 89
all 749
imp 750 89
imp 751 89
all 752
imp 753 89
= 70 5
imp 755 89
all 756
imp 757 89
imp 754 758
all 759
all 760
* 132 5
+ 117 762
* 132 1
+ 17 764
= 763 765
imp 766 89
all 767
imp 768 89
imp 769 89
all 770
imp 771 89
+ 17 762
+ 117 764
= 773 774
imp 775 89
all 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 772 781
all 782
all 783
all 784
+ 69 1
= 786 117
imp 787 89
imp 428 788
imp 789 89
imp 790 89
all 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 234 796
all 797
all 798
= 17 0
= 5 0
imp 800 801
= 7 132
imp 803 89
all 804
imp 805 89
+ 353 1
= 807 132
imp 808 89
imp 806 809
imp 810 89
imp 811 89
all 812
imp 813 89
imp 498 814
imp 815 89
imp 802 816
imp 817 89
imp 790 818
all 819
all 820
all 821
all 822
imp 801 196
imp 230 793
imp 825 89
imp 824 826
imp 827 89
imp 828 89
all 829
imp 830 89
all 831
all 832
= 670 369
imp 834 89
all 835
imp 836 89
* 132 117
+ 838 17
= 839 369
imp 840 89
imp 837 841
imp 842 89
= 7 369
imp 844 89
all 845
imp 846 89
+ 762 1
= 848 369
imp 849 89
imp 847 850
imp 851 89
= 117 5
= 17 1
imp 854 89
imp 853 855
imp 856 89
imp 852 857
imp 843 858
all 859
all 860
all 861
all 862
all 863
all 864
= 1 117
imp 800 866
+ 243 5
= 868 132
imp 869 89
all 870
imp 871 89
imp 872 89
imp 428 873
imp 874 89
imp 498 875
imp 876 89
imp 867 877
imp 878 89
imp 879 790
imp 818 880
imp 498 881
all 882
all 883
all 884
all 885
imp 879 787
imp 818 887
all 888
all 889
all 890
all 891
= 1 17
imp 801 893
+ 70 5
= 895 117
imp 896 89
all 897
imp 898 89
imp 899 89
imp 384 900
imp 901 89
imp 230 902
imp 903 89
imp 894 904
imp 905 89
+ 132 243
= 746 907
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 906 914
all 915
all 916
all 917
imp 790 879
all 919
all 920
all 921
all 922
imp 906 89
all 924
imp 925 89
all 926
all 927
imp 197 113
imp 758 929
all 930
all 931
+ 17 132
* 369 5
+ 933 934
+ 17 117
* 369 1
+ 936 937
= 935 938
imp 939 89
all 940
imp 941 89
imp 942 89
all 943
imp 944 89
+ 132 934
+ 117 937
= 946 947
imp 948 89
all 949
imp 950 89
imp 951 89
all 952
imp 953 89
imp 945 954
all 955
all 956
all 957
all 958
imp 954 945
all 960
all 961
all 962
all 963
imp 758 754
all 965
all 966
+ 117 17
+ 968 764
= 763 969
imp 970 89
all 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 735
imp 735 976
imp 978 89
imp 977 979
imp 980 89
all 981
all 982
all 983
+ 936 1
= 985 5
imp 986 89
all 987
imp 988 89
imp 191 989
imp 772 990
all 991
all 992
all 993
+ 5 117
= 174 995
imp 996 89
all 997
imp 998 89
imp 999 113
imp 772 1000
all 1001
all 1002
all 1003
= 174 117
imp 1005 89
all 1006
imp 1007 89
imp 428 109
imp 1008 1009
imp 772 1010
all 1011
all 1012
all 1013
+ 117 934
+ 17 937
= 1015 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
= 946 1016
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 1023 1030
imp 954 1031
all 1032
all 1033
all 1034
all 1035
+ 17 243
= 746 1037
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
all 1044
all 1045
* 0 5
+ 117 1047
+ 17 48
= 1048 1049
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1056 109
imp 109 1056
imp 1058 89
imp 1057 1059
imp 1060 89
all 1061
all 1062
= 132 0
= 5 117
imp 1064 1065
= 221 369
imp 1067 89
all 1068
imp 1069 89
+ 937 17
= 1071 132
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 516 1076
imp 1077 89
imp 1070 1078
imp 1079 89
imp 1066 1080
imp 1081 89
imp 1064 893
+ 937 5
= 1084 117
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 847 1089
imp 1090 89
imp 1070 1091
imp 1092 89
imp 1083 1093
imp 1094 89
* 517 5
+ 369 1096
* 517 1
+ 132 1098
= 1097 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 109
imp 109 1106
imp 1108 89
imp 1107 1109
imp 1110 89
imp 1095 1111
imp 1082 1112
all 1113
all 1114
all 1115
all 1116
all 1117
imp 800 1065
+ 243 17
= 1120 132
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
imp 1008 1125
imp 1126 89
imp 498 1127
imp 1128 89
imp 1119 1129
imp 1130 89
imp 879 109
imp 1131 1132
all 1133
all 1134
all 1135
all 1136
= 895 0
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 384 1142
imp 1143 89
imp 230 1144
imp 1145 89
imp 824 1146
imp 1147 89
imp 1148 196
all 1149
all 1150
= 70 117
imp 1152 89
all 1153
imp 1154 89
imp 196 1155
imp 1155 196
imp 1157 89
imp 1156 1158
imp 1159 89
imp 906 1160
all 1161
all 1162
all 1163
= 48 5
imp 1165 89
all 1166
imp 1167 89
imp 1168 196
all 1169
= 243 566
imp 1171 89
all 1172
imp 1173 89
= 1 6
imp 1174 1175
imp 1174 89
= 1 5
imp 1177 1178
imp 1179 89
imp 1176 1180
imp 1181 89
imp 800 196
+ 153 1
= 1184 566
imp 1185 89
imp 806 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 498 1191
imp 1192 89
imp 1183 1193
imp 1194 89
imp 1182 1195
imp 818 1196
all 1197
all 1198
all 1199
all 1200
* 51 117
s 1202
= 221 1203
imp 1204 89
all 1205
imp 1206 89
* 1 1203
+ 1208 0
= 132 1209
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
imp 1207 1214
imp 1215 89
* 288 517
s 1217
= 174 1218
imp 1219 89
all 1220
imp 1221 89
* 1 1218
+ 1223 17
= 524 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1222 1229
imp 1230 89
s 288
* 1232 517
s 1233
= 7 1234
imp 1235 89
all 1236
imp 1237 89
* 1 1234
+ 1239 5
= 524 1240
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
imp 1238 1245
imp 1246 89
* 695 1
= 1248 288
imp 1249 89
all 1250
imp 1251 89
imp 1252 1175
imp 1252 89
imp 1254 1178
imp 1255 89
imp 1253 1256
imp 1257 89
imp 1247 1258
imp 1231 1259
imp 837 1260
all 1261
all 1262
all 1263
imp 1064 196
= 7 517
imp 1266 89
all 1267
imp 1268 89
+ 934 1
= 1270 17
imp 1271 89
imp 1269 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1070 1277
imp 1278 89
imp 1265 1279
imp 1280 89
imp 1264 1281
imp 330 1282
imp 1216 1283
all 1284
all 1285
all 1286
all 1287
all 1288
hyp
mp 721 1290 1290
mp 1289 1291 1290
intro 1292
intro 1293
= 25 17
imp 1295 89
all 1296
imp 1297 89
= 118 117
imp 1299 89
all 1300
imp 1301 89
= 369 0
imp 1303 196
= 221 517
imp 1305 89
all 1306
imp 1307 89
= 7 524
imp 1309 89
all 1310
imp 1311 89
+ 1096 1
= 1313 117
imp 1314 89
imp 1312 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1308 1320
imp 1321 89
imp 1304 1322
imp 1323 89
imp 629 1324
imp 1302 1325
= 25 132
imp 1327 89
all 1328
imp 1329 89
= 7 386
imp 1331 89
all 1332
imp 1333 89
* 1 386
+ 1335 5
= 517 1336
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
imp 1334 1341
imp 1342 89
= 517 0
imp 1344 196
= 221 524
imp 1346 89
all 1347
imp 1348 89
= 7 695
imp 1350 89
all 1351
imp 1352 89
* 524 5
+ 1354 1
= 1355 17
imp 1356 89
imp 1353 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
imp 1349 1362
imp 1363 89
imp 1345 1364
imp 1365 89
imp 1343 1366
imp 1330 1367
all 1368
= 174 132
imp 1370 89
all 1371
imp 1372 89
s 173
* 1374 369
s 1375
= 7 1376
imp 1377 89
all 1378
imp 1379 89
* 1 1376
+ 1381 5
= 517 1382
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
imp 1380 1387
imp 1388 89
= 1355 173
imp 1390 89
imp 1353 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1349 1396
imp 1397 89
imp 1345 1398
imp 1399 89
imp 1389 1400
imp 1373 1401
all 1402
imp 1369 1403
all 1404
= 2 117
imp 1406 89
all 1407
imp 1408 89
* 51 132
s 1410
= 7 1411
imp 1412 89
all 1413
imp 1414 89
* 1 1411
+ 1416 5
= 369 1417
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
imp 1415 1422
imp 1423 89
= 1313 0
imp 1425 89
imp 1312 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1308 1431
imp 1432 89
imp 1304 1433
imp 1434 89
imp 1424 1435
imp 1409 1436
all 1437
ind 1369
= 1355 0
imp 1440 89
imp 1353 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
imp 1349 1446
imp 1447 89
imp 1345 1448
imp 1449 89
= 221 1411
imp 1451 89
all 1452
imp 1453 89
+ 1416 0
= 369 1455
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
imp 1454 1460
imp 1461 89
* 51 369
s 1463
= 174 1464
imp 1465 89
all 1466
imp 1467 89
* 1 1464
+ 1469 17
= 517 1470
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
imp 1468 1475
imp 1476 89
= 7 1464
imp 1478 89
all 1479
imp 1480 89
+ 1469 5
= 517 1482
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
imp 1481 1487
imp 1488 89
imp 1489 109
imp 1477 1490
* 51 517
s 1492
= 174 1493
imp 1494 89
all 1495
imp 1496 89
* 1 1493
+ 1498 17
= 524 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1497 1504
imp 1505 89
= 7 1493
imp 1507 89
all 1508
imp 1509 89
+ 1498 5
= 524 1511
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
imp 1510 1516
imp 1517 89
imp 1518 109
imp 1506 1519
all 1520
* 288 524
s 1522
= 174 1523
imp 1524 89
all 1525
imp 1526 89
* 1 1523
+ 1528 17
= 695 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1527 1534
imp 1535 89
= 7 1523
imp 1537 89
all 1538
imp 1539 89
+ 1528 5
= 695 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1540 1546
imp 1547 89
imp 1548 109
imp 1536 1549
all 1550
all 1551
v n9
= 1553 467
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 465 1558
imp 1559 89
= 1553 622
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
imp 621 1565
imp 1566 89
imp 1567 109
imp 1560 1568
all 1569
all 1570
all 1571
spec 635 132 1290
spec 1572 117 1573
spec 1552 0 1574
spec 1521 1 1575
spec 1491 0 1576
mp 1424 1577 1290
mp 1462 1578 1290
refl 1
law 1580
subst 1178 1 0 1579 1581
* 517 0
+ 1583 1
= 1584 0
imp 1585 89
imp 1312 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1308 1591
= 0 0
imp 1303 1593
refl 0
law 1595
intro 1596
mp 1594 1290 1597
* 369 0
+ 1599 0
= 1600 0
imp 1601 89
imp 1308 1602
imp 1603 89
spec 1589 0 1290
mp 1308 1290 1290
+ 1583 0
= 1607 1
+ 0 0
add0 0
law 1610
+ 1 0
= 1607 1612
mul0 369
law 1614
refl 1600
law 1616
subst 1613 1599 0 1615 1617
subst 1608 1609 0 1611 1618
mp 1601 1606 1619
intro 1620
mp 1604 1605 1621
intro 1622
intro 1623
mp 1592 1598 1624
intro 1625
subst 1450 0 1 1582 1626
intro 1627
intro 1628
gen 1629
mp 1438 1439 1630
= 7 1218
imp 1632 89
all 1633
imp 1634 89
+ 1223 5
= 524 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
imp 1635 1641
imp 1642 89
imp 1643 89
all 1644
imp 704 89
all 1646
imp 1647 89
= 1553 323
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
imp 312 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
all 1658
spec 340 369 1290
spec 1659 132 1660
spec 1648 5 1661
= 524 0
imp 1663 801
= 221 695
imp 1665 89
all 1666
imp 1667 89
= 7 1553
imp 1669 89
all 1670
imp 1671 89
* 695 17
+ 1673 1
= 1674 288
imp 1675 89
imp 1672 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1668 1681
imp 1682 89
imp 1664 1683
imp 1684 89
imp 1252 199
imp 1254 109
imp 1687 89
imp 1686 1688
imp 1689 89
imp 1663 196
* 695 5
+ 1692 1
= 1693 117
imp 1694 89
imp 1672 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1668 1700
imp 1701 89
imp 1691 1702
imp 1703 89
= 695 0
imp 1705 801
= 221 1553
imp 1707 89
all 1708
imp 1709 89
v n10
= 7 1711
imp 1712 89
all 1713
imp 1714 89
* 1553 17
+ 1716 1
= 1717 132
imp 1718 89
imp 1715 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1710 1724
imp 1725 89
imp 1706 1726
imp 1727 89
* 1553 1
= 1729 566
imp 1730 89
all 1731
imp 1732 89
imp 1733 1175
imp 1733 89
imp 1735 1178
imp 1736 89
imp 1734 1737
imp 1738 89
imp 1705 196
* 1553 5
+ 1741 1
= 1742 566
imp 1743 89
imp 1715 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1710 1749
imp 1750 89
imp 1740 1751
imp 1752 89
imp 1739 1753
imp 1728 1754
= 1553 0
imp 1756 801
= 221 1711
imp 1758 89
all 1759
imp 1760 89
v n11
= 7 1762
imp 1763 89
all 1764
imp 1765 89
* 1711 17
+ 1767 1
= 1768 369
imp 1769 89
imp 1766 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1761 1775
imp 1776 89
imp 1757 1777
imp 1778 89
* 1711 1
= 1780 568
imp 1781 89
all 1782
imp 1783 89
imp 1784 1175
imp 1784 89
imp 1786 1178
imp 1787 89
imp 1785 1788
imp 1789 89
imp 1756 196
* 1711 5
+ 1792 1
= 1793 568
imp 1794 89
imp 1766 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 1761 1800
imp 1801 89
imp 1791 1802
imp 1803 89
imp 1790 1804
imp 1779 1805
all 1806
= 807 517
imp 1808 89
imp 806 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 498 1814
imp 1815 89
imp 802 1816
imp 1817 89
s 517
= 243 1819
imp 1820 89
all 1821
imp 1822 89
imp 1823 1175
imp 1823 89
imp 1825 1178
imp 1826 89
imp 1824 1827
imp 1828 89
= 1184 1819
imp 1830 89
imp 806 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 498 1836
imp 1837 89
imp 1183 1838
imp 1839 89
imp 1829 1840
imp 1818 1841
all 1842
all 1843
spec 1200 17 1290
spec 1844 524 1845
spec 1807 1 1846
spec 1755 5 1847
= 118 369
imp 1849 89
all 1850
imp 1851 89
= 133 517
imp 1853 89
all 1854
imp 1855 89
* 566 524
s 1857
= 7 1858
imp 1859 89
all 1860
imp 1861 89
* 1 1858
+ 1863 5
= 695 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
imp 1862 1869
imp 1870 89
= 1742 132
imp 1872 89
imp 1715 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1710 1878
imp 1879 89
imp 1740 1880
imp 1881 89
imp 1871 1882
imp 1856 1883
spec 1884 1 1290
= 118 288
imp 1886 89
all 1887
imp 1888 89
= 133 566
imp 1890 89
all 1891
imp 1892 89
= 567 5
imp 1894 89
all 1895
imp 1896 89
imp 1897 640
imp 1893 1898
+ 369 1
= 1900 17
imp 1901 89
all 1902
imp 1903 89
= 1900 5
imp 1905 89
all 1906
imp 1907 89
imp 113 1908
imp 1904 1909
all 1910
spec 130 17 1290
spec 1911 173 1912
spec 1899 132 1913
spec 107 17 1290
mp 1889 1914 1915
mp 837 1916 1290
mp 1852 1885 1917
mp 1643 1918 1290
mp 1704 1848 1919
= 174 1234
imp 1921 89
all 1922
imp 1923 89
+ 1239 17
= 524 1925
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
imp 1924 1930
imp 1931 89
= 567 517
imp 1933 89
all 1934
imp 1935 89
= 174 1858
imp 1937 89
all 1938
imp 1939 89
+ 1863 17
= 695 1941
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
imp 1940 1946
imp 1947 89
s 566
* 1949 524
s 1950
= 7 1951
imp 1952 89
all 1953
imp 1954 89
* 1 1951
+ 1956 5
= 695 1957
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
imp 1955 1962
imp 1963 89
imp 1964 1739
imp 1948 1965
imp 1936 1966
+ 568 1
= 1968 524
imp 1969 89
all 1970
imp 1971 89
* 568 695
s 1973
= 174 1974
imp 1975 89
all 1976
imp 1977 89
* 1 1974
+ 1979 17
= 1553 1980
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
imp 1978 1985
imp 1986 89
s 568
* 1988 695
s 1989
= 7 1990
imp 1991 89
all 1992
imp 1993 89
* 1 1990
+ 1995 5
= 1553 1996
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
imp 1994 2001
imp 2002 89
imp 2003 1790
imp 1987 2004
imp 1972 2005
all 2006
= 670 695
imp 2008 89
all 2009
imp 2010 89
* 288 1553
s 2012
= 174 2013
imp 2014 89
all 2015
imp 2016 89
* 1 2013
+ 2018 17
= 1711 2019
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
imp 2017 2024
imp 2025 89
* 1232 1553
s 2027
= 7 2028
imp 2029 89
all 2030
imp 2031 89
* 1 2028
+ 2033 5
= 1711 2034
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
imp 2032 2039
imp 2040 89
* 1762 1
= 2042 288
imp 2043 89
all 2044
imp 2045 89
imp 2046 1175
imp 2046 89
imp 2048 1178
imp 2049 89
imp 2047 2050
imp 2051 89
imp 2041 2052
imp 2026 2053
imp 2011 2054
all 2055
all 2056
spec 2057 17 1290
spec 2007 1 2058
spec 1967 5 2059
mp 837 2060 1290
mp 1643 2061 1290
mp 1932 2062 1290
mp 1690 1920 2063
mp 1685 1290 2064
intro 2065
gen 2066
mp 1645 1662 2067
intro 2068
dne 2069
intro 2070
intro 2071
gen 2072
intro 2073
gen 2074
mp 1405 1631 2075
spec 1369 5 2076
spec 1326 1 2077
spec 97 5 1290
mp 1298 2078 2079
mp 330 2080 1290
intro 2081
intro 2082
intro 2083
gen 2084
gen 2085
gen 2086
gen 2087
gen 2088
mp 1289 1294 2089
intro 2090
imp 800 89
mp 815 1290 1290
intro 2093
intro 2094
mp 817 1290 2095
intro 2096
dne 2097
= 0 17
imp 2099 89
= 0 1
imp 2101 89
imp 2102 234
imp 102 2103
spec 215 0 1290
spec 2104 17 2105
spec 102 17 1290
mp 1409 2106 2107
subst 196 0 17 1290 1596
mp 800 1290 2109
intro 2110
mp 2100 2108 2111
mp 498 2098 2112
= 117 0
imp 2114 801
= 152 568
imp 2116 89
imp 847 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 364 2122
imp 2123 89
imp 2115 2124
imp 2125 89
= 198 117
imp 2127 89
= 1270 1819
imp 2129 89
imp 1269 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 1070 2135
imp 2136 89
imp 1265 2137
imp 2138 89
= 764 568
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
= 5 173
imp 2143 2145
= 5 17
imp 2144 2147
imp 2148 89
imp 2146 2149
mp 2148 1290 1290
intro 2151
intro 2152
mp 2150 1290 2153
intro 2154
dne 2155
= 0 198
imp 234 2102
spec 194 0 1290
spec 2158 198 2159
spec 225 1 1290
mp 225 2160 2161
= 198 0
imp 2163 2143
imp 2143 2163
imp 2165 89
imp 2164 2166
= 198 566
imp 2114 2168
s 6
+ 2170 1
= 2171 132
imp 2172 89
all 2173
imp 2174 89
+ 764 6
= 2176 568
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2175 2181
imp 2182 89
imp 364 2183
imp 2184 89
imp 2169 2185
imp 2186 89
= 1 568
imp 1064 2188
= 1084 1819
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 847 2194
imp 2195 89
imp 1070 2196
imp 2197 89
imp 2189 2198
imp 2199 89
= 937 1819
imp 2201 89
all 2202
imp 2203 89
imp 196 2204
imp 2204 196
imp 2206 89
imp 2205 2207
imp 2208 89
imp 2200 2209
= 1 1819
imp 801 2211
s 524
= 895 2213
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
imp 384 2218
imp 2219 89
imp 230 2220
imp 2221 89
imp 2212 2222
imp 2223 89
= 70 2213
imp 2225 89
all 2226
imp 2227 89
imp 196 2228
imp 2228 196
imp 2230 89
imp 2229 2231
imp 2232 89
imp 2224 2233
all 2234
spec 1163 566 1290
spec 2235 117 2236
spec 2210 198 2237
+ 353 198
= 2239 566
imp 2240 89
imp 2175 2241
imp 2242 89
+ 838 1
= 2244 568
imp 2245 89
imp 847 2246
imp 2247 89
imp 2248 2200
imp 1303 2211
+ 1098 5
= 2251 2213
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
imp 1269 2256
imp 2257 89
imp 1308 2258
imp 2259 89
imp 2250 2260
imp 2261 89
imp 2132 2262
all 2263
= 786 2213
imp 2265 89
imp 428 2266
imp 2267 89
= 1 2213
imp 800 2269
s 695
= 868 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 428 2276
imp 2277 89
imp 498 2278
imp 2279 89
imp 2270 2280
imp 2281 89
imp 2268 2282
all 2283
all 2284
spec 922 566 1290
spec 2285 117 2286
spec 2264 17 2287
spec 2249 198 2288
= 6 1
imp 2290 89
+ 1374 1
= 2292 5
imp 2293 89
all 2294
imp 2295 89
imp 2291 2296
imp 191 2297
spec 215 198 1290
spec 2298 117 2299
mp 806 2300 1290
mp 2128 2301 1290
mp 2175 1290 2302
+ 838 6
= 2304 1
s 807
+ 838 5
s 2307
= 2308 198
refl 2306
law 2310
subst 2309 807 132 1290 2311
* 17 117
+ 1 2313
+ 51 2314
= 1 2308
= 2308 1
+ 2314 51
* 117 132
+ 5 2319
+ 2320 51
= 2321 1
+ 51 2313
+ 1 2323
+ 5 221
+ 51 8
= 2325 2326
spec 34 1 1290
spec 33 51 2328
spec 2327 2313 2329
+ 2313 51
+ 1 2331
+ 2319 51
+ 5 2333
= 2334 8
+ 2319 1
+ 1 2319
= 2336 2337
spec 15 2313 1290
spec 2338 51 2339
refl 2332
law 2341
subst 2335 2331 2323 2340 2342
+ 2320 1
+ 5 2336
= 2344 2345
spec 23 1 1290
spec 22 2313 2347
spec 2346 51 2348
subst 2322 2332 2324 2343 2349
subst 2322 2324 2315 2330 2350
s 2314
= 1 2321
+ 2314 0
s 2354
+ 2320 0
s 2356
= 2357 198
add0 2314
law 2359
refl 2355
law 2361
subst 2358 2354 2314 2360 2362
addS 2314 0
law 2364
subst 2322 2355 2352 2363 2365
refl 2318
law 2367
subst 2353 2318 2352 2366 2368
= 2307 1
+ 2313 1
spec 2338 1 2339
= 2307 13
* 1 132
= 764 2374
spec 66 117 1290
spec 2375 17 2376
refl 807
law 2378
subst 2373 353 2313 2377 2379
subst 2370 2371 2314 2372 2380
subst 2309 807 2314 2381 2311
subst 2317 2352 2318 2369 2382
subst 2317 2318 2315 2351 2383
subst 2316 2306 2315 2384 2311
+ 2313 221
+ 51 5
+ 2319 2387
= 2388 1
+ 51 2371
+ 2319 5
+ 51 2391
= 2392 221
refl 2390
law 2394
subst 2393 2371 2314 2372 2395
+ 2319 221
+ 51 2336
= 2397 2398
* 132 369
+ 2400 8
+ 2400 1
+ 5 2402
= 2401 2403
all 2404
spec 34 2313 1290
spec 2405 51 2406
spec 2399 1 2407
subst 2389 2390 2315 2396 2408
+ 2313 198
+ 2319 6
= 2411 2336
+ 1 51
spec 15 1 1290
spec 14 51 2414
+ 5 51
= 1 2416
= 2416 1
s 1612
+ 5 0
s 2420
= 2421 198
add0 1
law 2423
refl 2419
law 2425
subst 2422 1612 1 2424 2426
addS 1 0
law 2428
subst 2418 2419 198 2427 2429
refl 2413
law 2431
subst 2417 2413 198 2430 2432
subst 2290 2413 221 2415 2433
refl 2410
law 2435
subst 2412 198 221 2434 2436
+ 1 6
= 2304 2438
refl 2239
law 2440
subst 2439 353 2313 2377 2441
subst 2305 2410 2386 2437 2442
subst 2305 2386 2315 2409 2443
subst 2305 2315 2306 2385 2444
subst 2305 2306 566 2312 2445
mp 2240 2303 2446
intro 2447
mp 2243 2289 2448
mp 2187 2238 2449
mp 2165 1290 1290
intro 2451
intro 2452
mp 2167 2450 2453
intro 2454
dne 2455
mp 2143 2456 1290
refl 198
law 2458
subst 1175 198 0 2457 2459
mp 2157 2162 2460
intro 2461
dne 2462
intro 2463
mp 2144 2156 2464
refl 5
law 2466
subst 893 5 17 2465 2467
imp 1064 2114
* 369 132
+ 2470 1
= 2471 1819
imp 2472 89
imp 1269 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 1070 2478
imp 2479 89
imp 2469 2480
imp 2481 89
imp 2248 2482
imp 1303 801
* 517 17
+ 2485 1
= 2486 2213
imp 2487 89
imp 1312 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 1308 2493
imp 2494 89
imp 2484 2495
imp 2496 89
imp 2132 2497
all 2498
= 807 2271
imp 2500 89
imp 806 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 498 2506
imp 2507 89
imp 802 2508
imp 2509 89
imp 2268 2510
all 2511
all 2512
spec 822 566 1290
spec 2513 117 2514
spec 2499 17 2515
spec 2483 198 2516
mp 2243 2517 2448
subst 2139 17 5 2468 2518
mp 2126 1290 2519
intro 2520
mp 2146 1290 1290
intro 2522
intro 2523
mp 2150 1290 2524
intro 2525
dne 2526
* 117 173
= 2528 566
spec 2141 173 1290
* 132 288
= 2531 1
+ 2528 0
= 2533 566
imp 2534 89
imp 364 2535
= 0 117
imp 2537 89
= 2 132
imp 2539 89
all 2540
imp 2541 89
spec 2104 117 2105
spec 102 117 1290
mp 2542 2543 2544
subst 196 0 117 1290 1596
mp 2114 1290 2546
intro 2547
mp 2538 2545 2548
mp 364 1290 2549
+ 2531 0
= 2551 1
+ 353 117
+ 838 132
= 2554 1
= 2554 2244
subst 1175 198 117 1290 2459
refl 2553
law 2558
subst 2556 117 198 2557 2559
subst 2555 2239 566 2446 2560
+ 2313 117
= 1 2554
+ 1 132
= 2554 2564
subst 2565 353 2313 2377 2559
subst 2563 2553 2562 2566 2559
+ 51 17
* 117 2568
+ 51 117
* 132 2570
= 2571 1
+ 117 2313
= 133 2564
spec 15 117 1290
spec 2574 2313 2575
* 117 51
+ 2577 353
* 132 51
+ 2579 838
= 2580 1
+ 117 353
+ 132 838
= 2583 133
refl 2582
law 2585
subst 2584 353 2313 2377 2586
+ 1 838
= 2580 2588
spec 53 117 1290
refl 2578
law 2591
subst 2589 2577 117 2590 2592
subst 2581 2582 2573 2587 2593
* 132 221
+ 2579 764
= 2595 2596
* 369 8
+ 934 937
= 2598 2599
all 2600
spec 74 117 1290
spec 2601 51 2602
spec 2597 17 2603
subst 2572 2578 2573 2594 2604
subst 2572 2573 2562 2576 2605
= 2531 764
= 288 1
+ 17 51
+ 1 117
= 118 2610
spec 15 17 1290
spec 2611 51 2612
+ 117 51
= 1 2614
= 2614 1
+ 17 0
s 2617
+ 117 0
s 2619
= 2620 198
add0 17
law 2622
refl 2618
law 2624
subst 2621 2617 17 2623 2625
addS 17 0
law 2627
subst 2616 2618 173 2626 2628
refl 2609
law 2630
subst 2615 2609 173 2629 2631
subst 2608 2609 2568 2613 2632
refl 2528
law 2634
subst 2607 173 2568 2633 2635
subst 2532 2569 2562 2606 2636
subst 2532 2562 2553 2567 2637
subst 2532 2553 566 2561 2638
= 1 2531
subst 2640 2528 2562 2637 2635
+ 2562 0
add0 2562
law 2643
= 2551 1612
refl 2533
law 2646
subst 2645 2528 2562 2637 2647
subst 2552 2642 2562 2644 2648
subst 2552 2562 2528 2641 2649
subst 2552 2528 566 2639 2650
mp 2534 2550 2651
intro 2652
mp 2534 1290 1290
intro 2654
intro 2655
mp 2536 2653 2656
intro 2657
dne 2658
= 1 2551
subst 2660 2533 2562 2649 2647
subst 2532 2562 2533 2661 2637
subst 2532 2533 566 2659 2662
mp 2529 2530 2663
intro 2664
mp 2143 2527 2665
subst 893 5 173 2666 2467
imp 2536 89
+ 2531 1
= 2669 568
imp 2670 89
imp 847 2671
imp 2672 89
= 288 0
imp 1064 2674
* 369 566
+ 2676 1
= 2677 1819
imp 2678 89
imp 1269 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 1070 2684
imp 2685 89
imp 2675 2686
imp 2687 89
imp 2673 2688
spec 2499 173 2515
spec 2689 0 2690
mp 2668 2691 2653
subst 2139 173 5 2667 2692
mp 2126 1290 2693
intro 2694
mp 2128 2521 2695
intro 2696
dne 2697
intro 2698
mp 808 1290 1290
intro 2700
intro 2701
mp 810 1290 2702
intro 2703
dne 2704
mp 808 2699 2705
intro 2706
mp 806 1290 1290
intro 2708
intro 2709
mp 810 1290 2710
intro 2711
dne 2712
mp 806 2707 2713
intro 2714
mp 811 2715 1290
mp 2126 1290 2716
intro 2717
gen 2718
mp 813 2113 2719
intro 2720
dne 2721
mp 1195 1290 2722
intro 2723
mp 802 1290 1290
intro 2725
intro 2726
mp 817 1290 2727
intro 2728
dne 2729
mp 800 2730 1290
mp 1179 1290 1290
intro 2732
intro 2733
mp 1181 1290 2734
intro 2735
dne 2736
= 0 288
= 221 566
imp 2739 89
all 2740
imp 2741 89
spec 2158 288 2159
spec 225 117 1290
mp 2742 2743 2744
= 1 566
= 48 566
imp 2747 89
all 2748
imp 2749 89
spec 1169 288 1290
= 59 568
imp 2752 89
all 2753
imp 2754 89
subst 2755 17 0 1290 1290
mp 2750 2751 2756
refl 288
law 2758
subst 2746 288 0 2757 2759
mp 2738 2745 2760
intro 2761
dne 2762
intro 2763
mp 1177 2737 2764
subst 109 5 0 2731 2765
intro 2766
mp 1183 1290 2767
spec 2158 17 2159
mp 498 2769 1290
refl 17
law 2771
subst 866 17 0 1290 2772
mp 2099 2770 2773
intro 2774
dne 2775
intro 2776
mp 1192 2768 2777
intro 2778
mp 1195 1290 2779
intro 2780
mp 2092 2724 2781
intro 2782
dne 2783
intro 2784
intro 2785
gen 2786
gen 2787
gen 2788
gen 2789
mp 1201 2091 2790
intro 2791
spec 49 1 1290
= 1 1047
refl 48
law 2795
subst 2794 48 5 1290 2796
subst 854 48 0 2793 2797
mp 801 1290 2798
intro 2799
gen 2800
mp 1167 1290 2801
intro 2802
dne 2803
intro 2804
gen 2805
mp 1170 2792 2806
intro 2807
+ 132 153
= 2809 747
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
+ 0 764
= 773 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 735
spec 760 5 1290
spec 2825 17 2826
+ 369 762
= 2828 765
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
+ 17 934
= 2836 947
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 1023 2843
all 2844
spec 784 5 1290
spec 2845 1 2846
spec 782 17 2847
+ 369 764
= 773 2849
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 879 2856
= 1 132
imp 801 2858
= 895 369
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
imp 384 2864
imp 2865 89
imp 230 2866
imp 2867 89
imp 2859 2868
imp 2869 89
+ 517 243
= 746 2871
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2870 2878
all 2879
spec 917 17 1290
spec 2880 5 2881
spec 2857 1 2882
mp 906 2883 1290
mp 914 2848 2884
subst 2835 1 0 1290 2885
mp 2816 2827 2886
intro 2887
mp 1156 1290 2888
= 868 0
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 428 2894
imp 2895 89
imp 498 2896
imp 2897 89
imp 1183 2898
imp 2899 89
imp 2900 89
all 2901
imp 1148 89
all 2903
imp 2904 89
spec 927 0 1290
spec 2905 5 2906
imp 2114 196
+ 764 5
= 2909 0
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
imp 806 2914
imp 2915 89
imp 364 2916
imp 2917 89
imp 2908 2918
imp 2919 89
imp 2920 196
spec 1150 17 1290
spec 2921 1 2922
mp 2900 2923 1290
= 2828 2817
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 109
imp 109 2931
imp 2933 89
imp 2932 2934
= 17 132
imp 2114 2936
= 670 132
imp 2938 89
all 2939
imp 2940 89
+ 764 117
= 2942 369
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 2941 2947
imp 2948 89
imp 364 2949
imp 2950 89
imp 2937 2951
imp 2952 89
+ 517 934
+ 0 937
= 2954 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 854
imp 854 2962
imp 2964 89
imp 2963 2965
imp 2966 89
imp 2920 2967
imp 2953 2968
= 5 369
imp 1064 2970
= 1071 517
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
imp 516 2976
imp 2977 89
imp 1070 2978
imp 2979 89
imp 2971 2980
imp 2981 89
= 1084 0
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 847 2987
imp 2988 89
imp 1070 2989
imp 2990 89
imp 1265 2991
imp 2992 89
+ 524 1096
+ 0 1098
= 2994 2995
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 109
imp 109 3002
imp 3004 89
imp 3003 3005
imp 3006 89
imp 2993 3007
imp 2982 3008
all 3009
= 5 517
imp 1303 3011
+ 1098 17
= 3013 524
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 688 3018
imp 3019 89
imp 1308 3020
imp 3021 89
imp 3012 3022
imp 3023 89
imp 1303 893
= 2251 117
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 1269 3030
imp 3031 89
imp 1308 3032
imp 3033 89
imp 3025 3034
imp 3035 89
+ 695 1354
* 524 1
+ 132 3038
= 3037 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 109
imp 109 3046
imp 3048 89
imp 3047 3049
imp 3050 89
imp 3036 3051
imp 3024 3052
all 3053
all 3054
imp 1344 1065
= 174 524
imp 3057 89
all 3058
imp 3059 89
+ 3038 17
= 3061 132
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3060 3066
imp 3067 89
imp 1349 3068
imp 3069 89
imp 3056 3070
imp 3071 89
imp 1344 893
+ 3038 5
= 3074 117
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
imp 1312 3079
imp 3080 89
imp 1349 3081
imp 3082 89
imp 3073 3083
imp 3084 89
+ 369 1692
+ 132 1248
= 3086 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 109
imp 109 3094
imp 3096 89
imp 3095 3097
imp 3098 89
imp 3085 3099
imp 3072 3100
all 3101
all 3102
all 3103
spec 1117 17 1290
spec 3104 117 3105
spec 3055 0 3106
spec 3010 5 3107
spec 2969 1 3108
mp 1131 3109 1290
mp 2900 3110 1290
mp 2932 1290 1290
intro 3112
intro 3113
mp 2935 3111 3114
intro 3115
dne 3116
= 243 132
imp 3118 89
all 3119
imp 3120 89
= 764 5
imp 3122 89
all 3123
imp 3124 89
= 2836 2955
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3125 3132
spec 966 17 1290
spec 3133 117 3134
mp 3121 3135 1290
mp 2931 3117 3136
subst 854 1 0 2924 3137
mp 801 1290 3138
intro 3139
gen 3140
mp 2902 2907 3141
intro 3142
dne 3143
intro 3144
mp 1157 2889 3145
intro 3146
intro 3147
gen 3148
gen 3149
gen 3150
mp 1164 2808 3151
intro 3152
imp 801 1593
+ 70 0
= 3155 0
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 230 3160
imp 3161 89
imp 230 3162
imp 3163 89
imp 3154 3164
imp 3165 89
= 1120 0
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 1008 3171
imp 3172 89
imp 498 3173
imp 3174 89
imp 802 3175
imp 3176 89
imp 2900 109
imp 3177 3178
+ 764 17
= 3180 0
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 1373 3185
imp 3186 89
imp 364 3187
imp 3188 89
imp 2115 3189
imp 3190 89
imp 2920 109
imp 3191 3192
all 3193
all 3179
all 3195
spec 1136 0 1290
spec 3196 5 3197
spec 3194 1 3198
spec 3179 0 3199
mp 1148 3200 1290
mp 3154 1290 1597
mp 230 1290 1290
* 5 0
+ 3204 0
= 3205 0
spec 3157 0 1290
* 17 0
+ 3208 0
= 3209 1
= 3209 1612
mul0 5
law 3212
refl 3205
law 3214
subst 3211 3204 0 3213 3215
subst 3210 1609 0 1611 3216
mp 3206 3207 3217
intro 3218
mp 3159 3203 3219
intro 3220
intro 3221
mp 3163 3202 3222
intro 3223
mp 3166 3201 3224
intro 3225
gen 3226
gen 3227
mp 1151 3153 3228
intro 3229
imp 2941 1122
imp 3231 89
= 3180 369
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
imp 1373 3237
imp 3238 89
= 117 17
imp 837 3234
imp 3241 89
imp 3240 89
imp 109 3243
= 567 369
imp 3245 89
all 3246
imp 3247 89
+ 762 117
= 3249 369
imp 3250 89
imp 3248 3251
imp 3252 89
= 1968 517
imp 3254 89
all 3255
imp 3256 89
* 369 17
+ 3258 132
= 3259 517
imp 3260 89
imp 3257 3261
imp 3262 89
= 1270 517
imp 3264 89
imp 1269 3265
imp 3266 89
= 132 1
imp 3268 89
imp 37 3269
imp 3270 89
imp 3267 3271
imp 3263 3272
+ 1819 1
= 3274 524
imp 3275 89
all 3276
imp 3277 89
* 517 117
+ 3279 369
= 3280 524
imp 3281 89
imp 3278 3282
imp 3283 89
= 1313 524
imp 3285 89
imp 1312 3286
imp 3287 89
= 369 1
imp 3289 89
imp 853 3290
imp 3291 89
imp 3288 3292
imp 3284 3293
all 3294
* 524 132
+ 3296 17
= 3297 695
imp 3298 89
imp 2011 3299
imp 3300 89
= 1355 695
imp 3302 89
imp 1353 3303
imp 3304 89
= 132 5
imp 3306 855
imp 3307 89
imp 3305 3308
imp 3301 3309
all 3310
all 3311
= 670 1553
imp 3313 89
all 3314
imp 3315 89
* 695 117
+ 3317 17
= 3318 1553
imp 3319 89
imp 3316 3320
imp 3321 89
= 1693 1553
imp 3323 89
imp 1672 3324
imp 3325 89
imp 3326 857
imp 3322 3327
all 3328
all 3329
all 3330
= 839 1711
imp 3332 89
imp 837 3333
imp 3334 89
= 848 1711
imp 3336 89
imp 847 3337
imp 3338 89
imp 3339 857
imp 3335 3340
all 3341
all 3342
all 3343
all 3344
spec 864 369 1290
spec 3345 132 3346
spec 3331 5 3347
spec 3312 117 3348
spec 3295 1 3349
spec 3273 17 3350
mp 3253 3351 1290
mp 3242 3352 1290
mp 3240 1290 1290
intro 3354
intro 3355
mp 3244 3353 3356
intro 3357
dne 3358
intro 3359
mp 837 1290 1290
mp 3233 3361 1290
intro 3362
mp 3242 3360 3363
mp 3240 1290 3364
intro 3365
gen 3366
mp 3235 1290 3367
intro 3368
dne 3369
intro 3370
mp 3236 1290 1290
intro 3372
intro 3373
mp 3238 1290 3374
intro 3375
dne 3376
mp 3236 3371 3377
intro 3378
mp 1373 1290 1290
intro 3380
intro 3381
mp 3238 1290 3382
intro 3383
dne 3384
mp 1373 3379 3385
intro 3386
= 5 132
imp 2114 3388
imp 364 3239
imp 3390 89
imp 3389 3391
mp 3390 1290 1290
intro 3393
intro 3394
mp 3392 1290 3395
intro 3396
dne 3397
mp 364 3398 2549
mp 3239 3387 3399
intro 3400
mp 2941 1290 1290
mp 1121 3402 1290
intro 3403
mp 3232 3401 3404
mp 37 1290 3405
intro 3406
gen 3407
mp 1123 1290 3408
intro 3409
dne 3410
intro 3411
mp 1124 1290 1290
intro 3413
intro 3414
mp 1126 1290 3415
intro 3416
dne 3417
mp 1124 3412 3418
intro 3419
mp 1008 1290 1290
intro 3421
intro 3422
mp 1126 1290 3423
intro 3424
dne 3425
mp 1008 3420 3426
intro 3427
mp 1128 1290 1290
intro 3429
intro 3430
mp 1130 1290 3431
intro 3432
dne 3433
mp 498 3434 2112
mp 1127 3428 3435
mp 109 1290 3436
intro 3437
mp 867 1290 1290
intro 3439
intro 3440
mp 878 1290 3441
intro 3442
dne 3443
mp 800 3444 1290
subst 1178 1 117 3445 1581
mp 1119 1290 1290
intro 3447
intro 3448
mp 1130 1290 3449
intro 3450
dne 3451
mp 800 3452 1290
subst 854 117 1 3446 3453
mp 109 1290 3454
intro 3455
mp 2092 3438 3456
intro 3457
dne 3458
intro 3459
intro 3460
gen 3461
gen 3462
gen 3463
gen 3464
mp 1137 3230 3465
intro 3466
imp 1064 89
+ 117 1096
+ 17 1098
= 3469 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
+ 132 1354
+ 17 3038
= 3478 3479
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
= 670 517
imp 3487 89
all 3488
imp 3489 89
imp 1269 854
imp 3490 3491
imp 3486 3492
+ 117 1692
+ 17 1248
= 3494 3495
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 1312 109
imp 3060 3503
imp 3502 3504
all 3505
spec 1013 132 1290
spec 3506 5 3507
spec 3493 1 3508
= 1097 3470
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
+ 369 1098
= 3469 3517
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
+ 517 3038
= 3478 3525
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
+ 517 1354
= 3533 3479
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 3486
imp 3532 3541
+ 117 1248
= 3086 3543
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
= 3086 3495
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3502 3557
imp 3550 3558
all 3559
+ 132 1741
+ 117 1729
= 3561 3562
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
+ 117 1741
+ 17 1729
= 3570 3571
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
= 3561 3571
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3578 3585
imp 3569 3586
all 3587
all 3588
spec 1035 132 1290
spec 3589 5 3590
spec 3560 117 3591
spec 3542 1 3592
imp 1303 2858
= 2251 369
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 1269 3599
imp 3600 89
imp 1308 3601
imp 3602 89
imp 3594 3603
imp 3604 89
+ 17 1354
= 3606 3525
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3605 3613
= 1 369
imp 801 3615
= 895 517
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
imp 384 3621
imp 3622 89
imp 230 3623
imp 3624 89
imp 3616 3625
imp 3626 89
+ 524 243
= 746 3628
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3627 3635
all 3636
spec 917 117 1290
spec 3637 132 3638
spec 3614 5 3639
mp 1082 3640 1290
mp 3524 3593 3641
+ 132 1096
= 3643 3470
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
+ 369 3038
= 3533 3651
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
+ 369 1354
= 3659 3479
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 3540
imp 3658 3667
+ 524 1692
= 3669 3543
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
= 3669 3495
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3502 3683
imp 3676 3684
all 3685
spec 3589 117 3590
spec 3686 17 3687
spec 3668 1 3688
mp 1106 3689 1290
+ 17 1096
= 3691 1099
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
+ 117 1354
= 3699 3479
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
+ 117 3038
= 3606 3707
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3706 3714
+ 17 1692
= 3716 3543
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3502 3723
all 3724
spec 784 132 1290
spec 3725 1 3726
spec 3715 17 3727
imp 1303 866
= 2251 132
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 1269 3734
imp 3735 89
imp 1308 3736
imp 3737 89
imp 3729 3738
imp 3739 89
= 3606 3651
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3740 3747
spec 2880 132 2881
spec 3748 1 3749
mp 1095 3750 1290
mp 3698 3728 3751
mp 3650 3690 3752
mp 3516 3642 3753
mp 3477 3509 3754
mp 1079 1290 1290
intro 3756
intro 3757
mp 1081 1290 3758
intro 3759
dne 3760
= 0 132
imp 3762 89
= 2 369
imp 3764 89
all 3765
imp 3766 89
spec 2104 132 2105
spec 102 132 1290
mp 3767 3768 3769
subst 196 0 132 1290 1596
mp 1064 1290 3771
intro 3772
mp 3763 3770 3773
mp 1070 3761 3774
mp 516 1290 1290
intro 3776
intro 3777
mp 1077 3775 3778
intro 3779
dne 3780
mp 516 3755 3781
mp 1092 1290 1290
intro 3783
intro 3784
mp 1094 1290 3785
intro 3786
dne 3787
mp 1070 3788 3774
mp 847 1290 1290
intro 3790
intro 3791
mp 1090 3789 3792
intro 3793
dne 3794
mp 847 3782 3795
mp 109 1290 3796
intro 3797
mp 1083 1290 1290
intro 3799
intro 3800
mp 1094 1290 3801
intro 3802
dne 3803
mp 1064 3804 1290
subst 1178 1 17 3805 1581
+ 369 1047
+ 132 48
= 3807 3808
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 3240
imp 3240 3815
imp 3817 89
imp 3816 3818
+ 517 1047
= 3820 1049
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 3268
imp 3268 3827
imp 3829 89
imp 3828 3830
imp 3831 89
spec 1062 117 1290
spec 3832 17 3833
mp 3816 1290 1290
intro 3835
intro 3836
mp 3819 3834 3837
intro 3838
dne 3839
+ 517 69
+ 369 70
= 3841 3842
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
subst 3849 132 0 1290 1290
mp 3815 3840 3850
subst 3268 17 1 3806 3851
mp 1066 1290 1290
intro 3853
intro 3854
mp 1081 1290 3855
intro 3856
dne 3857
mp 1064 3858 1290
subst 854 117 1 3852 3859
mp 109 1290 3860
intro 3861
mp 3468 3798 3862
intro 3863
dne 3864
intro 3865
mp 1107 1290 3866
= 3469 1099
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
+ 117 1098
= 1097 3875
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
= 3533 3039
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3486 3540
imp 3889 3890
spec 3686 5 3687
spec 3891 17 3892
= 3606 3039
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3486 3900
spec 3725 5 3726
spec 3901 117 3902
mp 3524 3903 3641
mp 3882 3893 3904
subst 893 5 1 1290 2467
subst 3747 1 5 3906 3751
mp 3874 3905 3907
intro 3908
mp 1108 3867 3909
intro 3910
intro 3911
intro 3912
gen 3913
gen 3914
gen 3915
gen 3916
gen 3917
mp 1118 3467 3918
intro 3919
* 0 17
+ 132 3921
= 3922 1
= 1048 1
= 1048 118
refl 1049
law 3926
subst 3925 48 0 2793 3927
subst 3924 2617 17 2623 3928
subst 3923 1049 17 3929 1290
= 1 3922
add0 117
law 3932
= 3922 133
spec 49 5 1290
refl 1048
law 3936
subst 3934 1047 0 3935 3937
subst 3923 2619 117 3933 3938
subst 3931 1048 117 3939 3937
subst 3268 1048 17 3930 3940
mp 3240 1290 3941
intro 3942
gen 3943
mp 1052 1290 3944
intro 3945
dne 3946
mp 37 1290 3947
intro 3948
gen 3949
mp 1055 1290 3950
intro 3951
dne 3952
intro 3953
mp 1057 1290 3954
+ 132 1047
= 3956 1049
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
+ 17 1047
= 3964 1049
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
spec 1045 0 1290
spec 3971 5 3972
subst 3963 5 1 1290 3973
intro 3974
mp 1058 3955 3975
intro 3976
gen 3977
gen 3978
mp 1063 3920 3979
intro 3980
+ 5 3208
+ 5 70
= 3982 3983
imp 3984 89
all 3985
imp 3986 89
spec 1042 0 1290
+ 1 3204
= 3989 3989
spec 3985 0 1290
refl 3989
law 3992
mp 3990 3991 3993
intro 3994
mp 3987 3988 3995
intro 3996
gen 3997
gen 3998
mp 1046 3981 3999
intro 4000
= 3659 3039
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
+ 369 1248
= 3669 4008
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
+ 695 1741
+ 517 1729
= 4016 4017
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
* 695 138
+ 524 4025
= 4026 4008
imp 4027 89
all 4028
imp 4029 89
spec 4022 140 1290
* 524 140
+ 517 4032
* 524 25
+ 132 4034
= 4033 4035
spec 4028 25 1290
= 4026 1
* 524 117
+ 517 4039
+ 4040 1354
* 695 132
+ 524 4042
+ 4043 1673
= 4044 1
* 524 17
+ 369 4046
+ 4047 1354
+ 517 3317
+ 4049 1673
= 4050 1
+ 3659 4046
+ 517 1673
+ 4053 3317
= 4054 1
+ 3039 4046
+ 3086 3317
= 4057 1
* 1 524
* 17 524
+ 4060 132
+ 4059 4061
* 695 140
+ 369 4063
= 1 4064
= 4064 1
+ 4059 4060
+ 132 4067
* 5 695
* 117 695
+ 4069 4070
+ 369 4071
= 4072 1
+ 132 4060
+ 4059 4074
+ 369 4070
+ 4069 4076
+ 4069 1
= 4077 4078
+ 1 369
= 1900 4080
spec 15 132 1290
spec 4081 4060 4082
refl 4075
law 4084
subst 4079 4074 4061 4083 4085
+ 369 4078
+ 4069 1900
= 4087 4088
+ 517 8
+ 517 1
+ 5 4091
= 4090 4092
all 4093
spec 34 132 1290
spec 4094 4059 4095
spec 4089 4060 4096
subst 4073 4075 4062 4086 4097
= 4064 1900
= 4063 1
* 524 42
* 695 995
= 4102 1
+ 3038 4046
+ 1692 3317
= 4105 1
+ 4059 4046
+ 4069 3317
= 4108 4078
* 1 695
= 1248 4110
spec 66 524 1290
spec 4111 17 4112
refl 4107
law 4114
subst 4109 4046 4060 4113 4115
+ 1 3317
= 4105 4117
spec 4111 1 4112
refl 4104
law 4120
subst 4118 3038 4059 4119 4121
subst 4106 4107 4067 4116 4122
* 695 8
+ 1692 1248
= 4124 4125
* 1553 8
+ 1741 1729
= 4127 4128
all 4129
spec 74 524 1290
spec 4130 1 4131
spec 4126 17 4132
subst 4103 4104 4067 4123 4133
= 4063 1248
spec 2611 1 2612
refl 4034
law 4137
subst 4135 25 42 4136 4138
subst 4100 4101 4067 4134 4139
refl 4035
law 4141
subst 4099 4034 4067 4140 4142
subst 4066 4068 4062 4098 4143
subst 4065 4035 4062 4144 4142
+ 4059 132
+ 4146 4060
+ 4069 369
+ 4148 4070
= 4149 1
+ 4148 1
= 4151 4088
* 17 1553
+ 4153 5
+ 4154 1
+ 4153 8
= 4155 4156
all 4157
spec 23 4059 1290
spec 4158 132 4159
spec 4152 4060 4160
subst 4150 4075 4062 4086 4161
+ 4146 4046
+ 4148 3317
= 4164 4151
refl 4163
law 4166
subst 4165 4046 4060 4113 4167
= 4057 4117
= 3086 1
+ 132 4059
spec 4081 4059 4082
= 3086 1900
refl 3039
law 4174
subst 4173 3038 4059 4119 4175
subst 4170 4171 4146 4172 4176
refl 4056
law 4178
subst 4169 3039 4146 4177 4179
subst 4058 4163 4147 4168 4180
subst 4058 4147 4062 4162 4181
subst 4058 4062 4035 4145 4182
= 4054 4117
refl 4052
law 4185
subst 4184 3659 3039 1290 4186
subst 4055 4056 4035 4183 4187
* 5 524
+ 4060 369
+ 4189 4190
= 1 4054
+ 4189 369
+ 4193 4060
* 17 695
+ 4195 517
+ 4196 4070
= 4197 1
+ 369 4060
+ 4189 4199
+ 517 4070
+ 4195 4201
+ 4195 1
= 4202 4203
+ 1 517
= 4091 4205
spec 15 369 1290
spec 4206 4060 4207
refl 4200
law 4209
subst 4204 4199 4190 4208 4210
+ 4196 1
+ 4195 4091
= 4212 4213
* 117 1553
+ 4215 5
+ 4216 1
+ 4215 8
= 4217 4218
all 4219
spec 23 4189 1290
spec 4220 369 4221
spec 4214 4060 4222
subst 4198 4200 4191 4211 4223
+ 4193 4046
+ 4196 3317
= 4226 4212
refl 4225
law 4228
subst 4227 4046 4060 4113 4229
= 4053 1
+ 369 4189
spec 4206 4189 4207
= 4053 4091
spec 4111 5 4112
refl 3659
law 4236
subst 4234 1354 4189 4235 4237
subst 4231 4232 4193 4233 4238
subst 4184 3659 4193 4239 4186
subst 4055 4225 4194 4230 4240
subst 4055 4194 4191 4224 4241
subst 4192 4052 4191 4242 4186
+ 4190 4189
+ 4070 517
+ 4245 4195
= 4246 1
+ 4060 4193
+ 4070 4203
+ 4070 1
+ 4195 4250
= 4249 4251
* 132 1553
+ 4253 8
+ 4253 1
+ 5 4255
= 4254 4256
all 4257
spec 34 4060 1290
spec 4258 4189 4259
spec 4252 369 4260
+ 4060 4232
+ 517 4195
+ 4070 4263
= 4264 4250
refl 4262
law 4266
subst 4265 4232 4193 4233 4267
+ 4245 1
+ 4070 4091
= 4269 4270
+ 4253 5
+ 4272 1
= 4273 4254
all 4274
spec 23 4060 1290
spec 4275 369 4276
spec 4271 4189 4277
subst 4247 4262 4248 4268 4278
subst 4247 4248 4191 4261 4279
+ 4190 1354
+ 4245 1673
= 4282 4269
refl 4281
law 4284
subst 4283 1354 4189 4235 4285
+ 1 1673
= 4050 4287
= 4049 1
= 4049 4091
refl 4047
law 4291
subst 4290 4046 4060 4113 4292
subst 4289 4199 4190 4208 4293
refl 4048
law 4295
subst 4288 4047 4190 4294 4296
subst 4051 4281 4244 4286 4297
subst 4051 4244 4191 4280 4298
subst 4051 4191 4052 4243 4299
subst 4051 4052 4035 4188 4300
= 4044 4287
refl 4041
law 4303
subst 4302 4040 4047 1290 4304
subst 4045 4048 4035 4301 4305
* 117 524
+ 4307 517
+ 4189 4308
= 1 4044
+ 4308 4189
* 132 695
+ 4312 524
+ 4313 4195
= 4314 1
+ 4189 517
+ 4307 4316
+ 4312 4203
+ 4312 1
+ 4195 4319
= 4318 4320
* 369 1553
+ 4322 8
+ 4322 1
+ 5 4324
= 4323 4325
all 4326
spec 34 4307 1290
spec 4327 4189 4328
spec 4321 517 4329
+ 517 4189
+ 4307 4331
+ 524 4195
+ 4312 4333
= 4334 4319
+ 524 1
+ 1 524
= 4336 4337
spec 15 517 1290
spec 4338 4189 4339
refl 4332
law 4341
subst 4335 4331 4316 4340 4342
+ 4313 1
+ 4312 4336
= 4344 4345
+ 4322 5
+ 4347 1
= 4348 4323
all 4349
spec 23 4307 1290
spec 4350 517 4351
spec 4346 4189 4352
subst 4315 4332 4317 4343 4353
subst 4315 4317 4309 4330 4354
+ 4308 1354
+ 4313 1673
= 4357 4344
refl 4356
law 4359
subst 4358 1354 4189 4235 4360
= 4043 1
+ 517 4307
spec 4338 4307 4339
= 4043 4336
spec 4111 117 4112
refl 4040
law 4367
subst 4365 4039 4307 4366 4368
subst 4362 4363 4308 4364 4369
subst 4302 4040 4308 4370 4304
subst 4045 4356 4311 4361 4371
subst 4045 4311 4309 4355 4372
subst 4310 4041 4309 4373 4304
+ 4189 4307
+ 517 4375
+ 4195 4312
+ 524 4377
= 4378 1
+ 4189 4363
+ 524 4312
+ 4195 4381
= 4382 4203
refl 4380
law 4384
subst 4383 4363 4308 4364 4385
+ 524 4203
+ 4195 4336
= 4387 4388
+ 695 8
+ 695 1
+ 5 4391
= 4390 4392
all 4393
spec 34 517 1290
spec 4394 4189 4395
spec 4389 4307 4396
subst 4379 4380 4309 4386 4397
= 4026 4336
= 4025 1
* 524 995
* 695 933
= 4402 1
+ 1354 4039
+ 1673 4042
= 4405 1
+ 4189 4039
+ 4195 4042
= 4408 4203
refl 4407
law 4410
subst 4409 4039 4307 4366 4411
+ 1 4042
= 4405 4413
refl 4404
law 4415
subst 4414 1354 4189 4235 4416
subst 4406 4407 4375 4412 4417
* 695 25
+ 1673 1248
= 4419 4420
spec 4130 5 4131
spec 4421 117 4422
subst 4403 4404 4375 4418 4423
= 4025 1248
spec 2574 5 2575
refl 4032
law 4427
subst 4425 140 995 4426 4428
subst 4400 4401 4375 4424 4429
refl 4033
law 4431
subst 4399 4032 4375 4430 4432
subst 4038 4376 4309 4398 4433
subst 4038 4309 4041 4374 4434
subst 4038 4041 4035 4306 4435
mp 4036 4037 4436
intro 4437
mp 4030 4031 4438
intro 4439
mp 4024 1290 4440
intro 4441
gen 4442
mp 4004 1290 4443
intro 4444
dne 4445
mp 4015 1290 4446
intro 4447
gen 4448
mp 4007 1290 4449
intro 4450
dne 4451
mp 3889 1290 4452
intro 4453
gen 4454
mp 950 1290 4455
intro 4456
dne 4457
mp 3882 1290 4458
intro 4459
gen 4460
mp 953 1290 4461
intro 4462
dne 4463
intro 4464
intro 4465
gen 4466
gen 4467
gen 4468
gen 4469
mp 1036 4001 4470
intro 4471
imp 269 854
imp 126 4473
spec 219 5 1290
spec 4474 1 4475
+ 5 132
= 670 4477
imp 4478 89
all 4479
imp 4480 89
imp 4481 126
imp 1030 4482
+ 5 369
= 174 4484
imp 4485 89
all 4486
imp 4487 89
imp 4488 113
imp 3477 4489
all 4490
spec 1003 17 1290
spec 4491 5 4492
spec 4483 1 4493
mp 772 4494 1290
= 118 995
imp 4496 89
all 4497
imp 4498 89
= 670 5
imp 4500 89
all 4501
imp 4502 89
imp 640 4503
imp 2941 4504
= 567 17
imp 4506 89
all 4507
imp 4508 89
imp 113 1897
imp 4509 4510
all 4511
spec 130 6 1290
spec 4512 17 4513
spec 4505 42 4514
mp 1008 4515 1290
= 25 42
spec 4497 1 1290
mp 4517 4518 4136
intro 4519
mp 4499 4516 4520
mp 999 4495 4521
mp 113 4476 4522
= 7 936
imp 4524 89
all 4525
imp 4526 89
= 174 4477
imp 4528 89
all 4529
imp 4530 89
imp 4531 113
imp 1023 4532
spec 4491 1 4492
spec 4533 5 4534
+ 132 937
= 2836 4536
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 1030 4543
= 3691 3875
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 3477 4551
all 4552
spec 784 17 1290
spec 4553 5 4554
spec 4544 1 4555
mp 772 4556 1290
mp 781 4535 4557
= 118 936
imp 4559 89
all 4560
imp 4561 89
imp 640 191
imp 1373 4563
+ 5 17
= 670 17
imp 4566 89
all 4567
imp 4568 89
imp 113 4503
imp 4569 4570
all 4571
spec 130 198 1290
spec 4572 17 4573
spec 4564 4565 4574
mp 428 4575 1290
= 18 4565
spec 4560 5 1290
spec 2611 5 2612
mp 4577 4578 4579
intro 4580
mp 4562 4576 4581
mp 4527 4558 4582
mp 209 4523 4583
intro 4584
intro 4585
intro 4586
gen 4587
gen 4588
gen 4589
mp 1014 4472 4590
intro 4591
= 174 17
imp 4593 89
all 4594
imp 4595 89
spec 186 5 1290
+ 995 1
= 4598 17
imp 4599 89
all 4600
imp 4601 89
= 670 933
imp 4603 89
all 4604
imp 4605 89
+ 933 1
= 4607 5
imp 4608 89
all 4609
imp 4610 89
imp 4611 4503
imp 4606 4612
spec 4512 42 4513
spec 4613 5 4614
mp 999 4615 1290
imp 191 4611
imp 1023 4617
+ 17 369
+ 4619 1
= 4620 5
imp 4621 89
all 4622
imp 4623 89
imp 191 4624
imp 3477 4625
all 4626
spec 993 17 1290
spec 4627 1 4628
spec 4618 5 4629
mp 781 4630 4557
imp 277 428
spec 564 5 1290
spec 4632 1 4633
mp 205 4634 1290
mp 384 4631 4635
mp 4602 4616 4636
mp 4596 4597 4637
intro 4638
dne 4639
intro 4640
intro 4641
gen 4642
gen 4643
gen 4644
mp 1004 4592 4645
intro 4646
= 25 173
imp 4648 89
all 4649
imp 4650 89
imp 4503 126
imp 1889 4652
= 133 17
imp 4654 89
all 4655
imp 4656 89
imp 113 640
imp 4657 4658
all 4659
spec 130 5 1290
spec 4660 6 4661
spec 4653 1 4662
spec 107 5 1290
mp 4651 4663 4664
mp 191 4665 1290
+ 117 132
+ 4667 1
= 4668 17
imp 4669 89
all 4670
imp 4671 89
= 164 17
imp 4673 89
all 4674
imp 4675 89
= 4668 140
imp 4677 89
all 4678
imp 4679 89
+ 132 369
+ 4681 1
= 4682 138
imp 4683 89
all 4684
imp 4685 89
= 139 5
imp 4687 89
all 4688
imp 4689 89
= 4682 5
imp 4691 89
all 4692
imp 4693 89
imp 4690 4694
imp 4686 4695
+ 369 517
+ 4697 1
= 4698 17
imp 4699 89
all 4700
imp 4701 89
= 4698 5
imp 4703 89
all 4704
imp 4705 89
imp 113 4706
imp 4702 4707
all 4708
spec 130 936 1290
spec 4709 25 4710
spec 4696 5 4711
= 133 132
imp 4713 89
all 4714
imp 4715 89
+ 132 5
= 4682 4717
imp 4718 89
all 4719
imp 4720 89
imp 1908 4721
imp 4716 4722
= 1900 369
imp 4724 89
all 4725
imp 4726 89
+ 369 17
+ 4728 1
= 4729 480
imp 4730 89
all 4731
imp 4732 89
imp 113 4733
imp 4727 4734
all 4735
= 4091 117
imp 4737 89
all 4738
imp 4739 89
+ 517 17
+ 4741 1
= 4742 140
imp 4743 89
all 4744
imp 4745 89
imp 113 4746
imp 4740 4747
all 4748
all 4749
spec 149 17 1290
spec 4750 17 4751
spec 4736 117 4752
spec 4723 1 4753
spec 97 17 1290
mp 1302 4754 4755
= 937 5
imp 4757 89
all 4758
imp 4759 89
imp 197 1908
imp 4760 4761
spec 931 117 1290
spec 4762 1 4763
+ 138 937
= 946 4765
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 4772 3125
imp 3125 4772
imp 4774 89
imp 4773 4775
+ 4728 1098
= 1097 4777
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 4760
imp 4760 4784
imp 4786 89
imp 4785 4787
imp 4788 89
+ 968 3038
= 3699 4790
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
= 1098 5
imp 4798 89
all 4799
imp 4800 89
imp 4797 4801
imp 4801 4797
imp 4803 89
imp 4802 4804
imp 4805 89
all 4806
spec 983 117 1290
spec 4807 17 4808
spec 4789 1 4809
mp 4773 1290 1290
intro 4811
intro 4812
mp 4776 4810 4813
intro 4814
dne 4815
= 1 140
refl 25
law 4818
subst 4817 25 5 1290 4819
subst 3516 5 25 4820 1290
mp 4772 4816 4821
mp 3125 4764 4822
mp 197 4823 1290
mp 640 4756 4824
mp 4680 4712 4825
= 140 1
imp 4827 4690
spec 115 25 1290
spec 4828 5 4829
mp 110 4830 1290
mp 4676 4826 4831
intro 4832
= 117 1
imp 4834 89
imp 1897 4835
spec 194 17 1290
spec 4836 5 4837
mp 4569 4838 1290
= 2619 1
= 2619 118
subst 1178 1 0 1290 1581
refl 2617
law 4843
subst 4841 0 1 4842 4844
subst 4840 25 5 1290 4845
= 1 2619
subst 4847 2617 17 2623 4844
subst 4834 2617 5 4846 4848
mp 37 4839 4849
intro 4850
mp 197 4833 4851
mp 4672 1290 4852
intro 4853
gen 4854
mp 112 4666 4855
intro 4856
dne 4857
intro 4858
intro 4859
gen 4860
gen 4861
gen 4862
mp 994 4647 4863
intro 4864
imp 3132 3125
spec 760 17 1290
spec 4866 1 4867
+ 968 762
+ 2619 764
= 4869 4870
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
+ 936 934
+ 2617 937
= 4878 4879
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
= 1015 2955
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4886 4893
+ 933 1096
+ 936 1098
= 4895 4896
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
= 3643 3875
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 4903 4910
all 4911
+ 933 1354
+ 936 3038
= 4913 4914
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
= 3478 3707
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4921 4928
all 4929
all 4930
spec 958 17 1290
spec 4931 1 4932
spec 4912 0 4933
spec 4894 5 4934
+ 132 117
+ 4936 934
= 4937 1016
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
= 1 2617
add0 5
law 4946
refl 2420
law 4948
subst 4945 2420 5 4947 4949
refl 8
law 4951
spec 4544 8 4555
mp 976 4953 1290
subst 4543 8 8 4952 4954
subst 4944 5 2420 4950 4955
mp 4877 4935 4956
mp 2824 4868 4957
intro 4958
mp 977 1290 4959
= 4869 774
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
+ 4936 937
= 2836 4968
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4944 4975
spec 4553 8 4554
spec 4976 5 4977
+ 132 0
+ 4979 937
= 2836 4980
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4893 4886
imp 4910 4903
all 4989
imp 4928 4921
all 4991
all 4992
spec 963 17 1290
spec 4993 1 4994
spec 4990 0 4995
spec 4988 5 4996
spec 3133 1 3134
mp 735 4998 1290
mp 2824 4997 4999
subst 4987 8 8 4952 5000
subst 4944 2420 5 4947 5001
mp 4967 4978 5002
intro 5003
mp 978 4960 5004
intro 5005
gen 5006
gen 5007
gen 5008
mp 984 4865 5009
intro 5010
= 763 2817
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
* 117 0
+ 17 5019
= 5020 747
imp 5021 89
all 5022
imp 5023 89
spec 5016 0 1290
+ 0 70
= 3982 5026
spec 5022 1 1290
= 5020 1
= 153 1
* 1 17
+ 0 153
= 1 5032
= 5032 1
+ 0 5031
spec 3 5031 1290
= 5032 2
* 1 117
= 243 5038
spec 66 17 1290
spec 5039 1 5040
refl 5026
law 5042
subst 5037 70 5031 5041 5043
subst 5034 5035 5031 5036 5044
subst 5033 5026 5031 5045 5043
subst 5030 5031 5026 5046 5041
= 1 153
refl 70
law 5049
subst 5048 70 5 1290 5050
subst 854 70 5026 5047 5051
= 5020 25
mul0 17
law 5054
refl 3982
law 5056
subst 5053 3208 0 5055 5057
subst 5029 2420 5 4947 5058
subst 5029 5 5026 5052 5059
mp 5027 5028 5060
intro 5061
mp 5024 5025 5062
intro 5063
mp 5018 1290 5064
intro 5065
gen 5066
mp 757 1290 5067
intro 5068
dne 5069
intro 5070
gen 5071
gen 5072
mp 967 5011 5073
intro 5074
+ 117 369
+ 5076 1096
+ 4667 1098
= 5077 5078
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
+ 132 517
+ 5086 1354
+ 4681 3038
= 5087 5088
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
+ 5076 2485
= 5096 5078
imp 5097 89
all 5098
imp 5099 89
spec 5093 5 1290
spec 5098 1 1290
= 5096 1
+ 17 946
+ 369 2485
+ 117 5105
= 5106 1
+ 17 947
+ 117 3643
= 5109 1
* 1 369
+ 5111 936
+ 4667 1096
= 1 5113
= 5113 1
+ 936 5111
* 5 517
+ 4667 5117
= 5118 1
+ 5111 117
+ 17 5120
+ 5117 1
+ 117 5122
+ 5117 118
= 5123 5124
+ 132 8
+ 5 133
= 5126 5127
all 5128
spec 34 17 1290
spec 5129 5111 5130
spec 5125 117 5131
+ 117 5111
+ 17 5133
+ 132 5117
+ 117 5135
= 5136 118
spec 2574 5111 2575
refl 5134
law 5139
subst 5137 5133 5120 5138 5140
+ 117 133
= 4668 5142
+ 4717 1
= 5144 5126
all 5145
spec 23 17 1290
spec 5146 117 5147
spec 5143 5111 5148
subst 5119 5134 5121 5141 5149
subst 5119 5121 5112 5132 5150
= 5113 4668
* 1 517
= 1098 5153
spec 66 369 1290
spec 5154 1 5155
refl 938
law 5157
subst 5152 937 5111 5156 5158
subst 5115 5116 5112 5151 5159
subst 5114 938 5112 5160 5158
= 5109 118
= 3643 1
= 3643 133
refl 947
law 5165
subst 5164 937 5111 5156 5166
subst 5163 5133 5120 5138 5167
refl 5108
law 5169
subst 5162 947 5120 5168 5170
subst 5110 5121 5112 5132 5171
subst 5110 5112 938 5161 5172
= 5106 118
refl 5104
law 5175
subst 5174 946 947 1290 5176
subst 5107 5108 938 5173 5177
* 5 369
+ 5179 933
= 1 5106
+ 5179 132
+ 17 5182
* 17 517
+ 5184 1
+ 117 5185
+ 5184 118
= 5186 5187
spec 5129 5179 5130
spec 5188 132 5189
= 5105 1
+ 132 5179
spec 4081 5179 4082
= 5105 1900
spec 5154 5 5155
refl 946
law 5196
subst 5194 934 5179 5195 5197
subst 5191 5192 5182 5193 5198
subst 5174 946 5182 5199 5176
subst 5107 5183 5180 5190 5200
subst 5181 5104 5180 5201 5176
+ 933 5179
+ 5076 5184
= 5204 1
+ 17 5192
+ 369 5184
+ 117 5207
= 5208 118
refl 5206
law 5210
subst 5209 5192 5182 5193 5211
+ 5076 1
+ 117 1900
= 5213 5214
spec 5146 132 5147
spec 5215 5179 5216
subst 5205 5206 5183 5212 5217
subst 5205 5183 5180 5190 5218
= 5096 5213
refl 935
law 5221
subst 5220 934 5179 5195 5222
subst 5103 5203 5180 5219 5223
subst 5103 5180 5104 5202 5224
subst 5103 5104 938 5178 5225
mp 939 5102 5226
intro 5227
mp 5100 5101 5228
intro 5229
mp 5095 1290 5230
intro 5231
gen 5232
mp 950 1290 5233
intro 5234
dne 5235
mp 5085 1290 5236
intro 5237
gen 5238
mp 953 1290 5239
intro 5240
dne 5241
intro 5242
gen 5243
gen 5244
gen 5245
gen 5246
mp 964 5075 5247
intro 5248
= 5105 1099
imp 5250 89
all 5251
imp 5252 89
spec 3656 5 1290
spec 5251 1 1290
= 5104 5108
+ 1 5105
+ 1 3643
= 5257 5258
= 5105 3643
imp 5259 5260
+ 1 4040
= 5262 13
= 4040 5
imp 5263 5264
all 5265
spec 46 946 1290
spec 5266 947 5267
spec 5261 17 5268
= 1 5109
subst 5270 5108 5112 5172 5170
subst 5115 5112 5108 5271 5160
subst 5103 938 5108 5272 1290
= 1 5096
subst 5274 935 5180 5224 5222
subst 5107 5180 935 5275 5201
subst 5107 935 5108 5273 5276
mp 5256 5269 5277
mp 948 5255 5278
intro 5279
mp 5253 5254 5280
intro 5281
mp 3658 1290 5282
intro 5283
gen 5284
mp 941 1290 5285
intro 5286
dne 5287
mp 1106 1290 5288
intro 5289
gen 5290
mp 944 1290 5291
intro 5292
dne 5293
intro 5294
gen 5295
gen 5296
gen 5297
gen 5298
mp 959 5249 5299
intro 5300
= 1184 17
imp 5302 89
all 5303
imp 5304 89
= 118 153
imp 5306 89
all 5307
imp 5308 89
= 133 151
imp 5310 89
all 5311
imp 5312 89
= 152 5
imp 5314 89
all 5315
imp 5316 89
imp 5317 640
imp 5313 5318
spec 1911 70 1912
spec 5319 5 5320
= 133 762
imp 5322 89
all 5323
imp 5324 89
imp 234 5325
spec 264 17 1290
spec 5326 1 5327
spec 2104 1 2105
spec 102 1 1290
mp 102 5329 5330
subst 196 0 1 1290 1596
mp 196 1290 5332
intro 5333
mp 2102 5331 5334
mp 234 5328 5335
mp 5309 5321 5336
imp 5030 5317
spec 115 70 1290
spec 5338 5 5339
mp 755 5340 1290
mp 5305 5337 5341
intro 5342
= 153 243
subst 5344 1 0 1290 5050
subst 5030 3208 0 5055 5345
subst 854 70 0 5346 5051
mp 801 1290 5347
intro 5348
mp 197 5343 5349
mp 122 1290 5350
intro 5351
gen 5352
mp 757 1290 5353
intro 5354
dne 5355
intro 5356
intro 5357
gen 5358
gen 5359
mp 932 5301 5360
intro 5361
= 786 132
imp 5363 89
imp 428 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 234 5372
spec 798 5 1290
spec 5373 1 5374
mp 234 5375 5335
imp 879 89
all 5377
imp 5378 89
imp 2114 2858
= 2909 369
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
imp 806 5385
imp 5386 89
imp 364 5387
imp 5388 89
imp 5380 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
spec 5392 1 1290
imp 811 5391
imp 1064 3615
= 1084 517
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
imp 847 5402
imp 5403 89
imp 1070 5404
imp 5405 89
imp 5397 5406
imp 5407 89
imp 852 5408
all 5409
= 786 517
imp 5411 89
imp 428 5412
imp 5413 89
= 1 517
imp 800 5415
= 868 524
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 428 5421
imp 5422 89
imp 498 5423
imp 5424 89
imp 5416 5425
imp 5426 89
imp 5414 5427
all 5428
all 5429
spec 922 117 1290
spec 5430 17 5431
spec 5410 5 5432
spec 5396 1 5433
mp 790 5434 1290
mp 879 5395 5435
intro 5436
mp 5394 1290 5437
intro 5438
gen 5439
mp 792 1290 5440
intro 5441
dne 5442
mp 5379 1290 5443
intro 5444
gen 5445
mp 795 5376 5446
intro 5447
dne 5448
mp 926 1290 5449
intro 5450
= 5 5
imp 196 5452
+ 59 17
= 5454 17
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
imp 191 5459
imp 5460 89
imp 234 5461
imp 5462 89
imp 5453 5463
imp 5464 89
spec 924 5 1290
intro 2467
mp 5453 1290 5467
spec 2158 1 2159
mp 234 5469 1290
mp 2101 5470 4842
intro 5471
dne 5472
intro 5473
mp 5462 5468 5474
intro 5475
mp 5465 5466 5476
intro 5477
mp 926 1290 5478
intro 5479
mp 197 5451 5480
intro 5481
dne 5482
gen 5483
gen 5484
mp 928 5362 5485
intro 5486
= 221 173
imp 5488 89
all 5489
imp 5490 89
imp 191 234
imp 5491 5492
imp 113 234
imp 230 5494
all 5495
spec 130 51 1290
spec 5496 198 5497
spec 5493 17 5498
imp 102 225
spec 180 0 1290
spec 5500 1 5501
mp 102 5502 5330
mp 225 5499 5503
mp 428 1290 1290
intro 5505
intro 5506
mp 789 1290 5507
intro 5508
dne 5509
mp 428 5504 5510
mp 498 2769 5511
mp 2099 5512 2773
intro 5513
dne 5514
intro 5515
mp 867 1290 5516
mp 428 1290 5510
spec 870 5 1290
mp 787 1290 1290
intro 5520
intro 5521
mp 789 1290 5522
intro 5523
dne 5524
mp 787 5519 5525
intro 5526
mp 872 5518 5527
intro 5528
intro 5529
mp 876 5517 5530
intro 5531
intro 5532
gen 5533
gen 5534
gen 5535
gen 5536
mp 923 5487 5537
intro 5538
= 1184 132
imp 5540 89
imp 806 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 498 5546
imp 5547 89
imp 1183 5548
imp 5549 89
imp 5550 89
all 5551
= 786 369
imp 5553 89
imp 428 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 230 5559
imp 5560 89
imp 824 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
spec 832 17 1290
spec 5566 5 5567
= 763 2849
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
spec 5573 1 1290
+ 117 3208
= 3983 5577
spec 909 0 1290
= 746 1
+ 153 17
= 5581 1
+ 132 5019
= 1 5583
= 5583 1
= 5583 133
refl 5577
law 5587
subst 5586 3208 0 5055 5588
subst 5585 2619 117 3933 5589
subst 5584 5577 117 5590 5588
= 152 369
imp 5592 89
imp 847 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 364 5598
imp 5599 89
imp 2115 5600
imp 5601 89
imp 5391 5540
imp 5602 5603
imp 1064 801
+ 3258 1
= 5606 517
imp 5607 89
imp 1269 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 1070 5613
imp 5614 89
imp 5605 5615
imp 5616 89
imp 5408 849
imp 5617 5618
all 5619
= 807 524
imp 5621 89
imp 806 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 498 5627
imp 5628 89
imp 802 5629
imp 5630 89
imp 5427 5411
imp 5631 5632
all 5633
all 5634
spec 891 117 1290
spec 5635 17 5636
spec 5620 1 5637
spec 5604 5 5638
mp 5550 5639 1290
mp 1131 5640 1290
subst 5582 117 5577 5591 5641
+ 5031 5
= 1 5581
= 5581 42
refl 895
law 5646
subst 5645 70 5031 5041 5647
subst 5644 895 5643 5648 5647
+ 5 5031
spec 15 5 1290
spec 4517 5031 5651
= 746 25
refl 3983
law 5654
subst 5653 70 5031 5041 5655
subst 5580 5650 5643 5652 5656
subst 5580 5643 895 5649 5657
subst 5580 895 5577 5642 5658
mp 5578 5579 5659
intro 5660
mp 911 5576 5661
intro 5662
mp 5575 1290 5663
intro 5664
gen 5665
mp 5552 5568 5666
intro 5667
dne 5668
intro 5669
gen 5670
gen 5671
gen 5672
mp 918 5539 5673
intro 5674
imp 2114 800
= 2244 369
imp 5677 89
imp 847 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 364 5683
imp 5684 89
imp 5676 5685
imp 5686 89
imp 5391 811
imp 5687 5688
imp 364 5689
imp 5408 852
imp 5617 5691
imp 1070 5692
all 5693
imp 5427 5414
imp 5631 5695
imp 498 5696
all 5697
all 5698
spec 885 117 1290
spec 5699 17 5700
spec 5694 5 5701
spec 5690 1 5702
mp 498 5703 2112
mp 818 5704 1290
mp 879 5705 1290
mp 789 5706 5522
intro 5707
dne 5708
mp 787 1290 5709
intro 5710
= 450 1
spec 3 1 1290
= 450 13
= 353 1
= 353 5031
refl 69
law 5717
subst 5716 17 0 1290 5718
subst 5715 1047 0 3935 5719
refl 786
law 5721
subst 5714 69 0 5720 5722
subst 5712 2 1 5713 5723
subst 5712 1 117 3445 5724
mp 787 1290 5725
intro 5726
mp 2092 5711 5727
intro 5728
dne 5729
intro 5730
intro 5731
gen 5732
gen 5733
gen 5734
gen 5735
mp 892 5675 5736
intro 5737
mp 498 2098 1290
= 450 132
imp 5740 89
imp 1373 5741
imp 5742 89
= 2471 517
imp 5744 89
imp 1269 5745
imp 5746 89
imp 2147 89
imp 4834 5748
= 2307 369
imp 5750 89
imp 516 5751
imp 5752 89
+ 2470 17
= 5754 517
imp 5755 89
imp 3490 5756
imp 5757 89
imp 3267 3308
imp 5758 5759
= 567 524
imp 5761 89
all 5762
imp 5763 89
* 517 369
+ 5765 117
= 5766 524
imp 5767 89
imp 5764 5768
imp 5769 89
= 369 5
imp 5771 4835
imp 5772 89
imp 3288 5773
imp 5770 5774
all 5775
* 524 517
+ 5777 17
= 5778 695
imp 5779 89
imp 2011 5780
imp 5781 89
= 517 5
imp 5783 855
imp 5784 89
imp 3305 5785
imp 5782 5786
all 5787
all 5788
spec 3331 117 3347
spec 5789 5 5790
spec 5776 1 5791
spec 5760 17 5792
mp 5753 5793 1290
mp 3242 5794 1290
mp 2147 1290 1290
intro 5796
intro 5797
mp 5749 5795 5798
intro 5799
dne 5800
subst 5747 5 17 5801 1290
intro 5802
mp 3242 5803 3363
mp 843 1290 5804
intro 5805
gen 5806
mp 3235 1290 5807
intro 5808
dne 5809
intro 5810
mp 3236 5811 3377
intro 5812
mp 1373 5813 3385
intro 5814
mp 364 3398 1290
mp 3239 5815 5816
intro 5817
mp 808 5818 2705
intro 5819
mp 806 5820 2713
intro 5821
mp 811 5822 1290
mp 5743 1290 5823
intro 5824
gen 5825
mp 813 5739 5826
intro 5827
dne 5828
intro 5829
intro 5830
intro 5831
gen 5832
gen 5833
gen 5834
gen 5835
mp 886 5738 5836
intro 5837
= 369 198
imp 5839 89
all 5840
spec 342 132 1290
= 221 288
imp 5843 89
all 5844
imp 5845 89
imp 1897 234
imp 2742 5847
spec 5496 173 5497
spec 5848 132 5849
spec 5500 17 5501
mp 1409 5851 2107
mp 5846 5850 5852
intro 3361
intro 5854
mp 842 1290 5855
intro 5856
dne 5857
mp 837 5853 5858
mp 1070 5842 5859
= 132 17
imp 853 89
imp 5861 5862
imp 5863 89
= 567 6
imp 5865 89
all 5866
imp 5867 89
* 198 132
+ 5869 117
= 5870 517
imp 5871 89
imp 5868 5872
imp 5873 89
* 198 17
+ 5875 5
= 5876 517
imp 5877 89
imp 178 5878
imp 5879 89
= 1900 117
imp 5881 89
all 5882
imp 5883 89
= 4091 5
imp 5885 89
all 5886
imp 5887 89
= 8 517
imp 5889 89
all 5890
imp 5891 89
imp 5892 3289
imp 5888 5893
spec 219 132 1290
spec 5894 17 5895
= 670 173
imp 5897 89
all 5898
imp 5899 89
* 6 117
+ 5901 17
= 5902 524
+ 58 132
= 5904 524
imp 5905 368
imp 5903 5906
imp 5900 5907
= 567 288
imp 5909 89
all 5910
imp 5911 89
* 173 5
+ 5913 117
= 5914 695
* 173 1
+ 5916 369
= 5917 695
imp 5918 209
imp 5915 5919
imp 5912 5920
all 5921
= 1968 566
imp 5923 89
all 5924
imp 5925 89
* 288 5
+ 5927 132
= 5928 1553
= 592 1553
imp 5930 209
imp 5929 5931
imp 5926 5932
all 5933
all 5934
= 574 1711
= 577 1711
imp 5937 209
imp 5936 5938
imp 572 5939
all 5940
all 5941
all 5942
= 574 1762
= 577 1762
imp 5945 209
imp 5944 5946
imp 572 5947
all 5948
all 5949
all 5950
all 5951
spec 586 517 1290
spec 5952 1 5953
spec 5943 5 5954
spec 5935 117 5955
spec 5922 17 5956
spec 5908 132 5957
mp 178 5958 1290
mp 5877 5959 1290
mp 5871 5960 1290
mp 5884 5896 5961
= 1968 173
imp 5963 89
all 5964
imp 5965 89
* 6 369
+ 5967 132
= 5968 524
+ 58 17
= 5970 524
imp 5971 5892
imp 5969 5972
imp 5966 5973
= 3274 288
imp 5975 89
all 5976
imp 5977 89
+ 5913 369
= 5979 695
+ 5916 117
= 5981 695
imp 5982 209
imp 5980 5983
imp 5978 5984
all 5985
+ 2213 1
= 5987 566
imp 5988 89
all 5989
imp 5990 89
+ 5927 517
= 5992 1553
imp 5993 5931
imp 5991 5994
all 5995
all 5996
spec 5943 117 5954
spec 5997 5 5998
spec 5986 132 5999
spec 5974 17 6000
mp 5868 6001 1290
mp 5871 6002 1290
mp 5877 6003 1290
mp 1852 5962 6004
mp 5861 1290 6005
+ 5869 5
= 5870 6007
= 2564 42
imp 6009 5861
= 4080 13
imp 6011 5771
all 6012
spec 46 117 1290
spec 6013 5 6014
spec 6010 5869 6015
= 5968 1
= 524 1
= 5902 5970
refl 132
law 6020
subst 3615 132 17 6005 6021
refl 5876
law 6023
subst 6019 17 132 6022 6024
= 1 5902
subst 6026 5876 517 1290 6024
subst 6018 5876 6007 6025 6027
subst 6017 517 6007 6028 1290
mp 6008 6016 6029
mp 853 6006 6030
intro 6031
intro 6032
mp 5877 1290 1290
intro 6034
intro 6035
mp 5879 1290 6036
intro 6037
dne 6038
mp 5877 6033 6039
intro 6040
mp 178 1290 1290
intro 6042
intro 6043
mp 5879 1290 6044
intro 6045
dne 6046
mp 178 6041 6047
intro 6048
+ 5038 17
= 6050 524
imp 6051 89
imp 4503 6052
imp 6053 89
subst 6054 369 198 1290 1290
mp 5880 6049 6055
intro 6056
mp 5871 1290 1290
intro 6058
intro 6059
mp 5873 1290 6060
intro 6061
dne 6062
mp 5871 6057 6063
intro 6064
mp 5868 1290 1290
intro 6066
intro 6067
mp 5873 1290 6068
intro 6069
dne 6070
mp 5868 6065 6071
intro 6072
= 1968 5
imp 6074 89
all 6075
imp 6076 89
+ 5111 132
= 6078 524
imp 6079 89
imp 6077 6080
imp 6081 89
subst 6082 369 198 1290 1290
mp 5874 6073 6083
mp 5864 1290 6084
intro 6085
gen 6086
mp 5841 5860 6087
intro 6088
dne 6089
intro 6090
intro 6091
gen 6092
gen 6093
gen 6094
gen 6095
gen 6096
gen 6097
mp 865 5838 6098
intro 6099
imp 5552 89
imp 852 89
all 6102
imp 6103 89
imp 364 6104
imp 6105 89
imp 2908 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
spec 6109 5 1290
imp 811 5687
imp 852 5617
all 6114
imp 5414 5631
all 6116
all 6117
spec 822 117 1290
spec 6118 17 6119
spec 6115 5 6120
spec 6113 1 6121
mp 790 6122 1290
mp 818 6112 6123
intro 6124
mp 6111 1290 6125
intro 6126
gen 6127
mp 792 1290 6128
intro 6129
dne 6130
mp 6101 1290 6131
intro 6132
gen 6133
mp 795 5376 6134
intro 6135
dne 6136
mp 831 1290 6137
intro 6138
imp 196 1593
+ 3204 1
= 6141 17
imp 6142 89
imp 384 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 234 6148
imp 6149 89
imp 6140 6150
imp 6151 89
spec 829 0 1290
mp 6140 1290 1597
mp 6149 6154 5474
intro 6155
mp 6152 6153 6156
intro 6157
mp 831 1290 6158
intro 6159
mp 197 6139 6160
intro 6161
dne 6162
gen 6163
gen 6164
mp 833 6100 6165
intro 6166
mp 802 1290 5516
spec 812 1 1290
mp 790 6169 1290
intro 6170
intro 6171
mp 815 6168 6172
intro 6173
intro 6174
gen 6175
gen 6176
gen 6177
gen 6178
mp 823 6167 6179
intro 6180
spec 342 1 1290
mp 234 6182 1290
imp 5546 89
all 6184
imp 6185 89
imp 5559 89
all 6187
imp 6188 89
subst 893 5 198 1290 2467
= 7 173
imp 6191 89
all 6192
imp 6193 89
+ 5916 5
= 6195 132
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
imp 6194 6200
imp 6201 89
imp 6202 89
all 6203
spec 305 1 1290
spec 304 17 6205
= 7 566
imp 6207 89
all 6208
imp 6209 89
+ 5927 1
= 6211 369
imp 6212 89
imp 6210 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
= 7 568
imp 6222 89
all 6223
imp 6224 89
+ 573 1
= 6226 517
imp 6227 89
imp 6225 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
spec 6234 1 1290
imp 591 6197
imp 6238 89
spec 6216 5 1290
mp 591 1290 1290
mp 6196 6241 1290
intro 6242
mp 6239 6240 6243
intro 6244
mp 6218 6237 6245
intro 6246
mp 6236 1290 6247
intro 6248
gen 6249
mp 6198 1290 6250
intro 6251
dne 6252
intro 6253
mp 6199 1290 1290
intro 6255
intro 6256
mp 6201 1290 6257
intro 6258
dne 6259
mp 6199 6254 6260
intro 6261
mp 6194 1290 1290
intro 6263
intro 6264
mp 6201 1290 6265
intro 6266
dne 6267
mp 6194 6262 6268
intro 6269
mp 6202 6270 1290
mp 6221 1290 6271
intro 6272
gen 6273
mp 6204 6206 6274
intro 6275
dne 6276
subst 6189 198 5 6190 6277
mp 6186 1290 6278
intro 6279
gen 6280
mp 201 6183 6281
intro 6282
dne 6283
intro 6284
gen 6285
gen 6286
mp 799 6181 6287
intro 6288
= 1015 4536
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
= 3643 3517
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
spec 6301 1 1290
= 765 763
spec 6291 5 1290
+ 132 3258
= 1 6307
refl 763
law 6309
subst 6308 763 765 1290 6310
mp 6305 6306 6311
intro 6312
mp 6293 6304 6313
intro 6314
mp 6303 1290 6315
intro 6316
gen 6317
mp 768 1290 6318
intro 6319
dne 6320
mp 6296 1290 6321
intro 6322
gen 6323
mp 771 1290 6324
intro 6325
dne 6326
intro 6327
gen 6328
gen 6329
gen 6330
mp 785 6289 6331
intro 6332
= 764 117
imp 6334 89
all 6335
imp 6336 89
+ 117 151
= 764 6338
imp 6339 89
all 6340
imp 6341 89
= 764 151
imp 6343 89
all 6344
imp 6345 89
= 937 4717
imp 6347 89
all 6348
imp 6349 89
= 937 132
imp 6351 89
all 6352
imp 6353 89
imp 6350 6354
imp 4760 6355
= 1098 18
imp 6357 89
all 6358
imp 6359 89
= 1098 17
imp 6361 89
all 6362
imp 6363 89
imp 6360 6364
imp 4801 6365
all 6366
spec 744 117 1290
spec 6367 17 6368
spec 6356 153 6369
= 153 153
spec 6344 5 1290
refl 153
law 6373
mp 6371 6372 6374
intro 6375
mp 6346 6370 6376
= 243 746
spec 6340 1 1290
= 762 1
= 1 6338
refl 746
law 6382
subst 6381 746 747 1290 6383
+ 0 762
= 1 6385
= 6385 1
+ 0 5038
spec 3 5038 1290
= 6385 2
spec 2375 1 2376
refl 747
law 6392
subst 6390 243 5038 6391 6393
subst 6387 6388 5038 6389 6394
subst 6386 747 5038 6395 6393
subst 6380 5038 747 6396 6391
subst 6380 747 746 6384 6397
mp 6378 6379 6398
intro 6399
mp 6342 6377 6400
mp 6337 1290 6401
intro 6402
gen 6403
mp 750 1290 6404
intro 6405
dne 6406
mp 247 1290 6407
intro 6408
gen 6409
mp 753 1290 6410
intro 6411
dne 6412
intro 6413
gen 6414
gen 6415
mp 761 6333 6416
intro 6417
= 243 4565
imp 6419 89
all 6420
imp 6421 89
= 764 17
imp 6423 89
all 6424
imp 6425 89
= 764 18
imp 6427 89
all 6428
imp 6429 89
imp 6430 3125
imp 6426 6431
= 937 17
imp 6433 89
all 6434
imp 6435 89
= 937 18
imp 6437 89
all 6438
imp 6439 89
imp 6440 4760
imp 6436 6441
all 6442
spec 739 17 1290
spec 6443 1 6444
spec 6432 5 6445
mp 735 6446 1290
spec 4517 1 5651
subst 3125 8 13 6448 1290
mp 6422 6447 6449
intro 6450
intro 6451
gen 6452
gen 6453
gen 6454
mp 745 6418 6455
intro 6456
= 764 968
imp 6458 89
all 6459
= 937 117
imp 6461 89
all 6462
imp 6463 89
+ 4936 1
= 6465 132
imp 6466 89
all 6467
imp 6468 89
spec 92 132 1290
subst 4801 0 17 2773 6470
intro 6471
= 118 0
imp 6473 89
all 6474
imp 6475 89
spec 726 17 1290
+ 0 132
= 4668 6478
imp 6479 89
all 6480
imp 6481 89
+ 0 5
= 5144 6483
imp 6484 89
all 6485
imp 6486 89
= 133 0
imp 6488 89
all 6489
imp 6490 89
imp 6487 6491
+ 480 1
= 6493 18
imp 6494 89
all 6495
imp 6496 89
imp 6497 1904
all 6498
spec 171 17 1290
spec 6499 0 6500
spec 6492 117 6501
= 6465 6478
imp 6503 89
all 6504
imp 6505 89
= 4668 4936
imp 6507 89
all 6508
imp 6509 89
+ 369 132
= 4682 6511
imp 6512 89
all 6513
imp 6514 89
+ 6511 1
= 6516 5
imp 6517 89
all 6518
imp 6519 89
imp 6520 4694
imp 6515 6521
+ 0 117
spec 4709 968 4710
spec 6522 6523 6524
= 936 968
= 4667 1
imp 6527 4694
spec 115 936 1290
spec 6528 968 6529
= 1 4936
spec 2574 17 2575
refl 968
law 6533
subst 6531 968 936 6532 6534
mp 6526 6530 6535
mp 6510 6525 6536
= 133 6478
imp 6538 89
all 6539
imp 6540 89
= 6516 369
imp 6542 89
all 6543
imp 6544 89
imp 1908 6520
imp 6545 6546
+ 517 369
+ 6548 1
= 6549 17
imp 6550 89
all 6551
imp 6552 89
= 6549 5
imp 6554 89
all 6555
imp 6556 89
imp 113 6557
imp 6553 6558
all 6559
spec 130 968 1290
spec 6560 117 6561
spec 6547 6523 6562
mp 6469 6563 1290
= 117 6523
imp 3268 1908
spec 115 117 1290
spec 6566 6523 6567
= 1 6478
spec 3 117 1290
refl 6523
law 6571
subst 6569 6523 117 6570 6572
mp 6565 6568 6573
mp 6541 6564 6574
mp 6506 6537 6575
mp 6482 6502 6576
mp 6476 6477 6577
mp 800 6472 6578
intro 6579
= 1270 132
imp 6581 89
all 6582
imp 6583 89
= 6465 934
imp 6585 89
all 6586
imp 6587 89
= 6516 2485
imp 6589 89
all 6590
imp 6591 89
= 2486 5
imp 6593 89
all 6594
imp 6595 89
imp 6596 6520
imp 6592 6597
spec 6560 764 6561
spec 6598 117 6599
= 968 764
= 4936 1
imp 6602 6520
spec 115 968 1290
spec 6603 764 6604
= 1 934
refl 764
law 6607
subst 6606 764 968 1290 6608
mp 6601 6605 6609
mp 6588 6600 6610
= 5606 132
imp 6612 89
all 6613
imp 6614 89
= 1270 3258
imp 6616 89
all 6617
imp 6618 89
= 2486 3279
imp 6620 89
all 6621
imp 6622 89
+ 3279 1
= 6624 5
imp 6625 89
all 6626
imp 6627 89
imp 6628 6596
imp 6623 6629
+ 4039 1
= 6631 17
imp 6632 89
all 6633
imp 6634 89
= 6631 5
imp 6636 89
all 6637
imp 6638 89
imp 113 6639
imp 6635 6640
all 6641
spec 130 764 1290
spec 6642 762 6643
spec 6630 117 6644
= 4091 517
imp 6646 89
all 6647
imp 6648 89
= 2486 1096
imp 6650 89
all 6651
imp 6652 89
imp 113 6653
imp 6649 6654
= 4336 524
imp 6656 89
all 6657
imp 6658 89
+ 4046 1
= 6660 1354
imp 6661 89
all 6662
imp 6663 89
imp 113 6664
imp 6659 6665
all 6666
= 4391 117
imp 6668 89
all 6669
imp 6670 89
= 1674 153
imp 6672 89
all 6673
imp 6674 89
imp 113 6675
imp 6671 6676
all 6677
all 6678
spec 162 132 1290
spec 6679 132 6680
spec 6667 1 6681
spec 6655 5 6682
spec 97 132 1290
mp 4727 6683 6684
imp 277 269
spec 211 5 1290
spec 6686 1 6687
mp 205 6688 1290
mp 209 6685 6689
mp 6619 6645 6690
= 762 117
= 3258 1
imp 6693 6628
spec 115 762 1290
spec 6694 117 6695
mp 6692 6696 1290
mp 6615 6691 6697
mp 6584 6611 6698
mp 6469 6580 6699
mp 6464 1290 6700
intro 6701
= 1098 132
imp 6703 89
all 6704
imp 6705 89
spec 6704 1 1290
= 4536 4936
+ 1 1096
= 6709 2564
= 1096 132
imp 6710 6711
+ 1 4046
= 6713 13
= 4046 5
imp 6714 6715
all 6716
spec 46 937 1290
spec 6717 117 6718
spec 6712 132 6719
= 1097 1
+ 3258 937
+ 3279 1096
= 6723 1
* 369 25
* 517 140
= 6726 1
= 6726 1098
refl 6725
law 6729
subst 6728 25 5 1290 6730
subst 6727 934 4936 1290 6731
= 1 6726
* 517 118
+ 3279 1098
= 6734 6735
* 524 8
+ 1354 3038
= 6737 6738
all 6739
spec 74 369 1290
spec 6740 17 6741
spec 6736 1 6742
subst 6733 6725 6722 6743 6730
subst 6724 6725 4936 6732 6744
= 1097 6709
= 1 3279
refl 3258
law 6748
subst 6747 3258 132 1290 6749
refl 4536
law 6751
subst 6746 132 3258 6750 6752
subst 6721 6722 4936 6745 6753
mp 6708 6720 6754
mp 6461 6707 6755
intro 6756
mp 6706 1290 6757
intro 6758
gen 6759
mp 112 1290 6760
intro 6761
dne 6762
mp 6464 1290 6763
intro 6764
mp 205 6702 6765
intro 6766
dne 6767
mp 6464 1290 6768
intro 6769
gen 6770
mp 6460 1290 6771
intro 6772
dne 6773
mp 6426 1290 6774
intro 6775
gen 6776
mp 246 1290 6777
intro 6778
dne 6779
intro 6780
intro 6781
gen 6782
gen 6783
gen 6784
mp 740 6457 6785
intro 6786
spec 219 1 1290
spec 218 0 6788
mp 725 6789 1290
mp 102 6790 5330
intro 6791
gen 6792
mp 727 6787 6793
intro 6794
imp 368 273
imp 234 6796
all 6797
= 4729 5
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
imp 6798 6803
imp 6804 89
imp 6805 89
imp 234 6806
imp 6807 89
imp 6808 89
all 6809
+ 517 117
+ 6811 1
= 6812 5
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
imp 276 6817
imp 6818 89
imp 6819 89
imp 234 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
spec 286 118 1290
spec 6825 5 6826
* 568 5
s 6828
= 567 6829
imp 6830 89
all 6831
imp 6832 89
* 1 6829
+ 6834 132
= 17 6835
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
imp 6833 6840
imp 6841 89
* 173 695
s 6843
= 7 6844
imp 6845 89
all 6846
imp 6847 89
* 1 6844
+ 6849 5
= 1553 6850
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 6848 6855
imp 6856 89
imp 6857 330
imp 3060 6858
all 6859
all 6860
imp 6861 89
imp 6842 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 704 655
imp 688 6871
all 6872
all 6873
imp 6874 89
all 6875
= 8 369
imp 6877 89
all 6878
imp 6879 89
imp 6880 273
imp 234 6881
all 6882
imp 6857 655
imp 3060 6884
all 6885
all 6886
imp 6887 89
all 6888
imp 6889 89
imp 5888 6890
imp 6883 6891
imp 234 6892
= 4336 5
imp 6894 89
all 6895
imp 6896 89
* 173 1553
s 6898
= 7 6899
imp 6900 89
all 6901
imp 6902 89
* 1 6899
+ 6904 5
= 1711 6905
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
imp 6903 6910
imp 6911 89
imp 6912 655
imp 516 6913
all 6914
all 6915
imp 6916 89
all 6917
imp 6918 89
imp 6897 6919
imp 276 6920
imp 234 6921
all 6922
= 4391 5
imp 6924 89
all 6925
imp 6926 89
= 1762 526
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 523 6932
imp 6933 89
imp 6934 655
imp 516 6935
all 6936
all 6937
imp 6938 89
all 6939
imp 6940 89
imp 6927 6941
imp 276 6942
imp 234 6943
all 6944
all 6945
spec 668 132 1290
spec 6946 117 6947
spec 6923 17 6948
spec 6893 1 6949
mp 234 6950 1290
mp 6798 6951 1290
= 1900 4728
imp 6953 89
all 6954
imp 6955 89
= 4091 6811
imp 6957 89
all 6958
imp 6959 89
imp 6816 5888
imp 6960 6961
= 4336 17
imp 6963 89
all 6964
imp 6965 89
imp 113 6897
imp 6966 6967
all 6968
spec 130 132 1290
spec 6969 4717 6970
spec 6962 1 6971
= 4717 4717
spec 6954 5 1290
refl 4717
law 6975
mp 6973 6974 6976
intro 6977
mp 6956 6972 6978
mp 6802 6979 1290
mp 1908 6952 6980
* 1819 5
s 6982
= 1968 6983
imp 6984 89
all 6985
imp 6986 89
* 1 6983
+ 6988 369
= 17 6989
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
imp 6987 6994
imp 6995 89
= 174 695
imp 6997 89
all 6998
imp 6999 89
imp 6912 330
imp 7000 7001
all 7002
all 7003
imp 7004 89
imp 6996 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
* 568 117
s 7014
= 567 7015
imp 7016 89
all 7017
imp 7018 89
* 1 7015
+ 7020 132
= 5 7021
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
imp 7019 7026
imp 7027 89
= 132 1336
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
imp 1334 7033
imp 7034 89
= 117 1336
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 1334 7040
imp 7041 89
imp 7035 7042
imp 3060 7043
all 7044
all 7045
imp 7046 89
imp 7028 7047
imp 7048 89
imp 7049 89
all 7050
imp 6880 421
imp 234 7052
all 7053
imp 5892 502
imp 234 7055
all 7056
* 1819 132
s 7058
= 174 7059
imp 7060 89
all 7061
imp 7062 89
* 1 7059
+ 7064 17
= 5 7065
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
imp 7063 7070
imp 7071 89
= 369 526
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
imp 523 7077
imp 7078 89
imp 7079 540
imp 7000 7080
all 7081
all 7082
imp 7083 89
imp 7072 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 269 7089
imp 7057 7090
imp 498 7091
imp 269 373
imp 234 7093
all 7094
= 174 389
imp 7096 89
all 7097
imp 7098 89
* 1 389
+ 7100 17
= 5 7101
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
imp 7099 7106
imp 7107 89
= 517 697
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 694 7113
imp 7114 89
= 117 697
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
imp 694 7120
imp 7121 89
imp 7115 7122
imp 516 7123
all 7124
all 7125
imp 7126 89
imp 7108 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 368 7132
imp 7095 7133
imp 364 7134
all 7135
spec 556 1 1290
spec 555 5 7137
spec 7136 117 7138
spec 7092 17 7139
mp 230 7140 1290
mp 7054 7141 1290
= 6812 17
imp 7143 89
all 7144
imp 7145 89
= 118 6811
imp 7147 89
all 7148
imp 7149 89
+ 524 132
= 133 7151
imp 7152 89
all 7153
imp 7154 89
+ 7151 1
= 7156 5
imp 7157 89
all 7158
imp 7159 89
imp 7160 640
imp 7155 7161
spec 1911 4728 1912
spec 7162 5 7163
= 4619 4728
spec 7148 369 1290
spec 2611 369 2612
mp 7165 7166 7167
intro 7168
mp 7150 7164 7169
mp 7146 7170 1290
mp 122 7142 7171
* 2213 5
s 7173
= 3274 7174
imp 7175 89
all 7176
imp 7177 89
* 1 7174
+ 7179 517
= 17 7180
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
imp 7178 7185
imp 7186 89
= 174 1553
imp 7188 89
all 7189
imp 7190 89
* 173 1711
s 7192
= 7 7193
imp 7194 89
all 7195
imp 7196 89
* 1 7193
+ 7198 5
= 1762 7199
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
imp 7197 7204
imp 7205 89
imp 7206 330
imp 7191 7207
all 7208
all 7209
imp 7210 89
imp 7187 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
spec 7217 1 1290
imp 6857 7042
imp 3060 7221
all 7222
all 7223
imp 7224 89
imp 7028 7225
imp 7226 89
spec 7008 17 1290
mp 7028 1290 1290
= 369 1636
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 1635 7234
imp 7235 89
= 132 1636
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 1635 7241
imp 7242 89
imp 7236 7243
imp 2011 7244
= 369 697
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
imp 694 7250
imp 7251 89
imp 7115 7252
imp 7191 7253
all 7254
spec 7255 5 1290
spec 7245 1 7256
mp 3060 7257 1290
= 7 2013
imp 7259 89
all 7260
imp 7261 89
+ 2018 5
= 1711 7263
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
imp 7262 7268
imp 7269 89
imp 7270 7236
imp 2011 7271
imp 7206 7115
imp 7191 7273
all 7274
spec 7275 5 1290
spec 7272 1 7276
mp 3060 7277 1290
mp 6857 7278 1290
mp 7035 7258 7279
intro 7280
intro 7281
gen 7282
gen 7283
mp 7224 7229 7284
intro 7285
mp 7227 7228 7286
intro 7287
mp 7010 7220 7288
intro 7289
intro 7290
mp 7046 1290 1290
intro 7292
intro 7293
mp 7048 1290 7294
intro 7295
dne 7296
mp 7046 7291 7297
intro 7298
intro 7229
intro 7300
mp 7048 1290 7301
intro 7302
dne 7303
mp 7028 7299 7304
intro 7305
mp 7049 7306 1290
mp 7219 1290 7307
intro 7308
gen 7309
mp 7051 7172 7310
intro 7311
dne 7312
mp 7013 1290 7313
intro 7314
gen 7315
mp 6876 6981 7316
intro 7317
dne 7318
intro 7319
mp 6802 1290 1290
intro 7321
intro 7322
mp 6804 1290 7323
intro 7324
dne 7325
mp 6802 7320 7326
intro 7327
mp 6798 1290 1290
intro 7329
intro 7330
mp 6804 1290 7331
intro 7332
dne 7333
mp 6798 7328 7334
intro 7335
mp 6805 1290 1290
intro 7337
intro 7338
mp 6807 1290 7339
intro 7340
dne 7341
mp 6805 7336 7342
intro 7343
mp 234 1290 1290
intro 7345
intro 7346
mp 6807 1290 7347
intro 7348
dne 7349
mp 234 7344 7350
intro 7351
mp 6808 7352 1290
mp 6870 1290 7353
intro 7354
gen 7355
mp 6810 6827 7356
intro 7357
dne 7358
gen 7359
gen 7360
gen 7361
gen 7362
mp 721 6795 7363
intro 7364
imp 704 7042
imp 1373 7366
all 7367
all 7368
imp 7369 89
all 7370
imp 7371 89
imp 269 7372
all 7373
spec 7373 5 1290
mp 1298 7375 2079
intro 7376
= 174 566
imp 7378 89
all 7379
imp 7380 89
imp 7381 7366
all 7382
all 7383
imp 7384 89
all 7385
imp 7386 89
imp 428 7387
imp 7373 7388
all 7389
= 2 17
imp 7391 89
all 7392
imp 7393 89
= 174 0
imp 7395 89
all 7396
imp 7397 89
imp 7398 656
all 7399
all 7400
imp 7401 89
all 7402
imp 7403 89
imp 7394 7404
ind 7373
= 0 323
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
imp 312 7411
imp 7412 89
imp 1343 7413
imp 7398 7414
all 7415
all 7416
spec 7402 0 1290
= 670 0
imp 7419 89
all 7420
imp 7421 89
imp 102 4503
imp 7422 7423
spec 4512 0 4513
spec 7424 5 7425
mp 7398 7426 1290
spec 102 5 1290
mp 7394 7427 7428
mp 4596 4597 7429
intro 7430
dne 7431
intro 7432
intro 7433
gen 7434
gen 7435
mp 7417 7418 7436
intro 7437
intro 7438
mp 7405 7406 7439
mp 269 1290 1290
= 174 568
imp 7442 89
all 7443
imp 7444 89
imp 6857 540
imp 7445 7446
all 7447
all 7448
imp 7449 89
all 7450
imp 7451 89
= 174 1819
imp 7453 89
all 7454
imp 7455 89
imp 6912 7122
imp 7456 7457
all 7458
all 7459
imp 7460 89
all 7461
imp 7462 89
* 566 369
s 7464
= 174 7465
imp 7466 89
all 7467
imp 7468 89
* 1 7465
+ 7470 17
= 5 7471
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 7469 7476
imp 7477 89
imp 7252 7122
imp 688 7479
all 7480
all 7481
imp 7482 89
imp 7478 7483
imp 7484 89
imp 7485 89
all 7486
= 59 517
imp 7488 89
all 7489
imp 7490 89
imp 6880 7491
imp 234 7492
all 7493
* 568 517
s 7495
= 174 7496
imp 7497 89
all 7498
imp 7499 89
* 1 7496
+ 7501 17
= 5 7502
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
imp 7500 7507
imp 7508 89
= 517 6850
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
imp 6848 7514
imp 7515 89
= 117 6850
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
imp 6848 7521
imp 7522 89
imp 7516 7523
imp 3060 7524
all 7525
all 7526
imp 7527 89
imp 7509 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
imp 6880 7533
imp 7494 7534
imp 1070 7535
= 59 524
imp 7537 89
all 7538
imp 7539 89
imp 269 7540
imp 234 7541
all 7542
= 5 1529
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
imp 1527 7548
imp 7549 89
= 524 6905
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
imp 6903 7555
imp 7556 89
= 117 6905
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
imp 6903 7562
imp 7563 89
imp 7557 7564
imp 516 7565
all 7566
all 7567
imp 7568 89
imp 7550 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 5892 7574
imp 7543 7575
imp 1308 7576
all 7577
= 695 526
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
imp 523 7583
imp 7584 89
imp 7585 540
imp 516 7586
all 7587
all 7588
imp 7589 89
imp 512 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 269 7595
imp 505 7596
imp 498 7597
all 7598
all 7599
spec 556 5 1290
spec 7600 117 7601
spec 7578 17 7602
spec 7536 1 7603
mp 364 7604 1290
= 8 524
imp 7606 89
all 7607
imp 7608 89
imp 7609 7491
imp 234 7610
spec 7611 1 1290
mp 234 7612 1290
= 25 369
imp 7614 89
all 7615
imp 7616 89
imp 1908 113
imp 7617 7618
spec 130 1 1290
spec 129 117 7620
spec 7619 369 7621
mp 368 7622 1290
mp 1856 7623 1290
mp 5892 7613 7624
intro 7625
intro 7626
gen 7627
mp 376 7605 7628
= 4336 132
imp 7630 89
all 7631
imp 7632 89
= 25 695
imp 7634 89
all 7635
imp 7636 89
imp 6927 113
imp 7637 7638
spec 129 517 7620
spec 7639 117 7640
= 8 695
imp 7642 89
all 7643
imp 7644 89
imp 1871 7645
= 8 1553
imp 7647 89
all 7648
imp 7649 89
imp 6857 7650
all 7651
= 1711 323
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
imp 312 7657
imp 7658 89
= 8 1711
imp 7660 89
all 7661
imp 7662 89
imp 7659 7663
all 7664
all 7665
spec 561 517 1290
spec 7666 369 7667
spec 7652 17 7668
spec 7646 1 7669
mp 1643 7670 1290
mp 7609 7641 7671
mp 7633 7672 1290
mp 368 7629 7673
= 174 2213
imp 7675 89
all 7676
imp 7677 89
imp 7206 7523
imp 7678 7679
all 7680
all 7681
imp 7682 89
all 7683
imp 7684 89
spec 7683 1 1290
imp 2970 89
= 670 524
imp 7688 89
all 7689
imp 7690 89
* 288 695
s 7692
= 7 7693
imp 7694 89
all 7695
imp 7696 89
* 1 7693
+ 7698 5
= 517 7699
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
imp 7697 7704
imp 7705 89
= 132 7699
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
imp 7697 7711
imp 7712 89
imp 7706 7713
imp 7691 7714
= 369 6905
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
imp 6903 7720
imp 7721 89
imp 7557 7722
imp 7000 7723
all 7724
spec 7725 5 1290
spec 7715 1 7726
mp 688 7727 1290
* 288 1711
s 7729
= 7 7730
imp 7731 89
all 7732
imp 7733 89
* 1 7730
+ 7735 5
= 1762 7736
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
imp 7734 7741
imp 7742 89
imp 7743 7706
imp 7691 7744
* 173 1762
s 7746
= 7 7747
imp 7748 89
all 7749
imp 7750 89
v n12
* 1 7747
+ 7753 5
= 7752 7754
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
imp 7751 7759
imp 7760 89
imp 7761 7557
imp 7000 7762
all 7763
spec 7764 5 1290
spec 7745 1 7765
mp 688 7766 1290
mp 6912 7767 1290
mp 7252 7728 7768
intro 7769
= 25 517
imp 7771 89
all 7772
imp 7773 89
imp 855 4503
imp 126 7775
spec 215 5 1290
spec 7776 369 7777
= 670 6
imp 7779 89
all 7780
imp 7781 89
imp 7782 126
spec 257 5 1290
spec 7783 369 7784
mp 7456 7785 1290
mp 7774 7778 7786
mp 7687 7787 1290
mp 688 7770 7788
mp 7122 1290 7789
intro 7790
* 6 695
s 7792
= 174 7793
imp 7794 89
all 7795
imp 7796 89
* 1 7793
+ 7798 17
= 132 7799
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
imp 7797 7804
imp 7805 89
subst 893 5 369 1290 2467
* 1819 1553
s 7808
= 7 7809
imp 7810 89
all 7811
imp 7812 89
* 1 7809
+ 7814 5
= 1711 7815
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
imp 7813 7820
imp 7821 89
* 2213 695
s 7823
= 7 7824
imp 7825 89
all 7826
imp 7827 89
* 1 7824
+ 7829 5
= 132 7830
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
imp 7828 7835
imp 7836 89
= 567 7809
imp 7838 89
all 7839
imp 7840 89
+ 7814 132
= 1711 7842
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
imp 7841 7847
imp 7848 89
* 2213 1711
s 7850
= 1968 7851
imp 7852 89
all 7853
imp 7854 89
* 1 7851
+ 7856 369
= 1762 7857
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
imp 7855 7862
imp 7863 89
= 7 7851
imp 7865 89
all 7866
imp 7867 89
+ 7856 5
= 1762 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 7868 7874
imp 7875 89
imp 7876 3268
imp 7864 7877
* 2271 1762
s 7879
= 174 7880
imp 7881 89
all 7882
imp 7883 89
* 1 7880
+ 7885 17
= 7752 7886
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
imp 7884 7891
imp 7892 89
= 7 7880
imp 7894 89
all 7895
imp 7896 89
+ 7885 5
= 7752 7898
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
imp 7897 7903
imp 7904 89
imp 7905 109
imp 7893 7906
all 7907
* 288 7752
s 7909
= 174 7910
imp 7911 89
all 7912
imp 7913 89
v n13
* 1 7910
+ 7916 17
= 7915 7917
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
imp 7914 7922
imp 7923 89
= 7 7910
imp 7925 89
all 7926
imp 7927 89
+ 7916 5
= 7915 7929
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
imp 7928 7934
imp 7935 89
imp 7936 109
imp 7924 7937
all 7938
all 7939
v n14
= 7941 467
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
imp 465 7946
imp 7947 89
= 7941 622
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
imp 621 7953
imp 7954 89
imp 7955 109
imp 7948 7956
all 7957
all 7958
all 7959
spec 635 1553 1290
spec 7960 695 7961
spec 7940 369 7962
spec 7908 117 7963
spec 7878 1 7964
mp 7849 7965 1290
mp 7822 7966 1290
subst 7837 117 1 7967 1290
intro 7968
* 6 1711
s 7970
= 174 7971
imp 7972 89
all 7973
imp 7974 89
* 1 7971
+ 7976 17
= 1762 7977
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
imp 7975 7982
imp 7983 89
refl 369
law 7985
subst 5415 369 5 7807 7986
subst 7984 5 369 7987 1290
mp 7822 7969 7988
subst 7806 369 5 7807 7989
mp 7122 1290 7990
intro 7991
mp 7687 7791 7992
intro 7993
dne 7994
intro 7995
intro 7996
gen 7997
gen 7998
mp 7460 7686 7999
intro 8000
intro 8001
mp 7482 1290 1290
intro 8003
intro 8004
mp 7484 1290 8005
intro 8006
dne 8007
mp 7482 8002 8008
intro 8009
mp 7478 1290 1290
intro 8011
intro 8012
mp 7484 1290 8013
intro 8014
dne 8015
mp 7478 8010 8016
intro 8017
mp 7485 8018 1290
mp 7685 1290 8019
intro 8020
gen 8021
mp 7487 7674 8022
intro 8023
dne 8024
mp 7463 1290 8025
intro 8026
gen 8027
mp 1645 1662 8028
intro 8029
dne 8030
mp 7452 1290 8031
intro 8032
gen 8033
mp 7371 7441 8034
intro 8035
dne 8036
intro 8037
imp 191 113
imp 4651 8039
spec 129 198 7620
spec 8040 17 8041
spec 107 1 1290
mp 107 8042 8043
mp 428 8044 1290
mp 269 8038 8045
intro 8046
intro 8047
gen 8048
mp 7390 7440 8049
mp 7374 7377 8050
intro 8051
intro 8052
intro 8053
gen 8054
gen 8055
gen 8056
gen 8057
mp 669 7365 8058
intro 8059
+ 475 5
= 8061 369
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
imp 621 8066
imp 8067 89
+ 475 17
= 8069 369
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
imp 465 8074
imp 8075 89
= 670 7465
imp 8077 89
all 8078
imp 8079 89
* 7465 1
+ 8081 117
= 8082 517
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
imp 8080 8087
imp 8088 89
= 7 7465
imp 8090 89
all 8091
imp 8092 89
+ 8081 5
= 8094 517
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
imp 8093 8099
imp 8100 89
imp 8101 854
imp 8089 8102
* 7496 1
+ 8104 17
= 8105 524
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
imp 7500 8110
imp 8111 89
= 7 7496
imp 8113 89
all 8114
imp 8115 89
+ 8104 5
= 8117 524
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
imp 8116 8122
imp 8123 89
imp 8124 109
imp 8112 8125
all 8126
= 592 695
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
imp 591 8132
imp 8133 89
= 294 695
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
imp 292 8139
imp 8140 89
imp 8141 109
imp 8134 8142
all 8143
all 8144
spec 611 132 1290
spec 8145 307 8146
spec 8127 5 8147
spec 8103 1 8148
+ 7470 5
= 517 8150
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
imp 8093 8155
imp 8156 89
imp 8157 8101
* 519 1
+ 8159 5
= 8160 524
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
imp 523 8165
imp 8166 89
imp 533 8167
all 8168
= 695 323
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
imp 312 8174
imp 8175 89
= 314 695
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
imp 312 8181
imp 8182 89
imp 8176 8183
all 8184
all 8185
spec 616 132 1290
spec 8186 117 8187
spec 8169 17 8188
spec 8158 5 8189
mp 474 8190 1290
mp 8076 8149 8191
spec 8158 1 8189
mp 629 8193 1290
mp 8068 8192 8194
intro 8195
intro 8196
gen 8197
gen 8198
gen 8199
gen 8200
gen 8201
mp 636 8060 8202
intro 8203
mp 312 1290 1290
intro 8205
intro 8206
mp 329 1290 8207
intro 8208
dne 8209
mp 312 1290 8210
mp 327 1290 1290
intro 8212
intro 8213
mp 329 1290 8214
intro 8215
dne 8216
spec 8071 1 1290
* 433 5
+ 8219 17
= 8220 1
subst 3615 132 323 1290 6021
= 8220 42
= 475 466
spec 66 308 1290
spec 8224 1 8225
refl 314
law 8227
subst 8223 313 322 8226 8228
subst 8221 323 132 8222 8229
mp 315 8218 8230
intro 8231
mp 8073 1290 8232
intro 8233
gen 8234
mp 326 8217 8235
intro 8236
dne 8237
mp 318 8211 8238
intro 8239
intro 8240
gen 8241
gen 8242
gen 8243
gen 8244
mp 617 8204 8245
intro 8246
imp 578 89
all 8248
+ 573 17
= 574 8250
= 2564 2610
= 132 117
imp 8252 8253
spec 6013 17 6014
spec 8254 573 8255
* 568 17
+ 8257 132
= 8258 1
= 517 1
* 568 1
+ 8261 117
+ 8257 117
= 8262 8263
= 670 568
imp 8265 89
all 8266
imp 8267 89
= 567 1819
imp 8269 89
all 8270
imp 8271 89
+ 6828 117
= 8273 517
+ 8261 132
= 8275 517
imp 8276 209
imp 8274 8277
imp 8272 8278
= 1968 2213
imp 8280 89
all 8281
imp 8282 89
+ 6982 132
= 8284 524
* 1819 1
+ 8286 369
= 8287 524
imp 8288 209
imp 8285 8289
imp 8283 8290
all 8291
= 3274 2271
imp 8293 89
all 8294
imp 8295 89
+ 7173 369
= 8297 695
* 2213 1
+ 8299 17
= 8300 695
imp 8301 209
imp 8298 8302
imp 8296 8303
all 8304
all 8305
s 1553
= 567 8307
imp 8308 89
all 8309
imp 8310 89
* 2271 5
+ 8312 117
= 8313 1553
* 2271 1
+ 8315 17
= 8316 1553
imp 8317 209
imp 8314 8318
imp 8311 8319
all 8320
all 8321
all 8322
all 5943
spec 586 369 1290
spec 8324 132 8325
spec 8323 17 8326
spec 8306 117 8327
spec 8292 1 8328
spec 8279 5 8329
mp 8268 8330 1290
mp 578 8331 1290
mp 575 8332 1290
mp 113 4476 8333
= 1968 1819
imp 8335 89
all 8336
imp 8337 89
= 8258 517
= 8262 517
imp 8340 269
imp 8339 8341
imp 8338 8342
= 3274 2213
imp 8344 89
all 8345
imp 8346 89
+ 6982 369
= 8348 524
+ 8286 132
= 8350 524
imp 8351 209
imp 8349 8352
imp 8347 8353
all 8354
= 5987 2271
imp 8356 89
all 8357
imp 8358 89
+ 7173 517
= 8360 695
imp 8361 8302
imp 8359 8362
all 8363
all 8364
spec 8323 117 8326
spec 8365 17 8366
spec 8355 5 8367
spec 8343 1 8368
mp 572 8369 1290
mp 575 8370 1290
mp 578 8371 1290
mp 209 8334 8372
subst 893 5 1 8373 2467
subst 1178 1 5 8374 1581
refl 8250
law 8376
subst 8264 5 1 8375 8377
= 1 8273
refl 577
law 8380
subst 8379 577 369 1290 8381
subst 8260 577 8250 8378 8382
subst 8259 369 8250 8383 1290
mp 8251 8256 8384
mp 3240 1290 8385
intro 8386
gen 8387
mp 8249 1290 8388
intro 8389
dne 8390
mp 37 1290 8391
intro 8392
gen 8393
mp 595 1290 8394
intro 8395
dne 8396
intro 8397
mp 603 1290 1290
intro 8399
intro 8400
mp 605 1290 8401
intro 8402
dne 8403
mp 603 8398 8404
intro 8405
mp 292 1290 1290
intro 8407
intro 8408
mp 605 1290 8409
intro 8410
dne 8411
mp 292 8406 8412
intro 8413
mp 606 8414 1290
intro 8415
mp 596 1290 1290
intro 8417
intro 8418
mp 598 1290 8419
intro 8420
dne 8421
mp 596 8416 8422
intro 8423
intro 6241
intro 8425
mp 598 1290 8426
intro 8427
dne 8428
mp 591 8424 8429
intro 8430
mp 599 8431 1290
intro 8432
intro 8433
gen 8434
gen 8435
gen 8436
gen 8437
mp 612 8247 8438
intro 8439
s 8258
+ 8441 1
= 8442 8258
imp 8443 89
all 8444
imp 8445 89
spec 186 574 1290
+ 8273 1
= 8448 8258
imp 8449 89
all 8450
imp 8451 89
= 8442 8273
imp 8453 89
all 8454
imp 8455 89
* 1819 117
+ 8457 369
s 8458
+ 8459 1
* 1819 17
+ 8461 132
= 8460 8462
imp 8463 89
all 8464
imp 8465 89
+ 8462 1
= 8467 5
imp 8468 89
all 8469
imp 8470 89
= 8460 5
imp 8472 89
all 8473
imp 8474 89
imp 8471 8475
imp 8466 8476
* 2213 132
+ 8478 517
s 8479
+ 8480 1
= 8481 17
imp 8482 89
all 8483
imp 8484 89
= 8481 5
imp 8486 89
all 8487
imp 8488 89
imp 113 8489
imp 8485 8490
all 8491
s 574
spec 130 8493 1290
spec 8492 577 8494
spec 8477 574 8495
+ 8257 568
+ 8497 1
= 8498 8273
imp 8499 89
all 8500
imp 8501 89
= 8442 8497
imp 8503 89
all 8504
imp 8505 89
+ 8457 1819
= 8460 8507
imp 8508 89
all 8509
imp 8510 89
+ 8507 1
= 8512 5
imp 8513 89
all 8514
imp 8515 89
imp 8516 8475
imp 8511 8517
+ 573 566
spec 8492 8519 8494
spec 8518 577 8520
+ 8257 566
+ 8522 1
= 8523 8497
imp 8524 89
all 8525
imp 8526 89
= 8442 8522
imp 8528 89
all 8529
imp 8530 89
+ 8457 568
= 8460 8532
imp 8533 89
all 8534
imp 8535 89
+ 8532 1
= 8537 5
imp 8538 89
all 8539
imp 8540 89
imp 8541 8475
imp 8536 8542
+ 573 288
spec 8492 8544 8494
spec 8543 8519 8545
= 8493 8544
= 8441 1
imp 8548 8475
spec 115 8493 1290
spec 8549 8544 8550
= 1 8522
addS 573 117
law 8553
refl 8544
law 8555
subst 8552 8544 8493 8554 8556
mp 8547 8551 8557
mp 8531 8546 8558
+ 8257 1
= 8560 8257
imp 8561 89
all 8562
imp 8563 89
+ 8457 1
= 8565 8457
imp 8566 89
all 8567
imp 8568 89
+ 8457 5
= 8537 8570
imp 8571 89
all 8572
imp 8573 89
imp 6077 8574
imp 8569 8575
+ 8478 1
= 8577 8478
imp 8578 89
all 8579
imp 8580 89
+ 8478 17
+ 8582 1
+ 8478 5
= 8583 8584
imp 8585 89
all 8586
imp 8587 89
imp 113 8588
imp 8581 8589
all 8590
* 2271 369
+ 8592 1
= 8593 117
imp 8594 89
all 8595
imp 8596 89
+ 8592 17
+ 8598 1
= 8599 140
imp 8600 89
all 8601
imp 8602 89
imp 113 8603
imp 8597 8604
all 8605
all 8606
spec 149 573 1290
spec 8607 573 8608
spec 8591 288 8609
spec 8576 566 8610
spec 97 573 1290
mp 8564 8611 8612
mp 572 8613 1290
mp 8527 8559 8614
mp 8506 8521 8615
+ 6828 1
= 8617 8273
imp 8618 89
all 8619
imp 8620 89
= 8498 6828
imp 8622 89
all 8623
imp 8624 89
= 8512 8461
imp 8626 89
all 8627
imp 8628 89
+ 8461 1
= 8630 5
imp 8631 89
all 8632
imp 8633 89
imp 8634 8516
imp 8629 8635
+ 8478 2213
+ 8637 1
= 8638 17
imp 8639 89
all 8640
imp 8641 89
= 8638 5
imp 8643 89
all 8644
imp 8645 89
imp 113 8646
imp 8642 8647
all 8648
spec 130 8519 1290
spec 8649 576 8650
spec 8636 577 8651
* 568 173
+ 8653 1
= 8654 6828
imp 8655 89
all 8656
imp 8657 89
= 8498 8653
imp 8659 89
all 8660
imp 8661 89
* 1819 288
= 8512 8663
imp 8664 89
all 8665
imp 8666 89
+ 8663 1
= 8668 5
imp 8669 89
all 8670
imp 8671 89
imp 8672 8516
imp 8667 8673
* 566 6
spec 8649 8675 8650
spec 8674 576 8676
= 8519 8675
= 8497 1
imp 8679 8516
spec 115 8519 1290
spec 8680 8675 8681
= 1 8653
mulS 566 5
law 8684
refl 8675
law 8686
subst 8683 8675 8519 8685 8687
mp 8678 8682 8688
mp 8662 8677 8689
= 1968 568
imp 8691 89
all 8692
imp 8693 89
= 3274 1819
imp 8695 89
all 8696
imp 8697 89
= 8668 6982
imp 8699 89
all 8700
imp 8701 89
imp 4503 8702
imp 8698 8703
= 5987 2213
imp 8705 89
all 8706
imp 8707 89
* 2213 17
+ 8709 1
= 8710 7173
imp 8711 89
all 8712
imp 8713 89
imp 113 8714
imp 8708 8715
all 8716
+ 2271 1
= 8718 117
imp 8719 89
all 8720
imp 8721 89
* 2271 17
+ 8723 1
= 8724 153
imp 8725 89
all 8726
imp 8727 89
imp 113 8728
imp 8722 8729
all 8730
all 8731
spec 162 566 1290
spec 8732 566 8733
spec 8717 6 8734
spec 8704 1 8735
spec 97 566 1290
mp 8694 8736 8737
mp 191 8738 1290
mp 8658 8690 8739
mp 8625 8652 8740
= 577 577
spec 8619 17 1290
mp 8742 8743 8381
intro 8744
mp 8621 8741 8745
mp 8502 8616 8746
mp 8456 8496 8747
= 577 574
= 8273 1
imp 8750 8471
spec 115 577 1290
spec 8751 574 8752
= 1 8258
refl 574
law 8755
subst 8754 574 369 1290 8756
subst 8750 369 574 8757 1290
mp 8749 8753 8758
mp 8452 8748 8759
mp 8446 8447 8760
intro 8761
imp 209 89
spec 564 1 1290
spec 563 5 8764
mp 8763 8765 1290
mp 191 8762 8766
intro 8767
dne 8768
intro 8769
intro 8770
intro 8771
gen 8772
gen 8773
gen 8774
gen 8775
gen 8776
gen 8777
mp 587 8440 8778
intro 8779
imp 1178 89
spec 215 1 1290
spec 214 5 8782
mp 209 8783 6689
imp 854 126
spec 115 5 1290
spec 8785 1 8786
subst 1178 1 5 1290 1581
mp 109 8787 8788
mp 113 1290 8789
intro 8790
mp 8781 8784 8791
intro 8792
gen 8793
gen 8794
mp 565 8780 8795
intro 8796
+ 5 322
= 8798 132
spec 7615 322 1290
* 5 433
+ 17 8801
= 8802 1
spec 4517 322 5651
subst 8803 323 132 8222 8804
mp 8799 8800 8805
intro 8806
mp 7617 1290 8807
intro 8808
gen 8809
mp 326 8217 8810
intro 8811
dne 8812
intro 8813
gen 8814
gen 8815
gen 8816
gen 8817
mp 562 8797 8818
intro 8819
s 5967
* 8821 1
* 7465 17
s 8823
= 8822 8824
imp 8825 89
all 8826
imp 8827 89
imp 806 8828
all 8829
imp 8830 89
all 8831
imp 209 373
imp 234 8833
all 8834
* 6 517
s 8836
* 8837 1
* 1218 17
s 8839
= 8838 8840
imp 8841 89
all 8842
imp 8843 89
imp 428 8844
all 8845
imp 8846 89
all 8847
imp 8848 89
imp 8835 8849
imp 364 8850
spec 447 17 1290
spec 8851 5 8852
mp 498 8853 1290
mp 505 8854 1290
+ 7470 117
= 5 8856
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
imp 8080 8861
imp 8862 89
imp 704 7122
imp 688 8864
all 8865
all 8866
imp 8867 89
imp 8863 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
s 8219
* 432 369
+ 8875 17
* 8874 8876
+ 369 8877
= 8878 467
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
imp 465 8883
imp 8884 89
* 7496 117
s 8886
* 7495 524
+ 8888 132
* 8887 8889
+ 524 8890
= 8891 526
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
imp 523 8896
imp 8897 89
imp 533 8898
imp 516 8899
all 8900
all 8901
imp 8902 89
imp 8885 8903
imp 8904 89
s 313
* 307 132
+ 8907 5
* 8906 8908
+ 132 8909
spec 8871 8910 1290
= 25 432
imp 8912 89
all 8913
imp 8914 89
imp 126 7782
spec 180 5 1290
spec 8916 307 8917
= 133 432
imp 8919 89
all 8920
imp 8921 89
imp 1908 126
imp 1852 8923
spec 4660 117 4661
spec 8924 307 8925
mp 1330 8926 1290
+ 1410 1
= 8928 432
imp 8929 89
all 8930
imp 8931 89
= 133 1410
imp 8933 89
all 8934
imp 8935 89
= 1900 1463
imp 8937 89
all 8938
imp 8939 89
+ 1463 1
= 8941 5
imp 8942 89
all 8943
imp 8944 89
imp 8945 1908
imp 8940 8946
= 4091 17
imp 8948 89
all 8949
imp 8950 89
imp 113 5888
imp 8951 8952
all 8953
spec 130 117 1290
spec 8954 1202 8955
spec 8947 307 8956
= 117 1202
spec 6566 1202 6567
= 1 1410
spec 56 117 1290
refl 1202
law 8962
subst 8960 1202 117 8961 8963
mp 8958 8959 8964
mp 8936 8957 8965
= 8941 573
imp 8967 89
all 8968
imp 8969 89
imp 1908 8970
imp 2742 8971
= 221 568
imp 8973 89
all 8974
imp 8975 89
* 51 17
+ 8977 1
= 8978 6828
imp 8979 89
all 8980
imp 8981 89
imp 113 8982
imp 8976 8983
all 8984
= 8978 153
imp 8986 89
all 8987
imp 8988 89
imp 113 8989
imp 498 8990
all 8991
all 8992
spec 162 51 1290
spec 8993 173 8994
spec 8985 117 8995
spec 8972 117 8996
spec 225 17 1290
mp 5846 8997 8998
spec 97 117 1290
mp 4716 8999 9000
mp 8932 8966 9001
mp 8922 8927 9002
mp 8915 8918 9003
mp 465 1290 9004
* 1 8908
+ 9006 132
* 9007 308
+ 9008 5
= 8910 9009
spec 8880 9007 1290
s 475
* 9012 8876
+ 369 9013
* 1 8876
+ 9015 369
* 9016 433
+ 9017 17
= 9014 9018
s 8081
* 7464 517
+ 9021 5
* 9020 9022
+ 517 9023
* 1 9022
+ 9025 517
* 9026 7465
+ 9027 5
= 9024 9028
all 9029
s 8104
* 7495 17
+ 9032 5
* 9031 9033
+ 17 9034
* 1 9033
+ 9036 17
* 9037 7496
+ 9038 5
= 9035 9039
all 9040
all 9041
spec 460 307 1290
spec 9042 132 9043
spec 9030 5 9044
spec 9019 1 9045
mp 9010 9011 9046
intro 9047
mp 8882 9005 9048
intro 9049
mp 8885 1290 9050
= 8159 8890
imp 9052 89
all 9053
imp 9054 89
* 1523 1
= 9056 5
imp 9057 89
all 9058
imp 9059 89
+ 695 5
= 9061 1529
imp 9062 89
all 9063
imp 9064 89
imp 9065 89
imp 1527 9066
imp 9067 89
imp 9060 9068
imp 1536 9069
+ 9021 117
* 8824 9071
* 566 695
s 9073
= 174 9074
imp 9075 89
all 9076
imp 9077 89
* 1 9074
+ 9079 17
= 1553 9080
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
imp 9078 9085
imp 9086 89
* 9074 1
= 9088 5
imp 9089 89
all 9090
imp 9091 89
+ 1553 5
= 9093 9080
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
imp 9078 9098
imp 9099 89
imp 9092 9100
imp 9087 9101
all 9102
* 2013 1
= 9104 5
imp 9105 89
all 9106
imp 9107 89
+ 1711 5
= 9109 2019
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
imp 2017 9114
imp 9115 89
imp 9108 9116
imp 2026 9117
all 9118
all 9119
= 1762 467
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
imp 465 9125
imp 9126 89
+ 1762 5
= 9128 467
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
imp 465 9133
imp 9134 89
imp 479 9135
imp 9127 9136
all 9137
all 9138
all 9139
spec 493 517 1290
spec 9140 369 9141
spec 9120 5 9142
spec 9103 1 9143
spec 9070 9072 9144
mp 533 9145 1290
= 8159 8887
imp 9147 89
all 9148
imp 9149 89
* 1819 524
s 9151
* 9152 132
s 9153
= 9056 9154
imp 9155 89
all 9156
imp 9157 89
* 9154 5
= 9056 9159
imp 9160 89
all 9161
imp 9162 89
imp 9158 9163
= 9088 17
imp 9165 89
all 9166
imp 9167 89
= 9088 69
imp 9169 89
all 9170
imp 9171 89
imp 9168 9172
all 9173
spec 254 8821 1290
spec 9174 8824 9175
spec 9164 9071 9176
* 6 524
s 9178
* 9179 1
= 9180 9154
imp 9181 89
all 9182
imp 9183 89
imp 1269 9184
spec 9185 5 1290
mp 516 9186 1290
mp 9150 9177 9187
mp 9055 9146 9188
intro 9189
intro 9190
gen 9191
gen 9192
mp 8902 9051 9193
intro 9194
mp 8905 8911 9195
intro 9196
mp 8873 1290 9197
intro 9198
gen 9199
mp 8832 8855 9200
intro 9201
dne 9202
intro 9203
intro 9204
intro 9205
gen 9206
gen 9207
gen 9208
gen 9209
mp 557 8820 9210
intro 9211
mp 465 1290 1290
intro 9213
intro 9214
mp 473 1290 9215
intro 9216
dne 9217
mp 465 1290 9218
mp 471 1290 1290
intro 9220
intro 9221
mp 473 1290 9222
intro 9223
dne 9224
= 4741 8856
imp 9226 89
all 9227
imp 9228 89
= 8081 17
imp 9230 89
all 9231
+ 524 117
+ 7501 132
= 9233 9234
imp 9235 89
all 9236
imp 9237 89
* 8 7465
+ 9239 117
= 4741 9240
spec 9236 8 1290
* 18 7496
+ 9243 132
= 2610 9244
* 5 7465
+ 9246 117
= 1 524
refl 517
law 9249
subst 9248 517 9247 1290 9250
* 17 7496
+ 9252 132
+ 9253 1
= 9254 9244
* 7496 5
= 1 9256
refl 8081
law 9258
subst 9257 8081 17 1290 9259
subst 866 17 8081 9260 2772
+ 9253 9256
= 9262 1
* 1 2400
* 5 2400
+ 5179 117
+ 9265 9266
+ 5 9267
+ 5111 9268
+ 9264 9269
+ 1 9270
= 1 9244
= 9244 1
+ 9265 5179
+ 5 9274
+ 5111 9275
+ 9264 9276
+ 1 9277
+ 9278 117
* 369 517
* 5 9280
* 17 9280
+ 9282 5184
+ 17 9283
+ 5117 9284
+ 9281 9285
+ 5 9286
+ 9287 132
= 9288 1
+ 9277 117
+ 1 9290
+ 9286 132
+ 5 9292
= 9293 8
= 9292 1
+ 9276 117
+ 9264 9296
+ 9285 132
+ 9281 9298
+ 9281 1
= 9299 9300
= 9298 1
+ 9275 117
+ 5111 9303
+ 9284 132
+ 5117 9305
= 9306 5122
= 9305 1
+ 9274 117
+ 5 9309
+ 9283 132
+ 17 9311
= 9312 25
+ 9283 1
+ 9282 5185
= 9314 9315
* 517 524
* 117 9317
+ 9318 5
+ 9319 1
+ 9318 8
= 9320 9321
all 9322
spec 23 9265 1290
spec 9323 5179 9324
spec 9316 117 9325
refl 9310
law 9327
subst 9313 9309 9267 9326 9328
+ 9284 1
+ 17 9314
= 9330 9331
+ 117 8
= 164 9333
all 9334
spec 23 5 1290
spec 9335 9274 9336
spec 9332 117 9337
subst 9308 9310 9268 9329 9338
refl 9304
law 9340
subst 9307 9303 9268 9339 9341
+ 9285 1
+ 5117 9330
= 9343 9344
+ 4060 5
+ 9346 1
+ 4060 8
= 9347 9348
all 9349
spec 23 5111 1290
spec 9350 9275 9351
spec 9345 117 9352
subst 9302 9304 9269 9342 9353
refl 9297
law 9355
subst 9301 9296 9269 9354 9356
+ 9286 1
+ 9281 9343
= 9358 9359
* 17 9317
+ 9361 5
+ 9362 1
+ 9361 8
= 9363 9364
all 9365
spec 23 9264 1290
spec 9366 9276 9367
spec 9360 117 9368
subst 9295 9297 9270 9357 9369
refl 9291
law 9371
subst 9294 9290 9270 9370 9372
+ 9287 1
+ 5 9358
= 9374 9375
spec 22 9277 2347
spec 9376 117 9377
subst 9289 9291 9271 9373 9378
= 9244 2564
= 9243 1
+ 2400 369
+ 51 9382
* 13 9383
+ 9280 517
+ 51 9385
* 4565 9386
= 9387 1
+ 9264 5111
+ 1 9389
+ 9390 9275
+ 9281 5117
+ 5 9392
+ 9393 9284
= 9394 1
+ 9389 9275
+ 1 9396
+ 9392 9284
+ 5 9398
= 9399 8
+ 9392 1
+ 9281 5122
= 9401 9402
spec 9366 5111 9367
spec 9403 9275 9404
refl 9397
law 9406
subst 9400 9396 9277 9405 9407
+ 9393 1
+ 5 9401
= 9409 9410
spec 22 9389 2347
spec 9411 9275 9412
subst 9395 9397 9278 9408 9413
* 1 9383
* 5 9383
+ 9415 9416
* 5 9386
* 17 9386
+ 9418 9419
= 9420 1
+ 9390 9416
+ 9393 9419
= 9423 9409
= 9419 1
* 5 51
* 5 9382
+ 9426 9427
* 17 51
* 17 9385
+ 9429 9430
= 9431 1
+ 5 9427
+ 17 9430
= 9434 25
+ 9280 1
* 17 9436
+ 9282 70
= 9437 9438
* 117 8
+ 153 243
= 9440 9441
all 9442
spec 74 5 1290
spec 9443 2400 9444
spec 9439 369 9445
refl 9433
law 9447
subst 9435 9427 9274 9446 9448
+ 1 9430
= 9431 9450
spec 53 5 1290
refl 9428
law 9453
subst 9451 9426 5 9452 9454
subst 9432 9433 9275 9449 9455
* 17 221
+ 9429 70
= 9457 9458
spec 9443 51 9444
spec 9459 9382 9460
subst 9425 9428 9275 9456 9461
refl 9422
law 9463
subst 9424 9416 9275 9462 9464
+ 1 9419
= 9420 9466
= 9418 1
* 1 9382
+ 52 9469
* 5 9385
+ 9426 9471
= 9472 1
+ 1 9469
+ 5 9471
= 9475 8
* 5 9436
+ 9281 59
= 9477 9478
spec 74 1 1290
spec 73 2400 9480
spec 9479 369 9481
refl 9474
law 9483
subst 9476 9469 9389 9482 9484
+ 1 9471
= 9472 9486
spec 53 1 1290
refl 9470
law 9489
subst 9487 52 1 9488 9490
subst 9473 9474 9390 9485 9491
* 5 221
+ 9426 59
= 9493 9494
spec 73 51 9480
spec 9495 9382 9496
subst 9468 9470 9390 9492 9497
refl 9417
law 9499
subst 9467 9415 9390 9498 9500
subst 9421 9422 9391 9465 9501
* 4565 1
+ 59 70
= 9503 9504
spec 80 1 1290
spec 79 5 9506
spec 9505 9383 9507
subst 9388 9417 9391 9502 9508
subst 9388 9391 9278 9414 9509
* 13 7465
* 4565 7496
= 9512 9503
= 7496 1
+ 9382 51
+ 9385 51
= 9516 1
+ 51 369
+ 2400 9518
+ 9280 221
+ 51 9436
= 9520 9521
+ 9317 8
+ 9317 1
+ 5 9524
= 9523 9525
all 9526
spec 34 2400 1290
spec 9527 51 9528
spec 9522 369 9529
+ 369 51
+ 2400 9531
+ 517 51
+ 9280 9533
= 9534 9436
spec 4206 51 4207
refl 9532
law 9537
subst 9535 9531 9518 9536 9538
+ 9385 1
+ 9280 4091
= 9540 9541
+ 9317 5
+ 9543 1
= 9544 9523
all 9545
spec 23 2400 1290
spec 9546 369 9547
spec 9542 51 9548
subst 9517 9532 9519 9539 9549
subst 9517 9519 9383 9530 9550
s 9382
= 1 9516
+ 9382 0
s 9554
+ 9385 0
s 9556
= 9557 198
add0 9382
law 9559
refl 9555
law 9561
subst 9558 9554 9382 9560 9562
addS 9382 0
law 9564
subst 9517 9555 9552 9563 9565
refl 9515
law 9567
subst 9553 9515 9552 9566 9568
= 7496 198
= 7495 1
+ 51 132
* 9572 369
* 9518 517
= 9574 1
+ 369 2400
spec 4206 2400 4207
+ 1463 2400
+ 1492 9280
+ 1 9280
= 9579 9580
spec 56 369 1290
refl 9578
law 9583
subst 9581 1463 369 9582 9584
* 9518 1
+ 55 937
= 9586 9587
* 2387 1
+ 55 59
= 9589 9590
all 9591
spec 80 51 1290
spec 9592 132 9593
spec 9588 369 9594
subst 9575 9578 9576 9585 9595
subst 9575 9576 9382 9577 9596
= 7495 5153
= 568 1
+ 132 51
spec 4081 51 4082
= 1 9531
= 9531 1
s 4979
+ 369 0
s 9605
= 9606 198
add0 132
law 9608
refl 9604
law 9610
subst 9607 4979 132 9609 9611
addS 132 0
law 9613
subst 9603 9604 566 9612 9614
refl 9600
law 9616
subst 9602 9600 566 9615 9617
subst 9599 9600 9572 9601 9618
refl 7464
law 9620
subst 9598 566 9572 9619 9621
subst 9571 9573 9382 9597 9622
refl 7465
law 9624
subst 9570 7464 9382 9623 9625
subst 9514 9552 9515 9569 9626
subst 9514 9515 9383 9551 9627
refl 9511
law 9629
subst 9513 7465 9383 9628 9630
= 9243 7501
refl 9239
law 9633
subst 9632 8 13 6448 9634
subst 9381 9511 9384 9631 9635
subst 9381 9384 9278 9510 9636
refl 9240
law 9638
subst 9380 9239 9278 9637 9639
subst 9273 9279 9271 9379 9640
subst 9272 9240 9271 9641 9639
+ 9268 9390
+ 5184 132
+ 9282 9644
+ 17 9645
+ 9646 9393
= 9647 1
+ 5111 9267
+ 9264 9649
+ 1 9650
+ 5 9651
+ 5117 9645
+ 9281 9653
+ 5 9654
+ 17 9655
= 9656 1
+ 5 9650
+ 1 9658
+ 17 9654
+ 5 9660
= 9661 8
= 9660 1
+ 5 9649
+ 9264 9664
+ 17 9653
+ 9281 9666
= 9667 9300
+ 17 5122
+ 5117 25
= 9669 9670
+ 5 118
= 9333 9672
all 9673
spec 34 5 1290
spec 9674 5111 9675
spec 9671 9267 9676
refl 9665
law 9678
subst 9668 9664 9269 9677 9679
+ 17 9300
+ 9281 25
= 9681 9682
spec 9674 9264 9675
spec 9683 9649 9684
subst 9663 9665 9270 9680 9685
refl 9659
law 9687
subst 9662 9658 9270 9686 9688
spec 9674 1 9675
spec 32 9650 9690
subst 9657 9659 9271 9689 9691
+ 9267 9390
+ 5 9693
+ 9645 9393
+ 17 9695
= 9696 25
= 9695 1
+ 5111 9266
+ 9264 9699
+ 1 9700
+ 9265 9701
+ 5117 9644
+ 9281 9703
+ 5 9704
+ 9282 9705
= 9706 1
+ 9265 9700
+ 1 9708
+ 9282 9704
+ 5 9710
= 9711 8
= 9710 1
+ 9265 9699
+ 9264 9714
+ 9282 9703
+ 9281 9716
= 9717 9300
+ 9282 5122
+ 9282 1
+ 5117 9720
= 9719 9721
+ 9318 1
+ 5 9723
= 9321 9724
all 9725
spec 34 9265 1290
spec 9726 5111 9727
spec 9722 9266 9728
refl 9715
law 9730
subst 9718 9714 9649 9729 9731
+ 9282 9300
+ 9281 9720
= 9733 9734
spec 9726 9264 9727
spec 9735 9699 9736
subst 9713 9715 9650 9732 9737
refl 9709
law 9739
subst 9712 9708 9650 9738 9740
+ 9282 8
+ 5 9720
= 9742 9743
spec 9726 1 9727
spec 9744 9700 9745
subst 9707 9709 9651 9741 9746
+ 9266 9390
+ 9265 9748
+ 9644 9393
+ 9282 9750
= 9751 9720
= 9750 1
+ 9264 5120
+ 1 9754
+ 5179 9755
+ 5117 132
+ 9281 9757
+ 5 9758
+ 5184 9759
= 9760 1
+ 5179 9754
+ 1 9762
+ 5184 9758
+ 5 9764
= 9765 8
= 9764 1
+ 5179 5120
+ 9264 9768
+ 5184 9757
+ 9281 9770
= 9771 9300
+ 5184 5122
+ 5117 5185
= 9773 9774
+ 4307 8
+ 4307 1
+ 5 9777
= 9776 9778
all 9779
spec 34 5179 1290
spec 9780 5111 9781
spec 9775 117 9782
refl 9769
law 9784
subst 9772 9768 9699 9783 9785
+ 5184 9300
+ 9281 5185
= 9787 9788
spec 9780 9264 9781
spec 9789 5120 9790
subst 9767 9769 9700 9786 9791
refl 9763
law 9793
subst 9766 9762 9700 9792 9794
+ 5184 8
+ 5 5185
= 9796 9797
spec 9780 1 9781
spec 9798 9754 9799
subst 9761 9763 9701 9795 9800
+ 117 9390
+ 5179 9802
+ 132 9393
+ 5184 9804
= 9805 5185
= 9804 1
+ 117 9389
+ 1 9808
+ 132 9392
+ 5 9810
= 9811 8
= 9810 1
+ 9264 5133
+ 9281 5135
= 9815 9300
refl 9814
law 9817
subst 9816 5133 5120 5138 9818
+ 132 9300
+ 9281 133
= 9820 9821
+ 369 8
+ 5 1900
= 9823 9824
all 9825
spec 34 117 1290
spec 9826 9264 9827
spec 9822 5111 9828
subst 9813 9814 9754 9819 9829
refl 9809
law 9831
subst 9812 9808 9754 9830 9832
spec 9826 1 9827
spec 5128 9389 9834
subst 9807 9809 9755 9833 9835
refl 9803
law 9837
subst 9806 9802 9755 9836 9838
+ 9644 1
+ 5184 133
= 9840 9841
+ 4307 5
+ 9843 1
= 9844 9776
all 9845
spec 23 5179 1290
spec 9846 117 9847
spec 9842 9390 9848
subst 9753 9803 9756 9839 9849
subst 9753 9756 9701 9801 9850
refl 9749
law 9852
subst 9752 9748 9701 9851 9853
+ 9645 1
+ 9282 9840
= 9855 9856
spec 9323 9266 9324
spec 9857 9390 9858
subst 9698 9749 9702 9854 9859
subst 9698 9702 9651 9747 9860
refl 9694
law 9862
subst 9697 9693 9651 9861 9863
+ 9646 1
+ 17 9855
= 9865 9866
spec 9335 9267 9336
spec 9867 9390 9868
subst 9648 9694 9652 9864 9869
subst 9648 9652 9271 9692 9870
+ 9268 8081
+ 9646 9256
= 9873 9865
= 9256 1
* 9383 1
* 9386 5
= 9877 1
* 9382 1
+ 55 9879
* 51 5
* 9385 5
+ 9881 9882
= 9883 1
+ 1 9879
+ 5 9882
= 9886 8
= 9882 1
* 2400 1
+ 9889 937
* 9280 5
+ 9891 1096
= 9892 1
+ 9264 937
+ 9281 1096
= 9895 9300
refl 9894
law 9897
subst 9896 937 5111 5156 9898
= 9892 6709
= 9891 1
* 132 5111
* 369 5117
= 9903 1
* 2374 369
* 5179 1
* 5 937
= 9906 9907
spec 86 1 1290
spec 85 132 9909
spec 9908 369 9910
* 764 369
* 934 517
= 9913 5153
= 937 5111
spec 66 132 1290
spec 9915 1 9916
refl 9912
law 9918
subst 9914 764 2374 9917 9919
= 1 9913
* 934 1
* 369 59
= 9922 9923
* 1096 1
* 517 59
= 9925 9926
all 9927
spec 86 132 1290
spec 9928 1 9929
spec 9924 369 9930
subst 9921 9912 9902 9931 9919
subst 9904 9912 9905 9920 9932
subst 9904 9905 9264 9911 9933
* 132 937
* 369 1096
= 9936 937
refl 9935
law 9938
subst 9937 937 5111 5156 9939
* 9280 1
* 369 1098
= 9941 9942
spec 9928 369 9929
spec 9943 1 9944
subst 9901 9935 9902 9940 9945
subst 9901 9902 9264 9934 9946
refl 9890
law 9948
subst 9900 9889 9264 9947 9949
subst 9893 9894 9389 9899 9950
* 9385 1
+ 9941 1098
= 9952 9953
* 9543 1
* 9317 1
+ 9956 59
= 9955 9957
all 9958
spec 80 2400 1290
spec 9959 369 9960
spec 9954 1 9961
subst 9888 9890 9389 9951 9962
refl 9885
law 9964
subst 9887 9879 9389 9963 9965
+ 1 9882
= 9883 9967
spec 56 1 1290
refl 9880
law 9970
subst 9968 55 1 9969 9971
subst 9884 9885 9390 9966 9972
* 9386 1
+ 55 9952
= 9974 9975
spec 9592 9382 9593
spec 9976 1 9977
subst 9878 9880 9390 9973 9978
= 9256 64
subst 9980 7465 9383 9628 9259
subst 9875 9876 9390 9979 9981
refl 9872
law 9983
subst 9874 8081 9390 9982 9984
+ 1 9256
= 9262 9986
= 9253 1
= 9253 2564
= 9252 1
= 9252 70
refl 9246
law 9992
subst 9991 7465 9383 9628 9993
subst 9990 9416 9275 9462 9994
refl 9247
law 9996
subst 9989 9246 9275 9995 9997
subst 9988 9303 9268 9339 9998
+ 9247 8081
refl 10000
law 10001
subst 9987 9247 9268 9999 10002
subst 9263 9872 9643 9985 10003
subst 9263 9643 9271 9871 10004
subst 9263 9271 9240 9642 10005
subst 9255 8081 17 9261 10006
subst 9245 9247 517 9251 10007
mp 9241 9242 10008
intro 10009
mp 9238 1290 10010
intro 10011
gen 10012
mp 9232 1290 10013
intro 10014
dne 10015
mp 9229 1290 10016
intro 10017
gen 10018
mp 470 9225 10019
intro 10020
dne 10021
mp 484 9219 10022
intro 10023
intro 10024
intro 10025
gen 10026
gen 10027
gen 10028
gen 10029
gen 10030
mp 494 9212 10031
intro 10032
* 671 839
+ 117 10034
= 10035 1
* 5 117
* 1 10037
* 1 2313
* 117 117
* 17 10040
* 1 10041
+ 17 2313
+ 5 10043
+ 10042 10044
+ 10039 10045
+ 10038 10046
+ 64 10047
* 5 839
+ 10049 117
* 10050 566
+ 10051 17
= 1 10052
= 10052 1
+ 10042 10043
+ 10039 10055
+ 10038 10056
+ 64 10057
+ 10058 5
* 5 17
* 17 132
* 5 10061
* 5 2319
* 132 132
* 117 10064
* 5 10065
+ 117 2319
+ 10066 10067
+ 10063 10068
+ 10062 10069
+ 10060 10070
+ 10071 17
= 10072 1
+ 10057 5
+ 64 10074
+ 10070 17
+ 10060 10076
+ 10060 1
= 10077 10078
= 10076 1
+ 10056 5
+ 10038 10081
+ 10069 17
+ 10062 10083
+ 10062 1
= 10084 10085
= 10083 1
+ 10055 5
+ 10039 10088
+ 10068 17
+ 10063 10090
+ 10063 1
= 10091 10092
= 10090 1
+ 10043 5
+ 10042 10095
+ 10067 17
+ 10066 10097
+ 10066 1
= 10098 10099
= 10097 1
+ 5 2313
+ 17 10102
+ 117 25
+ 17 118
= 10104 10105
spec 5129 5 5130
spec 10106 2313 10107
+ 2313 5
+ 17 10109
+ 2319 17
+ 117 10111
= 10112 118
spec 2338 5 2339
refl 10110
law 10115
subst 10113 10109 10102 10114 10116
+ 10067 1
+ 117 2336
= 10118 10119
spec 5146 2313 5147
spec 10120 5 10121
subst 10101 10110 10103 10117 10122
subst 10101 10103 10044 10108 10123
refl 10096
law 10125
subst 10100 10095 10044 10124 10126
+ 10068 1
+ 10066 10118
= 10128 10129
* 369 369
* 132 10131
* 17 10132
+ 10133 5
+ 10134 1
+ 10133 8
= 10135 10136
all 10137
spec 23 10042 1290
spec 10138 10043 10139
spec 10130 5 10140
subst 10094 10096 10045 10127 10141
refl 10089
law 10143
subst 10093 10088 10045 10142 10144
+ 10069 1
+ 10063 10128
= 10146 10147
* 17 2400
+ 10149 5
+ 10150 1
+ 10149 8
= 10151 10152
all 10153
spec 23 10039 1290
spec 10154 10055 10155
spec 10148 5 10156
subst 10087 10089 10046 10145 10157
refl 10082
law 10159
subst 10086 10081 10046 10158 10160
+ 10070 1
+ 10062 10146
= 10162 10163
* 117 369
* 17 10165
+ 10166 5
+ 10167 1
+ 10166 8
= 10168 10169
all 10170
spec 23 10038 1290
spec 10171 10056 10172
spec 10164 5 10173
subst 10080 10082 10047 10161 10174
refl 10075
law 10176
subst 10079 10074 10047 10175 10177
+ 10071 1
+ 10060 10162
= 10179 10180
+ 10109 1
+ 2313 8
= 10182 10183
all 10184
spec 23 64 1290
spec 10185 10057 10186
spec 10181 5 10187
subst 10073 10075 10048 10178 10188
= 10052 42
= 10051 1
+ 10039 17
+ 64 10192
* 10193 2570
+ 10063 117
+ 10060 10195
* 10196 9572
= 10197 1
+ 64 10038
+ 10199 10056
+ 10060 10062
+ 10201 1
+ 10060 10085
= 10202 10203
spec 10185 10038 10186
spec 10204 10056 10205
* 64 2570
* 10192 2570
+ 10207 10208
* 10060 9572
* 10195 9572
+ 10210 10211
= 10212 1
+ 10199 10208
+ 10201 10211
= 10215 10202
= 10211 1
+ 10039 10042
+ 10218 10043
+ 10063 10066
+ 10220 1
+ 10063 10099
= 10221 10222
spec 10154 10042 10155
spec 10223 10043 10224
* 10039 2570
* 17 2570
+ 10226 10227
* 10063 9572
* 117 9572
+ 10229 10230
= 10231 1
+ 10218 10227
+ 10220 10230
= 10234 10221
= 10230 1
+ 9429 2313
+ 2577 2319
= 10238 2337
spec 53 17 1290
refl 10237
law 10241
subst 10239 9429 17 10240 10242
* 117 221
+ 2577 243
= 10244 10245
* 132 8
+ 762 764
= 10247 10248
all 10249
spec 74 17 1290
spec 10250 51 10251
spec 10246 117 10252
subst 10236 10237 10043 10243 10253
refl 10233
law 10255
subst 10235 10227 10043 10254 10256
+ 1 10230
= 10231 10258
= 10229 1
* 10039 51
* 10039 117
+ 10261 10262
* 10063 51
* 10063 132
+ 10264 10265
= 10266 1
+ 10039 10262
+ 10063 10265
= 10269 10092
= 10265 1
* 2313 117
* 1 10272
* 2319 132
* 5 10274
= 10275 59
* 2319 1
* 117 764
= 10277 10278
* 762 1
* 132 59
= 10280 10281
all 10282
spec 86 17 1290
spec 10283 117 10284
spec 10279 117 10285
refl 10273
law 10287
subst 10276 10272 10041 10286 10288
* 10063 1
* 5 10277
= 10290 10291
spec 85 2313 9909
spec 10292 117 10293
subst 10271 10273 10042 10289 10294
refl 10268
law 10296
subst 10270 10262 10042 10295 10297
+ 1 10265
= 10266 10299
spec 53 10039 1290
refl 10263
law 10302
subst 10300 10261 10039 10301 10303
subst 10267 10268 10218 10298 10304
* 10063 221
+ 10264 10290
= 10306 10307
* 10149 8
* 10149 5
* 10149 1
+ 10310 10311
= 10309 10312
all 10313
spec 74 10039 1290
spec 10314 51 10315
spec 10308 117 10316
subst 10260 10263 10218 10305 10317
refl 10228
law 10319
subst 10259 10226 10218 10318 10320
subst 10232 10233 10219 10257 10321
* 10195 1
+ 10290 243
= 10323 10324
* 10150 1
+ 10311 59
= 10326 10327
all 10328
spec 80 10039 1290
spec 10329 17 10330
spec 10325 2570 10331
subst 10217 10228 10219 10322 10332
subst 10217 10219 10056 10225 10333
refl 10214
law 10335
subst 10216 10208 10056 10334 10336
+ 1 10211
= 10212 10338
= 10210 1
* 64 51
* 64 117
+ 10341 10342
* 10060 51
* 10060 132
+ 10344 10345
= 10346 1
+ 64 10342
+ 10060 10345
= 10349 10078
* 10060 1
* 5 70
= 10351 10352
spec 85 5 9909
spec 10353 117 10354
refl 10348
law 10356
subst 10350 10342 10038 10355 10357
+ 1 10345
= 10346 10359
spec 53 64 1290
refl 10343
law 10362
subst 10360 10341 64 10361 10363
subst 10347 10348 10199 10358 10364
* 10060 221
+ 10344 10351
= 10366 10367
* 2313 8
* 2313 5
* 2313 1
+ 10370 10371
= 10369 10372
all 10373
spec 74 64 1290
spec 10374 51 10375
spec 10368 117 10376
subst 10340 10343 10199 10365 10377
refl 10209
law 10379
subst 10339 10207 10199 10378 10380
subst 10213 10214 10200 10337 10381
* 10196 1
+ 10351 10323
= 10383 10384
* 10109 1
+ 10371 59
= 10386 10387
all 10388
spec 80 64 1290
spec 10389 10192 10390
spec 10385 2570 10391
subst 10198 10209 10200 10382 10392
subst 10198 10200 10058 10206 10393
* 10193 288
* 10196 566
= 10396 10383
= 566 1
spec 2574 51 2575
= 1 9600
= 9600 1
= 9604 198
refl 2620
law 10403
subst 10402 2619 117 3933 10404
addS 117 0
law 10406
subst 10401 2620 288 10405 10407
refl 2614
law 10409
subst 10400 2614 288 10408 10410
subst 10398 2614 2570 10399 10411
refl 10395
law 10413
subst 10397 288 2570 10412 10414
* 1 566
= 10051 10416
= 10050 1
+ 64 10039
+ 10419 17
+ 10060 10063
+ 10421 1
+ 10060 10092
= 10422 10423
spec 10185 10039 10186
spec 10424 17 10425
= 10050 2610
= 10049 1
* 1 10102
* 5 25
+ 10060 59
= 10430 10431
spec 73 5 9480
spec 10432 2313 10433
= 10049 59
= 839 1
= 839 42
refl 450
law 10438
subst 10437 353 2313 2377 10439
subst 10436 10109 10102 10114 10440
refl 453
law 10442
subst 10435 450 10102 10441 10443
subst 10428 10429 10419 10434 10444
refl 454
law 10446
subst 10427 453 10419 10445 10447
subst 10418 10420 10193 10426 10448
refl 455
law 10450
subst 10417 454 10193 10449 10451
subst 10191 10395 10194 10415 10452
subst 10191 10194 10058 10394 10453
refl 456
law 10455
subst 10190 455 10058 10454 10456
subst 10054 10059 10048 10189 10457
subst 10053 456 10048 10458 10456
+ 10042 10102
+ 10039 10460
+ 10038 10461
+ 64 10462
+ 17 10463
+ 17 2319
+ 10066 10465
+ 10063 10466
+ 10062 10467
+ 10060 10468
+ 117 10469
= 10470 1
+ 17 10462
+ 64 10472
+ 117 10468
+ 10060 10474
= 10475 10078
= 10474 1
+ 17 10461
+ 10038 10478
+ 117 10467
+ 10062 10480
= 10481 10085
= 10480 1
+ 17 10460
+ 10039 10484
+ 117 10466
+ 10063 10486
= 10487 10092
= 10486 1
+ 10042 10103
+ 117 10465
+ 10066 10491
= 10492 10099
refl 10490
law 10494
subst 10493 10103 10044 10108 10495
+ 117 10099
+ 10066 118
= 10497 10498
spec 5129 10042 5130
spec 10499 10102 10500
subst 10489 10490 10045 10496 10501
refl 10485
law 10503
subst 10488 10484 10045 10502 10504
+ 117 10092
+ 10063 118
= 10506 10507
spec 5129 10039 5130
spec 10508 10460 10509
subst 10483 10485 10046 10505 10510
refl 10479
law 10512
subst 10482 10478 10046 10511 10513
+ 117 10085
+ 10062 118
= 10515 10516
spec 5129 10038 5130
spec 10517 10461 10518
subst 10477 10479 10047 10514 10519
refl 10473
law 10521
subst 10476 10472 10047 10520 10522
+ 117 10078
+ 10060 118
= 10524 10525
spec 5129 64 5130
spec 10526 10462 10527
subst 10471 10473 10048 10523 10528
= 10035 118
= 10034 1
+ 1 5038
+ 51 10532
* 10533 10102
* 5 132
+ 5 10535
+ 51 10536
* 10537 10465
= 10538 1
+ 10038 10218
+ 64 10540
+ 10102 10541
+ 10062 10220
+ 10060 10543
+ 10465 10544
= 10545 1
+ 10042 2313
+ 10039 10547
+ 10038 10548
+ 64 10549
+ 5 10550
+ 10066 2319
+ 10063 10552
+ 10062 10553
+ 10060 10554
+ 17 10555
= 10556 1
+ 5 10549
+ 64 10558
+ 17 10554
+ 10060 10560
= 10561 10078
= 10560 1
+ 5 10548
+ 10038 10564
+ 17 10553
+ 10062 10566
= 10567 10085
= 10566 1
+ 5 10547
+ 10039 10570
+ 17 10552
+ 10063 10572
= 10573 10092
+ 17 10099
+ 10066 25
= 10575 10576
spec 9674 10042 9675
spec 10577 2313 10578
refl 10571
law 10580
subst 10574 10570 10460 10579 10581
+ 17 10092
+ 10063 25
= 10583 10584
spec 9674 10039 9675
spec 10585 10547 10586
subst 10569 10571 10461 10582 10587
refl 10565
law 10589
subst 10568 10564 10461 10588 10590
+ 17 10085
+ 10062 25
= 10592 10593
spec 9674 10038 9675
spec 10594 10548 10595
subst 10563 10565 10462 10591 10596
refl 10559
law 10598
subst 10562 10558 10462 10597 10599
+ 17 10078
+ 10060 25
= 10601 10602
spec 9674 64 9675
spec 10603 10549 10604
subst 10557 10559 10463 10600 10605
+ 2313 10541
+ 5 10607
+ 2319 10544
+ 17 10609
= 10610 25
= 10609 1
+ 2313 10540
+ 64 10613
+ 2319 10543
+ 10060 10615
= 10616 10078
= 10615 1
+ 2313 10218
+ 10038 10619
+ 2319 10220
+ 10062 10621
= 10622 10085
= 10621 1
+ 2313 10042
+ 10039 10625
+ 2319 10066
+ 10063 10627
= 10628 10092
spec 2338 10042 2339
refl 10626
law 10631
subst 10629 10625 10547 10630 10632
+ 2319 10092
+ 10063 2336
= 10634 10635
spec 2405 10039 2406
spec 10636 10042 10637
subst 10624 10626 10548 10633 10638
refl 10620
law 10640
subst 10623 10619 10548 10639 10641
+ 2319 10085
+ 10062 2336
= 10643 10644
spec 2405 10038 2406
spec 10645 10218 10646
subst 10618 10620 10549 10642 10647
refl 10614
law 10649
subst 10617 10613 10549 10648 10650
+ 2319 10078
+ 10060 2336
= 10652 10653
spec 2405 64 2406
spec 10654 10540 10655
subst 10612 10614 10550 10651 10656
refl 10608
law 10658
subst 10611 10607 10550 10657 10659
+ 10465 1
+ 17 2336
= 10661 10662
spec 9335 2313 9336
spec 10663 10541 10664
subst 10546 10608 10551 10660 10665
subst 10546 10551 10463 10606 10666
* 51 10102
* 10532 10102
+ 10668 10669
* 51 10465
* 10536 10465
+ 10671 10672
= 10673 1
+ 10102 10669
+ 10465 10672
= 10676 10661
= 10672 1
+ 10038 10042
+ 10419 10679
+ 10062 10066
+ 10421 10681
= 10682 1
+ 10039 10679
+ 64 10684
+ 10063 10681
+ 10060 10686
= 10687 10078
+ 10063 10085
+ 10062 10092
= 10689 10690
+ 10149 1
+ 5 10692
= 10152 10693
all 10694
spec 34 10039 1290
spec 10695 10038 10696
spec 10691 10042 10697
refl 10685
law 10699
subst 10688 10684 10540 10698 10700
spec 10424 10679 10425
subst 10683 10685 10541 10701 10702
* 5038 10102
+ 10429 10704
* 5 10465
* 10535 10465
+ 10706 10707
= 10708 1
+ 10419 10704
+ 10421 10707
= 10711 10422
= 10707 1
* 5038 5
* 5038 2313
+ 10714 10715
* 10535 17
* 10535 2319
+ 10717 10718
= 10719 1
+ 10038 10715
+ 10062 10718
= 10722 10085
= 10718 1
* 117 2313
* 1 10725
* 132 2319
* 5 10727
= 10728 59
= 10727 1
* 353 117
* 838 132
= 10732 2374
refl 10731
law 10734
subst 10733 353 2313 2377 10735
= 1 10732
* 838 1
* 132 243
= 10738 10739
all 9924
spec 86 117 1290
spec 10741 17 10742
spec 10740 117 10743
subst 10737 10731 10725 10744 10735
subst 10730 10731 10272 10736 10745
subst 10730 10272 10041 10286 10746
refl 10726
law 10748
subst 10729 10725 10041 10747 10749
* 10535 1
* 5 764
= 10751 10752
spec 85 117 9909
spec 10753 2313 10754
subst 10724 10726 10042 10750 10755
refl 10721
law 10757
subst 10723 10715 10042 10756 10758
+ 1 10718
= 10719 10760
= 10717 1
* 1 153
* 5 151
= 10764 59
spec 2375 5 2376
refl 10763
law 10767
subst 10765 153 10037 10766 10768
spec 10753 5 10754
subst 10762 10763 10038 10769 10770
refl 10716
law 10772
subst 10761 10714 10038 10771 10773
subst 10720 10721 10679 10759 10774
* 10535 25
+ 10717 10751
= 10776 10777
* 17 369
* 10779 8
* 10779 5
* 10779 1
+ 10781 10782
= 10780 10783
all 10784
spec 74 5038 1290
spec 10785 5 10786
spec 10778 2313 10787
subst 10713 10716 10679 10775 10788
refl 10710
law 10790
subst 10712 10704 10679 10789 10791
+ 1 10707
= 10708 10793
refl 10705
law 10795
subst 10794 10429 10419 10434 10796
subst 10709 10710 10680 10792 10797
* 10536 1
+ 59 10751
= 10799 10800
spec 79 5038 9506
spec 10801 10102 10802
subst 10678 10705 10680 10798 10803
subst 10678 10680 10541 10703 10804
refl 10675
law 10806
subst 10677 10669 10541 10805 10807
+ 1 10672
= 10673 10809
= 10671 1
* 51 2313
+ 9881 10812
* 51 2319
+ 8977 10814
= 10815 1
+ 5 10812
+ 17 10814
= 10818 25
spec 56 2313 1290
refl 10817
law 10821
subst 10819 10812 2313 10820 10822
+ 1 10814
= 10815 10824
spec 56 5 1290
refl 10813
law 10827
subst 10825 9881 5 10826 10828
subst 10816 10817 10102 10823 10829
* 51 25
+ 8977 55
= 10831 10832
* 51 8
+ 9881 55
= 10834 10835
all 10836
spec 74 51 1290
spec 10837 5 10838
spec 10833 2313 10839
subst 10811 10813 10102 10830 10840
refl 10670
law 10842
subst 10810 10668 10102 10841 10843
subst 10674 10675 10542 10808 10844
* 10537 1
+ 55 10799
= 10846 10847
spec 9592 10532 9593
spec 10848 10102 10849
subst 10539 10670 10542 10845 10850
subst 10539 10542 10463 10667 10851
* 10533 450
* 10537 839
= 10854 10846
refl 10853
law 10856
subst 10855 450 10102 10441 10857
* 1 839
= 10034 10859
= 671 1
+ 10532 51
+ 10536 51
= 10863 1
+ 51 5038
+ 1 10865
spec 2327 5038 2329
+ 5038 51
+ 1 10868
+ 10535 51
+ 5 10870
= 10871 8
+ 10535 1
+ 1 10535
= 10873 10874
spec 15 5038 1290
spec 10875 51 10876
refl 10869
law 10878
subst 10872 10868 10865 10877 10879
+ 10536 1
+ 5 10873
= 10881 10882
spec 22 5038 2347
spec 10883 51 10884
subst 10864 10869 10866 10880 10885
subst 10864 10866 10533 10867 10886
s 10532
= 1 10863
+ 10532 0
s 10890
+ 10536 0
s 10892
= 10893 198
add0 10532
law 10895
refl 10891
law 10897
subst 10894 10890 10532 10896 10898
addS 10532 0
law 10900
subst 10864 10891 10888 10899 10901
refl 10862
law 10903
subst 10889 10862 10888 10902 10904
= 671 198
= 573 1
* 2570 1
* 9572 5
= 10909 1
+ 55 243
+ 9881 762
= 10912 1
+ 1 243
+ 5 762
= 10915 8
refl 10914
law 10917
subst 10916 243 5038 6391 10918
+ 1 762
= 10912 10920
refl 10911
law 10922
subst 10921 55 1 9969 10923
subst 10913 10914 10532 10919 10924
* 9572 1
+ 55 764
= 10926 10927
spec 9592 117 9593
spec 10928 1 10929
subst 10910 10911 10532 10925 10930
= 573 64
refl 293
law 10933
subst 10932 288 2570 10412 10934
subst 10907 10908 10532 10931 10935
refl 449
law 10937
subst 10906 293 10532 10936 10938
subst 10861 10888 10862 10905 10939
subst 10861 10862 10533 10887 10940
refl 451
law 10942
subst 10860 449 10533 10941 10943
subst 10531 10853 10534 10858 10944
subst 10531 10534 10463 10852 10945
refl 452
law 10947
subst 10530 451 10463 10946 10948
subst 10036 10464 10048 10529 10949
subst 10036 10048 456 10459 10950
gen 10951
gen 10952
gen 10953
gen 10954
mp 461 10033 10955
intro 10956
imp 428 8828
all 10958
imp 10959 89
all 10960
imp 10961 89
imp 209 10962
all 10963
spec 10963 1 1290
spec 97 1 1290
mp 97 10965 10966
intro 10967
imp 292 8828
all 10969
imp 10970 89
all 10971
imp 10972 89
imp 384 10973
imp 10963 10974
all 10975
= 7 0
imp 10977 89
all 10978
imp 10979 89
imp 10980 439
all 10981
imp 10982 89
all 10983
imp 10984 89
imp 102 10985
ind 10963
s 5901
* 10988 1
* 308 0
s 10990
= 10989 10991
imp 10992 89
all 10993
imp 10994 89
imp 10980 10995
all 10996
spec 10983 0 1290
spec 186 1 1290
imp 102 191
imp 7398 11000
spec 4572 0 4573
spec 11001 1 11002
mp 10980 11003 1290
mp 102 11004 5330
mp 185 10999 11005
intro 11006
dne 11007
intro 11008
gen 11009
mp 10997 10998 11010
intro 11011
intro 11012
mp 10986 10987 11013
spec 8040 5 8041
mp 107 11015 8043
mp 384 11016 1290
mp 209 1290 11017
* 7496 17
s 11019
= 8838 11020
imp 11021 89
all 11022
imp 11023 89
imp 6210 11024
all 11025
imp 11026 89
all 11027
imp 11028 89
* 389 5
= 11030 9020
imp 11031 89
all 11032
imp 11033 89
imp 11034 89
all 11035
* 519 5
= 11037 9031
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
all 11042
imp 11043 89
imp 806 11044
imp 4716 11045
imp 7494 11046
imp 1070 11047
imp 5892 7540
imp 234 11049
all 11050
* 690 5
s 9056
= 11052 11053
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
all 11058
imp 11059 89
imp 384 11060
imp 7617 11061
imp 11051 11062
imp 1308 11063
all 11064
= 59 695
imp 11066 89
all 11067
imp 11068 89
imp 368 11069
imp 234 11070
all 11071
* 6844 5
* 7693 1
s 11074
= 11073 11075
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
all 11080
imp 11081 89
imp 384 11082
imp 380 11083
imp 11072 11084
imp 1349 11085
all 11086
all 11087
spec 405 117 1290
spec 11088 17 11089
spec 11065 17 11090
spec 11048 5 11091
mp 364 11092 1290
mp 376 11093 1290
mp 1302 11094 4755
mp 1008 11095 1290
* 9152 17
s 11097
= 9180 11098
imp 11099 89
all 11100
imp 11101 89
imp 6225 11102
all 11103
imp 11104 89
all 11105
imp 11106 89
= 7 1819
imp 11108 89
all 11109
imp 11110 89
* 7793 1
* 7824 17
s 11113
= 11112 11114
imp 11115 89
all 11116
imp 11117 89
imp 11111 11118
all 11119
imp 11120 89
all 11121
imp 11122 89
* 132 11098
+ 11124 17
* 9152 11125
s 11126
= 9180 11127
imp 11128 89
all 11129
imp 11130 89
imp 6225 11131
all 11132
* 17 9020
+ 11134 1
spec 11121 11135 1290
* 6844 1
= 11137 5
imp 11138 89
all 11139
imp 11140 89
s 9256
* 8887 11142
* 117 11142
+ 11144 5
* 7496 11145
s 11146
= 1 11127
* 9152 1
s 11149
* 132 11150
+ 11151 1
* 9152 11152
s 11153
* 9154 11150
= 11154 11155
* 7824 1
s 11157
* 5 11158
+ 11159 1
* 7824 11160
s 11161
* 7824 5
s 11163
* 11164 11158
= 11162 11165
all 11166
spec 416 7496 1290
spec 11167 117 11168
spec 11156 5 11169
refl 11147
law 11171
subst 11148 11147 11143 11170 11172
imp 2858 89
* 9154 11098
= 9180 11175
imp 11176 89
all 11177
imp 11178 89
* 7824 369
s 11180
= 11137 11181
imp 11182 89
all 11183
imp 11184 89
* 11181 5
= 11137 11186
imp 11187 89
all 11188
imp 11189 89
imp 11185 11190
= 9104 17
imp 11192 89
all 11193
imp 11194 89
= 9104 69
imp 11196 89
all 11197
imp 11198 89
imp 11195 11199
all 11200
* 198 517
s 11202
spec 254 11203 1290
spec 11201 8887 11204
spec 11191 11142 11205
= 11112 11181
imp 11207 89
all 11208
imp 11209 89
imp 1269 11210
spec 11211 1 1290
spec 214 132 8782
spec 257 1 1290
spec 256 132 11214
mp 6225 11215 1290
mp 6880 11213 11216
mp 11174 11217 1290
mp 847 11212 11218
mp 9184 11206 11219
mp 11179 1290 11220
intro 11221
* 7824 117
s 11223
* 11181 11224
= 11112 11225
imp 11226 89
all 11227
imp 11228 89
subst 1178 1 132 1290 1581
* 1819 695
s 11231
* 11232 1
= 11233 5
imp 11234 89
all 11235
imp 11236 89
* 11142 8887
= 1 11175
* 9154 1
* 1 9154
= 11240 11241
spec 66 8887 1290
spec 11242 11142 11243
refl 11143
law 11245
subst 11239 11143 11238 11244 11246
* 568 524
s 11248
* 11249 1
= 11250 11098
imp 11251 89
all 11252
imp 11253 89
= 11233 11224
imp 11255 89
all 11256
imp 11257 89
* 11224 5
= 11233 11259
imp 11260 89
all 11261
imp 11262 89
imp 11258 11263
* 2213 1553
s 11265
* 11266 1
= 11267 17
imp 11268 89
all 11269
imp 11270 89
= 11267 69
imp 11272 89
all 11273
imp 11274 89
imp 11271 11275
all 11276
* 566 517
s 11278
spec 254 11279 1290
spec 11277 11142 11280
spec 11264 8887 11281
* 11279 17
= 11283 11142
spec 11252 17 1290
mp 11284 11285 1290
intro 11286
mp 11254 11282 11287
subst 11237 11238 11143 11247 11288
subst 11229 132 1 11230 11289
mp 11179 1290 11290
intro 11291
mp 11174 11222 11292
intro 11293
dne 11294
subst 11141 11143 11147 11173 11295
intro 11296
gen 11297
mp 11133 11136 11298
intro 11299
mp 11123 1290 11300
intro 11301
gen 11302
mp 11033 1290 11303
intro 11304
dne 11305
mp 11107 1290 11306
intro 11307
gen 11308
mp 11036 11096 11309
intro 11310
dne 11311
mp 11029 1290 11312
intro 11313
gen 11314
mp 10961 11018 11315
intro 11316
dne 11317
intro 11318
intro 11319
gen 11320
mp 10976 11014 11321
mp 10964 10968 11322
intro 11323
intro 11324
gen 11325
gen 11326
mp 448 10957 11327
intro 11328
s 153
* 17 11330
+ 11331 5
* 117 11332
s 11333
= 11334 1
* 17 17
* 5 11336
* 1 11337
+ 5031 10060
+ 11338 11339
+ 51 11340
s 353
* 11342 11330
= 1 11343
= 11343 1
+ 51 10060
+ 51 5031
* 11346 11347
+ 51 10037
* 2323 11349
= 11350 1
+ 11338 10060
+ 11347 11352
* 5 10041
+ 11354 2313
+ 11349 11355
= 11356 1
+ 5031 11352
+ 51 11358
+ 10037 11355
+ 51 11360
= 11361 221
+ 11354 1
+ 10037 11363
+ 10037 1
+ 11354 11365
= 11364 11366
+ 10061 8
+ 10061 1
+ 5 11369
= 11368 11370
all 11371
spec 34 5031 1290
spec 11372 11338 11373
spec 11367 10060 11374
refl 11359
law 11376
subst 11362 11358 11340 11375 11377
+ 11349 1
+ 51 11365
= 11379 11380
+ 2387 1
= 11382 2326
all 11383
spec 23 51 1290
spec 11384 5031 11385
spec 11381 11352 11386
subst 11357 11359 11341 11378 11387
* 51 11347
* 10060 11347
+ 11389 11390
* 51 11349
* 2313 11349
+ 11392 11393
= 11394 1
+ 11347 11390
+ 11349 11393
= 11397 11379
= 11393 1
+ 10060 11338
= 2371 2314
spec 15 10060 1290
spec 11401 11338 11402
* 10060 5031
+ 10344 11404
* 2313 51
* 2313 10037
+ 11406 11407
= 11408 1
+ 10060 11404
+ 2313 11407
= 11411 2371
= 11407 1
* 1 11336
* 5 11414
* 5 10040
* 17 11416
= 11417 1
* 64 11336
spec 10353 11336 10354
* 59 11336
* 69 10040
* 1 10040
= 11422 11423
= 70 5031
spec 66 5 1290
spec 11425 1 11426
refl 11421
law 11428
subst 11424 59 64 11427 11429
= 1 11422
* 153 1
* 117 59
= 11432 11433
all 11434
spec 86 5 1290
spec 11435 1 11436
spec 84 11336 11437
subst 11431 11421 11415 11438 11429
subst 11418 11421 11419 11430 11439
subst 11418 11419 11338 11420 11440
* 17 5031
* 5 11442
* 117 10037
* 17 11444
= 11445 70
= 11444 1
* 5031 17
* 10037 1
* 5 243
= 11449 11450
spec 85 17 9909
spec 11451 17 11452
* 70 17
* 153 117
= 11455 5038
refl 11454
law 11457
subst 11456 70 5031 5041 11458
= 1 11455
spec 10283 1 10284
spec 11434 17 11461
subst 11460 11454 11442 11462 11458
subst 11447 11454 11448 11459 11463
subst 11447 11448 11414 11453 11464
refl 11443
law 11466
subst 11446 11442 11414 11465 11467
* 17 243
= 10371 11469
spec 11435 17 11436
spec 11470 5031 11471
subst 11413 11443 11415 11468 11472
subst 11413 11415 11338 11441 11473
refl 11410
law 11475
subst 11412 11404 11338 11474 11476
+ 1 11407
= 11408 11478
spec 53 10060 1290
refl 11405
law 11481
subst 11479 10344 10060 11480 11482
subst 11409 11410 11400 11477 11483
* 2313 221
+ 11406 10371
= 11485 11486
* 2319 8
* 2319 5
+ 11489 10277
= 11488 11490
all 11491
spec 74 10060 1290
spec 11492 51 11493
spec 11487 5031 11494
subst 11399 11405 11400 11484 11495
subst 11399 11400 11352 11403 11496
refl 11396
law 11498
subst 11398 11390 11352 11497 11499
+ 1 11393
= 11394 11501
= 11392 1
* 51 51
* 51 5031
+ 11504 11505
* 51 10037
+ 11504 11507
= 11508 1
+ 51 11505
+ 51 11507
= 11511 221
spec 56 5031 1290
refl 11510
law 11514
subst 11512 11505 5031 11513 11515
+ 1 11507
= 11508 11517
spec 56 51 1290
refl 11506
law 11520
subst 11518 11504 51 11519 11521
subst 11509 11510 11347 11516 11522
* 51 221
+ 11504 55
= 11524 11525
spec 10837 51 10838
spec 11526 5031 11527
subst 11503 11506 11347 11523 11528
refl 11391
law 11530
subst 11502 11389 11347 11529 11531
subst 11395 11396 11353 11500 11532
* 2323 1
+ 55 10371
= 11534 11535
spec 9592 10060 9593
spec 11536 11347 11537
subst 11351 11391 11353 11533 11538
subst 11351 11353 11341 11388 11539
* 11346 407
* 2323 11330
= 11542 11534
= 11330 1
+ 5031 51
+ 1 10037
= 11365 11546
spec 15 5031 1290
spec 11547 51 11548
s 5031
+ 10037 51
= 1 11551
= 11551 1
+ 5031 0
s 11554
+ 10037 0
s 11556
= 11557 198
add0 5031
law 11559
refl 11555
law 11561
subst 11558 11554 5031 11560 11562
addS 5031 0
law 11564
subst 11553 11555 11550 11563 11565
refl 11545
law 11567
subst 11552 11545 11550 11566 11568
= 11330 198
refl 407
law 11571
subst 11570 70 5031 5041 11572
subst 11544 11550 11545 11569 11573
subst 11544 11545 11347 11549 11574
refl 11541
law 11576
subst 11543 407 11347 11575 11577
* 1 11330
= 11343 11579
= 11342 1
+ 10060 51
spec 11401 51 11402
s 10060
= 1 2331
= 2331 1
+ 10060 0
s 11587
+ 2313 0
s 11589
= 11590 198
add0 10060
law 11592
refl 11588
law 11594
subst 11591 11587 10060 11593 11595
addS 10060 0
law 11597
subst 11586 11588 11584 11596 11598
refl 11582
law 11600
subst 11585 11582 11584 11599 11601
= 11342 198
spec 5039 5 5040
refl 412
law 11605
subst 11603 69 10060 11604 11606
subst 11581 11584 11582 11602 11607
subst 11581 11582 11346 11583 11608
refl 413
law 11610
subst 11580 412 11346 11609 11611
subst 11345 11541 11348 11578 11612
subst 11345 11348 11341 11540 11613
subst 11344 413 11341 11614 11611
+ 11340 51
+ 10037 2313
+ 11354 11617
+ 11618 51
= 11619 1
+ 51 11339
+ 11338 11621
+ 11354 221
+ 51 11363
= 11623 11624
* 17 10065
+ 11626 8
+ 11626 1
+ 5 11628
= 11627 11629
all 11630
spec 34 11338 1290
spec 11631 51 11632
spec 11625 11339 11633
+ 11339 51
+ 11338 11635
+ 11617 51
+ 11354 11637
= 11638 11363
= 11637 1
+ 5031 11346
+ 10037 221
= 11642 11380
spec 11372 51 11373
spec 11643 10060 11644
+ 5031 11582
+ 10037 2331
= 11647 11365
refl 11646
law 11649
subst 11648 11582 11346 11583 11650
+ 11617 1
+ 10037 2371
= 11652 11653
+ 10061 5
+ 11655 1
= 11656 11368
all 11657
spec 23 5031 1290
spec 11658 10060 11659
spec 11654 51 11660
subst 11640 11646 11641 11651 11661
subst 11640 11641 11621 11645 11662
refl 11636
law 11664
subst 11639 11635 11621 11663 11665
+ 11618 1
+ 11354 11652
= 11667 11668
+ 11626 5
+ 11670 1
= 11671 11627
all 11672
spec 23 11338 1290
spec 11673 11339 11674
spec 11669 51 11675
subst 11620 11636 11622 11666 11676
subst 11620 11622 11341 11634 11677
s 11340
= 1 11619
+ 11340 0
s 11681
+ 11618 0
s 11683
= 11684 198
add0 11340
law 11686
refl 11682
law 11688
subst 11685 11681 11340 11687 11689
addS 11340 0
law 11691
subst 11620 11682 11679 11690 11692
refl 11616
law 11694
subst 11680 11616 11679 11693 11695
= 11334 198
= 11333 1
* 1 10060
+ 11699 5
+ 1 11700
* 17 11701
* 5 2313
+ 11703 17
+ 5 11704
* 117 11705
= 11706 1
* 17 11700
+ 70 11708
* 117 11704
+ 153 11710
= 11711 1
+ 5031 11708
+ 10037 11710
= 11714 11365
= 11710 1
* 17 11699
+ 11717 69
* 117 11703
+ 11719 353
= 11720 1
+ 11338 69
+ 11354 353
= 11723 11363
refl 11722
law 11725
subst 11724 69 10060 11604 11726
+ 1 353
= 11720 11728
= 11719 1
* 17 10060
* 1 11731
* 5 10725
= 11733 59
= 10725 1
* 10060 17
spec 11470 17 11471
* 69 17
= 10731 5038
refl 11738
law 11740
subst 11739 69 10060 11604 11741
= 1 10731
* 353 1
* 117 70
= 11744 11745
spec 10283 5 10284
spec 11746 17 11747
subst 11743 11738 11731 11748 11741
subst 11735 11738 11736 11742 11749
subst 11735 11736 11337 11737 11750
refl 11732
law 11752
subst 11734 11731 11337 11751 11753
* 5031 10060
spec 11451 10060 11452
* 70 10060
* 153 2313
= 11758 10039
refl 11757
law 11760
subst 11759 70 5031 5041 11761
= 1 11758
spec 11434 10060 11461
subst 11763 11757 11717 11764 11761
subst 11730 11757 11755 11762 11765
subst 11730 11755 11732 11756 11766
subst 11730 11732 11338 11754 11767
refl 11718
law 11769
subst 11729 11717 11338 11768 11770
subst 11721 11722 11352 11727 11771
+ 11703 1
* 117 11773
+ 11719 243
= 11774 11775
spec 10250 11699 10251
spec 11776 5 11777
subst 11716 11718 11352 11772 11778
refl 11713
law 11780
subst 11715 11708 11352 11779 11781
+ 1 11710
= 11711 11783
refl 11709
law 11785
subst 11784 70 5031 5041 11786
subst 11712 11713 11358 11782 11787
spec 10250 1 10251
spec 9442 11700 11789
subst 11707 11709 11358 11788 11790
subst 11707 11358 11340 11375 11791
= 11333 243
= 11332 1
+ 11700 1
+ 11704 5
= 11796 1
+ 11699 13
+ 11703 8
+ 5 11773
= 11799 11800
* 17 2319
+ 11802 8
+ 11802 1
+ 5 11804
= 11803 11805
all 11806
spec 34 11699 1290
spec 11807 1 11808
spec 11801 5 11809
+ 11699 8
+ 11703 18
= 11812 11773
refl 11811
law 11814
subst 11813 8 13 6448 11815
+ 11704 1
+ 11703 25
= 11817 11818
+ 11802 5
+ 11820 1
= 11821 11803
all 11822
spec 23 11699 1290
spec 11823 5 11824
spec 11819 1 11825
subst 11797 11811 11798 11816 11826
subst 11797 11798 11701 11810 11827
= 11332 13
= 11331 1
* 5 11347
* 17 11349
= 11832 1
+ 5 11699
spec 4517 11699 5651
* 5 5031
+ 9426 11836
* 17 10037
+ 9429 11838
= 11839 1
+ 5 11836
+ 17 11838
= 11842 25
= 11838 1
* 64 17
spec 10353 17 10354
* 59 17
* 69 117
= 11848 5038
refl 11847
law 11850
subst 11849 59 64 11427 11851
= 1 11848
spec 84 17 11437
subst 11853 11847 11836 11854 11851
subst 11844 11847 11845 11852 11855
subst 11844 11845 11699 11846 11856
refl 11841
law 11858
subst 11843 11836 11699 11857 11859
+ 1 11838
= 11839 11861
refl 11837
law 11863
subst 11862 9426 5 9452 11864
subst 11840 11841 11834 11860 11865
spec 9459 5031 9460
subst 11833 11837 11834 11866 11867
subst 11833 11834 11700 11835 11868
= 11331 70
refl 408
law 11871
subst 11870 407 11347 11575 11872
subst 11830 11831 11700 11869 11873
refl 409
law 11875
subst 11829 408 11700 11874 11876
subst 11794 11795 11701 11828 11877
refl 410
law 11879
subst 11793 409 11701 11878 11880
subst 11698 11702 11340 11792 11881
refl 411
law 11883
subst 11697 410 11340 11882 11884
subst 11335 11679 11616 11696 11885
subst 11335 11616 11341 11678 11886
subst 11335 11341 413 11615 11887
gen 11888
gen 11889
gen 11890
mp 417 11329 11891
intro 11892
* 1218 5
* 11279 1
s 11895
= 11894 11896
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
all 11901
imp 11902 89
= 58 369
imp 11904 89
all 11905
spec 7493 198 1290
mp 225 11907 2161
= 118 132
imp 11909 89
all 11910
imp 11911 89
spec 4564 117 4574
+ 198 5
= 11914 17
spec 426 5 1290
+ 6 17
= 11917 1
+ 51 13
+ 173 5
= 1 11920
= 11920 1
+ 2568 5
= 11923 1
+ 51 18
= 11925 221
refl 2326
law 11927
subst 11926 8 13 6448 11928
+ 2568 1
+ 51 25
= 11930 11931
spec 11384 5 11385
spec 11932 1 11933
subst 11924 2326 11919 11929 11934
= 11920 13
= 173 1
spec 4517 51 5651
= 1 2609
= 2609 1
= 2618 198
refl 2421
law 11942
subst 11941 2420 5 4947 11943
addS 5 0
law 11945
subst 11940 2421 6 11944 11946
refl 2416
law 11948
subst 11939 2416 6 11947 11949
subst 11937 2416 2387 11938 11950
refl 7
law 11952
subst 11936 6 2387 11951 11953
subst 11922 11382 11919 11935 11954
subst 11921 7 11919 11955 11953
+ 221 5
spec 11384 1 11385
spec 11383 5 11958
= 11917 42
refl 11914
law 11961
subst 11960 198 221 2434 11962
subst 11918 11957 11919 11959 11963
subst 11918 11919 7 11956 11964
subst 11918 7 17 1290 11965
mp 11915 11916 11966
intro 11967
mp 428 11913 11968
mp 11912 11969 1290
mp 806 11908 11970
* 1858 5
s 11250
= 11972 11973
imp 11974 89
all 11975
imp 11976 89
imp 11977 89
all 11978
imp 11979 89
* 1218 1
* 1217 1217
* 1217 11982
s 11983
= 11981 11984
imp 11985 89
all 11986
= 221 1217
imp 11988 89
all 11989
imp 11990 89
spec 351 385 1290
= 221 573
imp 11993 89
all 11994
imp 11995 89
imp 234 11996
imp 2742 11997
spec 241 173 1290
spec 11998 369 11999
mp 5846 12000 8998
mp 1308 12001 1290
mp 11991 11992 12002
* 1974 5
s 11233
= 12004 12005
imp 12006 89
all 12007
imp 12008 89
imp 12009 89
all 12010
imp 12011 89
* 566 17
* 566 1857
* 12013 12014
+ 12015 5
* 1858 12016
= 12017 11973
imp 12018 89
all 12019
imp 12020 89
* 288 1217
* 5927 12022
+ 12023 1
spec 12010 12024 1290
* 1218 12024
* 11279 12023
s 12027
= 12026 12028
spec 12019 12023 1290
= 12017 1
* 1218 12023
+ 12032 11981
* 1858 12015
+ 12034 11972
= 12035 1
+ 12032 11984
* 1857 1857
* 1857 12038
s 12039
+ 12034 12040
= 12041 1
* 518 12023
s 12043
+ 12032 12044
* 1522 12015
s 12046
+ 12034 12047
= 12048 1
+ 1218 518
* 12050 12023
s 12051
+ 1858 1522
* 12053 12015
s 12054
* 1 12015
s 12056
= 12055 12057
= 1 11249
= 11249 1
+ 288 173
* 12061 517
s 12062
+ 566 288
* 12064 524
s 12065
= 12066 1
+ 1217 518
s 12068
= 1 12053
+ 1858 1
+ 1857 1
s 12072
= 12071 12073
spec 11 1217 1290
spec 12074 518 12075
refl 12050
law 12077
subst 12070 12050 12069 12076 12078
= 12066 198
* 12064 1
+ 576 293
= 12081 12082
+ 568 5
* 12084 1
+ 8261 59
= 12085 12086
all 12087
spec 80 288 1290
spec 12088 173 12089
spec 12083 517 12090
refl 12063
law 12092
subst 12080 12062 12068 12091 12093
subst 12067 12069 12050 12079 12094
s 4059
= 11249 12096
+ 288 17
s 12098
= 1 12064
addS 288 17
law 12101
refl 12061
law 12103
subst 12100 12061 12099 12102 12104
= 568 198
+ 566 117
= 1 12107
refl 12098
law 12109
subst 12108 12098 132 1290 12110
refl 566
law 12112
subst 12106 132 12098 12111 12113
subst 9599 12099 12061 12105 12114
refl 11279
law 12116
subst 12097 566 12061 12115 12117
subst 12060 12063 12050 12095 12118
subst 12059 11279 12050 12119 12117
refl 12052
law 12121
subst 12058 12050 11279 12120 12122
+ 12032 12043
s 12124
+ 12034 12046
s 12126
= 12127 198
= 1 12054
* 12053 1
* 1858 1
* 1522 1
+ 12131 12132
= 12130 12133
+ 1974 5
* 12135 1
* 1974 1
+ 12137 59
= 12136 12138
all 12139
spec 80 1218 1290
spec 12140 518 12141
spec 12134 12023 12142
refl 12051
law 12144
subst 12129 12051 12124 12143 12145
refl 12125
law 12147
subst 12128 12124 12051 12146 12148
addS 12032 12043
law 12150
subst 12049 12125 12052 12149 12151
subst 12049 12052 12028 12123 12152
+ 12034 198
= 12041 12154
= 1 12046
= 12046 1
* 173 5927
* 517 12022
* 12158 12159
* 524 12014
* 1 12161
= 12162 12039
* 288 12013
= 1 12164
= 12164 1
* 288 5913
* 288 17
* 566 12168
= 12169 576
refl 12167
law 12171
subst 12170 5913 517 1290 12172
+ 11703 10037
+ 10060 12174
+ 5 12175
= 1 12169
= 12169 1
+ 5 10060
* 2570 12179
* 9572 10043
= 12181 1
+ 12179 12174
+ 10043 1
+ 17 2371
= 12184 12185
spec 9335 10060 9336
spec 12186 12174 12187
* 51 12179
* 117 12179
+ 12189 12190
* 51 10043
* 132 10043
+ 12192 12193
= 12194 1
+ 12179 12190
+ 10043 12193
= 12197 12184
= 12193 1
+ 10037 11703
+ 1 10061
= 11369 12201
spec 15 10037 1290
spec 12202 11703 12203
* 117 10060
+ 153 12205
* 132 2313
+ 151 12207
= 12208 1
+ 10037 12205
+ 10061 12207
= 12211 11369
= 12207 1
* 5 353
* 17 838
= 12215 70
refl 12214
law 12217
subst 12216 353 2313 2377 12218
* 10037 17
* 10061 1
* 17 764
= 12221 12222
spec 11435 117 11436
spec 12223 17 12224
* 153 17
* 151 117
= 12227 5038
refl 12226
law 12229
subst 12228 153 10037 10766 12230
= 1 12227
* 151 1
* 132 70
= 12233 12234
spec 10741 5 10742
spec 12235 17 12236
subst 12232 12226 12205 12237 12230
subst 12213 12226 12220 12231 12238
subst 12213 12220 12214 12225 12239
subst 12213 12214 11703 12219 12240
refl 12210
law 12242
subst 12212 12205 11703 12241 12243
+ 1 12207
= 12208 12245
refl 12206
law 12247
subst 12246 153 10037 10766 12248
subst 12209 12210 12200 12244 12249
* 132 25
+ 151 764
= 12251 12252
spec 2601 5 2602
spec 12253 10060 12254
subst 12199 12206 12200 12250 12255
subst 12199 12200 12174 12204 12256
refl 12196
law 12258
subst 12198 12190 12174 12257 12259
+ 1 12193
= 12194 12261
= 12192 1
* 51 10060
+ 9881 12264
+ 8977 10812
= 12266 1
+ 5 12264
+ 17 10812
= 12269 25
spec 56 10060 1290
refl 12268
law 12272
subst 12270 12264 10060 12271 12273
+ 1 10812
= 12266 12275
refl 12265
law 12277
subst 12276 9881 5 10826 12278
subst 12267 12268 12179 12274 12279
spec 10833 10060 10839
subst 12263 12265 12179 12280 12281
refl 12191
law 12283
subst 12262 12189 12179 12282 12284
subst 12195 12196 12183 12260 12285
spec 10928 12179 10929
subst 12182 12191 12183 12286 12287
subst 12182 12183 12176 12188 12288
* 2570 5913
* 9572 12168
= 12291 10926
= 12168 1
* 2568 5
* 2570 17
= 12295 1
+ 9881 69
+ 8977 353
= 12298 1
+ 5 69
+ 17 353
= 12301 25
refl 12300
law 12303
subst 12302 69 10060 11604 12304
= 12298 11728
refl 12297
law 12307
subst 12306 9881 5 10826 12308
subst 12299 12300 12179 12305 12309
= 10908 10911
spec 9592 17 9593
spec 12311 5 12312
subst 12296 12297 12179 12310 12313
= 12168 5031
refl 5913
law 12316
subst 12315 173 2568 2633 12317
subst 12293 12294 12179 12314 12318
refl 12290
law 12320
subst 12292 5913 12179 12319 12321
* 1 12168
= 12169 12323
subst 12324 288 2570 10412 12172
subst 12178 12290 12180 12322 12325
subst 12178 12180 12176 12289 12326
subst 12177 12167 12176 12327 12172
+ 5 10037
* 2568 12329
+ 17 10061
* 2570 12331
= 12332 1
+ 10060 11703
+ 12329 12334
+ 2313 11802
+ 12331 12336
= 12337 1
+ 10037 12334
+ 5 12339
+ 10061 12336
+ 17 12341
= 12342 25
= 12341 1
+ 10060 12200
+ 10061 11802
+ 2313 12346
= 12347 2371
refl 12345
law 12349
subst 12348 12200 12174 12204 12350
+ 10061 2371
+ 2313 11369
= 12352 12353
+ 10165 8
+ 10165 1
+ 5 12356
= 12355 12357
all 12358
spec 34 10037 1290
spec 12359 10060 12360
spec 12354 11703 12361
subst 12344 12345 12175 12351 12362
refl 12340
law 12364
subst 12343 12339 12175 12363 12365
+ 12331 1
+ 17 11369
= 12367 12368
spec 9335 10037 9336
spec 12369 12334 12370
subst 12338 12340 12176 12366 12371
* 51 12329
* 17 12329
+ 12373 12374
* 51 12331
* 117 12331
+ 12376 12377
= 12378 1
+ 12329 12374
+ 12331 12377
= 12381 12367
= 12377 1
+ 69 11838
* 117 10061
+ 353 12385
= 12386 1
+ 10060 11838
+ 2313 12385
= 12389 2371
= 12385 1
* 10060 117
spec 11470 117 11471
* 353 132
= 12394 2374
refl 11848
law 12396
subst 12395 69 10060 11604 12397
= 1 12394
spec 11746 117 11747
subst 12399 11848 11838 12400 12397
subst 12391 11848 12392 12398 12401
subst 12391 12392 11703 12393 12402
refl 12388
law 12404
subst 12390 11838 11703 12403 12405
+ 1 12385
= 12386 12407
refl 12384
law 12409
subst 12408 69 10060 11604 12410
subst 12387 12388 12334 12406 12411
* 117 25
+ 353 243
= 12413 12414
spec 10250 5 10251
spec 12415 10037 12416
subst 12383 12384 12334 12412 12417
refl 12380
law 12419
subst 12382 12374 12334 12418 12420
+ 1 12377
= 12378 12422
= 12376 1
+ 9881 11507
* 51 10061
+ 8977 12426
= 12427 1
+ 5 11507
+ 17 12426
= 12430 25
spec 56 10037 1290
refl 12429
law 12433
subst 12431 11507 10037 12432 12434
+ 1 12426
= 12427 12436
refl 12425
law 12438
subst 12437 9881 5 10826 12439
subst 12428 12429 12329 12435 12440
spec 10833 10037 10839
subst 12424 12425 12329 12441 12442
refl 12375
law 12444
subst 12423 12373 12329 12443 12445
subst 12379 12380 12335 12421 12446
spec 12311 12329 12312
subst 12333 12375 12335 12447 12448
subst 12333 12335 12176 12372 12449
* 2568 5927
* 2570 12013
= 12452 10908
= 12013 1
* 2570 5
* 9572 17
= 12456 1
+ 9881 153
+ 8977 151
= 12459 1
+ 5 153
+ 17 151
= 12462 25
refl 12461
law 12464
subst 12463 153 10037 10766 12465
+ 1 151
= 12459 12467
refl 12458
law 12469
subst 12468 9881 5 10826 12470
subst 12460 12461 12329 12466 12471
spec 10928 5 10929
subst 12457 12458 12329 12472 12473
= 12013 5031
refl 5927
law 12476
subst 12475 288 2570 10412 12477
subst 12454 12455 12329 12474 12478
refl 12451
law 12480
subst 12453 5927 12329 12479 12481
* 1 12013
= 12164 12483
refl 12158
law 12485
subst 12484 173 2568 2633 12486
subst 12166 12451 12330 12482 12487
subst 12166 12330 12176 12450 12488
subst 12166 12176 12167 12328 12489
subst 12166 12167 1217 12173 12490
subst 12165 12158 1217 12491 12486
* 1857 1
= 12493 12039
= 1 12161
= 12161 1
* 517 288
* 12497 1217
* 524 566
* 12499 1857
* 1 1857
= 12500 12501
= 3038 4059
spec 66 517 1290
spec 12503 288 12504
refl 12498
law 12506
subst 12502 12497 1217 12505 12507
= 1 12500
* 12499 1
* 524 576
= 12510 12511
* 1692 1
* 695 59
= 12513 12514
all 12515
spec 86 517 1290
spec 12516 288 12517
spec 12512 1217 12518
subst 12509 12498 12159 12519 12507
subst 12496 12498 11982 12508 12520
refl 12159
law 12522
subst 12495 12159 11982 12521 12523
refl 11983
law 12525
subst 12494 11982 12159 12524 12526
subst 12163 1217 12158 12492 12527
* 12013 1
* 1522 12529
* 12164 3038
= 12530 12531
* 9073 59
* 573 1248
= 12533 12534
all 12535
* 8257 59
* 6828 70
= 12537 12538
all 12539
all 12540
spec 359 173 1290
spec 12541 517 12542
spec 12536 5927 12543
spec 12532 12022 12544
subst 12157 12160 11983 12528 12545
refl 12043
law 12547
subst 12156 12043 11983 12546 12548
refl 12037
law 12550
subst 12155 11983 12043 12549 12551
subst 12042 12045 12028 12153 12552
+ 12034 1
= 12035 12554
refl 12033
law 12556
subst 12555 11981 11984 1290 12557
subst 12036 12037 12028 12553 12558
+ 12015 1
* 1858 12560
+ 12034 12131
= 12561 12562
* 1974 8
+ 12004 12137
= 12564 12565
all 12566
spec 74 1218 1290
spec 12567 12023 12568
spec 12563 1 12569
subst 12031 12033 12028 12559 12570
mp 12029 12030 12571
intro 12572
mp 12021 12025 12573
intro 12574
mp 12012 1290 12575
intro 12576
gen 12577
mp 11987 12003 12578
intro 12579
dne 12580
mp 11980 1290 12581
intro 12582
gen 12583
mp 11906 11971 12584
intro 12585
dne 12586
mp 11903 1290 12587
intro 12588
gen 12589
mp 383 1290 12590
intro 12591
dne 12592
intro 12593
intro 12594
intro 12595
intro 12596
gen 12597
gen 12598
gen 12599
gen 12600
mp 406 11893 12601
intro 12602
* 838 69
= 12604 1
* 117 83
* 117 69
* 132 12607
= 12608 1
* 117 10352
* 151 153
= 1 12611
spec 12235 70 12236
refl 355
law 12614
subst 12612 355 12610 12613 12615
= 12608 764
= 12607 1
* 17 153
= 1 12619
= 12619 1
= 12619 70
refl 10352
law 12623
subst 12622 70 5031 5041 12624
subst 12621 11836 11699 11857 12625
subst 12620 10352 11699 12626 12624
* 17 64
= 12205 1
* 1 69
= 12214 59
refl 12630
law 12632
subst 12631 69 10060 11604 12633
* 5031 5
spec 11451 5 11452
* 70 5
= 12226 5031
refl 12637
law 12639
subst 12638 70 5031 5041 12640
= 1 12226
spec 11434 5 11461
subst 12642 12637 12628 12643 12640
subst 12629 12637 12635 12641 12644
subst 12629 12635 12630 12636 12645
subst 12629 12630 11699 12634 12646
= 12607 243
refl 83
law 12649
subst 12648 59 64 11427 12650
subst 12618 12628 11699 12647 12651
subst 12618 11699 10352 12627 12652
refl 12606
law 12654
subst 12617 83 10352 12653 12655
subst 12609 12610 355 12616 12656
spec 10740 59 10743
subst 12605 12606 355 12657 12658
gen 12659
gen 12660
gen 12661
gen 12662
mp 360 12603 12663
intro 12664
* 17 11336
s 12666
= 5916 12667
imp 12668 89
all 12669
imp 12670 89
s 59
* 6 12672
= 12673 346
spec 12669 12672 1290
s 64
* 198 12676
* 1 1
* 1 12678
s 12679
= 12677 12680
* 6 5
s 12682
* 2170 12683
= 12684 1
+ 12678 12679
+ 12678 12686
+ 12678 12687
+ 1 12688
+ 1 12689
+ 1 12690
+ 51 12691
+ 51 12692
* 198 198
* 198 12694
s 12695
* 6 6
* 6 12697
s 12698
= 1 12699
= 12699 1
+ 12692 51
+ 344 345
+ 344 12703
+ 344 12704
+ 5 12705
+ 5 12706
+ 5 12707
+ 51 12708
+ 12709 51
= 12710 1
+ 12691 51
+ 51 12712
+ 12708 51
+ 51 12714
= 12715 221
= 12714 1
+ 51 12690
+ 1 12718
spec 2327 12690 2329
+ 12690 51
+ 1 12721
+ 12707 51
+ 5 12723
= 12724 8
= 12723 1
+ 51 12689
+ 1 12727
spec 2327 12689 2329
+ 12689 51
+ 1 12730
+ 12706 51
+ 5 12732
= 12733 8
= 12732 1
+ 51 12688
+ 1 12736
spec 2327 12688 2329
+ 12688 51
+ 1 12739
+ 12705 51
+ 5 12741
= 12742 8
= 12741 1
+ 51 12687
+ 12678 12745
+ 344 221
+ 344 1
+ 51 12748
= 12747 12749
+ 11336 8
+ 11336 1
+ 5 12752
= 12751 12753
all 12754
spec 34 12678 1290
spec 12755 51 12756
spec 12750 12687 12757
+ 12687 51
+ 12678 12759
+ 12704 51
+ 344 12761
= 12762 12748
= 12761 1
+ 51 12686
+ 12678 12765
spec 12750 12686 12757
+ 12686 51
+ 12678 12768
+ 12703 51
+ 344 12770
= 12771 12748
= 12770 1
+ 51 12679
+ 12678 12774
spec 12750 12679 12757
+ 12679 51
+ 12678 12777
+ 345 51
+ 344 12779
= 12780 12748
+ 345 1
+ 1 345
= 12782 12783
spec 15 12679 1290
spec 12784 51 12785
refl 12778
law 12787
subst 12781 12777 12774 12786 12788
+ 12703 1
+ 344 12782
= 12790 12791
+ 11336 5
+ 12793 1
= 12794 12751
all 12795
spec 23 12678 1290
spec 12796 12679 12797
spec 12792 51 12798
subst 12773 12778 12775 12789 12799
subst 12773 12775 12765 12776 12800
refl 12769
law 12802
subst 12772 12768 12765 12801 12803
+ 12704 1
+ 344 12790
= 12805 12806
spec 12796 12686 12797
spec 12807 51 12808
subst 12764 12769 12766 12804 12809
subst 12764 12766 12745 12767 12810
refl 12760
law 12812
subst 12763 12759 12745 12811 12813
+ 12705 1
+ 344 12805
= 12815 12816
spec 12796 12687 12797
spec 12817 51 12818
subst 12744 12760 12746 12814 12819
subst 12744 12746 12736 12758 12820
refl 12740
law 12822
subst 12743 12739 12736 12821 12823
+ 12706 1
+ 5 12815
= 12825 12826
spec 22 12688 2347
spec 12827 51 12828
subst 12735 12740 12737 12824 12829
subst 12735 12737 12727 12738 12830
refl 12731
law 12832
subst 12734 12730 12727 12831 12833
+ 12707 1
+ 5 12825
= 12835 12836
spec 22 12689 2347
spec 12837 51 12838
subst 12726 12731 12728 12834 12839
subst 12726 12728 12718 12729 12840
refl 12722
law 12842
subst 12725 12721 12718 12841 12843
+ 12708 1
+ 5 12835
= 12845 12846
spec 22 12690 2347
spec 12847 51 12848
subst 12717 12722 12719 12844 12849
subst 12717 12719 12692 12720 12850
refl 12713
law 12852
subst 12716 12712 12692 12851 12853
+ 12709 1
+ 51 12845
= 12855 12856
spec 11384 12691 11385
spec 12857 51 12858
subst 12711 12713 12693 12854 12859
s 12692
= 1 12710
+ 12692 0
s 12863
+ 12709 0
s 12865
= 12866 198
add0 12692
law 12868
refl 12864
law 12870
subst 12867 12863 12692 12869 12871
addS 12692 0
law 12873
subst 12711 12864 12861 12872 12874
refl 12702
law 12876
subst 12862 12702 12861 12875 12877
= 12699 198
= 12698 1
+ 1 12678
+ 1 12881
+ 51 12882
* 221 12883
+ 5 344
+ 5 12885
+ 51 12886
* 2387 12887
= 12888 1
+ 1 12687
+ 12883 12890
+ 5 12704
+ 12887 12892
= 12893 1
+ 12882 12890
+ 51 12895
+ 12886 12892
+ 51 12897
= 12898 221
= 12897 1
+ 12881 12890
+ 1 12901
+ 12885 12892
+ 5 12903
= 12904 8
= 12903 1
+ 12678 12890
+ 1 12907
+ 344 12892
+ 5 12909
= 12910 8
+ 344 8
+ 5 12748
= 12912 12913
spec 12755 1 12756
spec 12914 12687 12915
refl 12908
law 12917
subst 12911 12907 12689 12916 12918
+ 12885 1
= 12920 12913
spec 22 12678 2347
spec 12921 12890 12922
subst 12906 12908 12690 12919 12923
refl 12902
law 12925
subst 12905 12901 12690 12924 12926
+ 12886 1
+ 5 12920
= 12928 12929
spec 22 12881 2347
spec 12930 12890 12931
subst 12900 12902 12691 12927 12932
refl 12896
law 12934
subst 12899 12895 12691 12933 12935
+ 12887 1
+ 51 12928
= 12937 12938
spec 11384 12882 11385
spec 12939 12890 12940
subst 12894 12896 12692 12936 12941
* 51 12883
* 1 12883
+ 12943 12944
* 51 12887
* 5 12887
+ 12946 12947
= 12948 1
+ 12883 12944
+ 12887 12947
= 12951 12937
= 12947 1
* 1 12882
+ 52 12954
* 5 12886
+ 9426 12956
= 12957 1
+ 1 12954
+ 5 12956
= 12960 8
= 12956 1
* 1 12881
+ 12678 12963
* 5 12885
+ 344 12965
= 12966 12748
* 5 8
+ 344 59
= 12968 12969
spec 73 1 9480
spec 12970 12678 12971
refl 12964
law 12973
subst 12967 12963 12686 12972 12974
spec 12970 12881 12971
subst 12962 12964 12687 12975 12976
refl 12959
law 12978
subst 12961 12954 12687 12977 12979
+ 1 12956
= 12957 12981
refl 12955
law 12983
subst 12982 52 1 9488 12984
subst 12958 12959 12890 12980 12985
spec 9495 12882 9496
subst 12953 12955 12890 12986 12987
refl 12950
law 12989
subst 12952 12944 12890 12988 12990
+ 1 12947
= 12948 12992
= 12946 1
* 51 12882
+ 11504 12995
* 51 12886
+ 11504 12997
= 12998 1
+ 51 12995
+ 51 12997
= 13001 221
= 12997 1
* 51 12881
+ 55 13004
* 51 12885
+ 9881 13006
= 13007 1
+ 1 13004
+ 5 13006
= 13010 8
= 13006 1
* 51 12678
+ 55 13013
* 51 344
+ 9881 13015
= 13016 1
+ 1 13013
+ 5 13015
= 13019 8
spec 56 12678 1290
refl 13018
law 13022
subst 13020 13013 12678 13021 13023
+ 1 13015
= 13016 13025
refl 13014
law 13027
subst 13026 55 1 9969 13028
subst 13017 13018 12881 13024 13029
spec 10837 1 10838
spec 10836 12678 13031
subst 13012 13014 12881 13030 13032
refl 13009
law 13034
subst 13011 13004 12881 13033 13035
+ 1 13006
= 13007 13037
refl 13005
law 13039
subst 13038 55 1 9969 13040
subst 13008 13009 12882 13036 13041
spec 10836 12881 13031
subst 13003 13005 12882 13042 13043
refl 13000
law 13045
subst 13002 12995 12882 13044 13046
+ 1 12997
= 12998 13048
refl 12996
law 13050
subst 13049 11504 51 11519 13051
subst 12999 13000 12883 13047 13052
spec 11526 12882 11527
subst 12994 12996 12883 13053 13054
refl 12945
law 13056
subst 12993 12943 12883 13055 13057
subst 12949 12950 12891 12991 13058
spec 9592 1 9593
spec 9591 12883 13060
subst 12889 12945 12891 13059 13061
subst 12889 12891 12692 12942 13062
* 221 12694
* 2387 12697
= 13065 9589
= 12697 1
* 221 221
* 2387 2387
= 13069 1
+ 221 12881
spec 11383 12881 11958
* 1 221
+ 11524 13073
* 51 2387
* 5 2387
+ 13075 13076
= 13077 1
+ 221 13073
+ 2387 13076
= 13080 11382
= 13076 1
+ 52 12678
+ 9426 344
+ 1 344
= 13084 13085
refl 13083
law 13087
subst 13086 52 1 9488 13088
spec 9495 1 9496
subst 13082 13083 12881 13089 13090
refl 13079
law 13092
subst 13081 13073 12881 13091 13093
+ 1 13076
= 13077 13095
= 13075 1
+ 11504 9881
= 13098 1
+ 51 55
+ 51 9881
= 13101 221
refl 13100
law 13103
subst 13102 55 1 9969 13104
+ 1 9881
= 13098 13106
refl 11525
law 13108
subst 13107 11504 51 11519 13109
subst 13099 13100 221 13105 13110
spec 11526 1 11527
subst 13097 11525 221 13111 13112
refl 13074
law 13114
subst 13096 11524 221 13113 13115
subst 13078 13079 13071 13094 13116
spec 9591 221 13060
subst 13070 13074 13071 13117 13118
subst 13070 13071 12883 13072 13119
* 221 198
* 2387 6
= 13122 9589
refl 13121
law 13124
subst 13123 198 221 2434 13125
* 1 6
= 12697 13127
refl 12694
law 13129
subst 13128 198 221 2434 13130
subst 13067 13121 13068 13126 13131
subst 13067 13068 12883 13120 13132
refl 13064
law 13134
subst 13066 12694 12883 13133 13135
* 1 12697
= 12698 13137
refl 12695
law 13139
subst 13138 198 221 2434 13140
subst 12880 13064 12884 13136 13141
subst 12880 12884 12692 13063 13142
refl 12696
law 13144
subst 12879 12695 12692 13143 13145
subst 12701 12861 12702 12878 13146
subst 12701 12702 12693 12860 13147
subst 12700 12696 12693 13148 13145
+ 51 221
+ 51 12881
* 13150 13151
+ 51 2387
+ 51 12885
* 13153 13154
= 13155 1
+ 1 12890
+ 51 13157
+ 13151 13158
+ 5 12892
+ 51 13160
+ 13154 13161
= 13162 1
+ 12881 13158
+ 51 13164
+ 12885 13161
+ 51 13166
= 13167 221
= 13166 1
+ 12678 13158
+ 1 13170
+ 344 13161
+ 5 13172
= 13173 8
= 13172 1
+ 12678 13157
+ 51 13176
+ 344 13160
+ 51 13178
= 13179 221
= 13178 1
spec 12914 12890 12915
subst 13181 12908 12690 12919 13182
refl 13177
law 13184
subst 13180 13176 12690 13183 13185
spec 12750 13157 12757
subst 13175 13177 12718 13186 13187
refl 13171
law 13189
subst 13174 13170 12718 13188 13190
spec 12921 13158 12922
subst 13169 13171 12719 13191 13192
subst 13169 12719 12692 12720 13193
refl 13165
law 13195
subst 13168 13164 12692 13194 13196
+ 13154 1
+ 51 12920
= 13198 13199
spec 11384 12881 11385
spec 13200 13158 13201
subst 13163 13165 12693 13197 13202
* 51 13151
* 221 13151
+ 13204 13205
* 51 13154
* 2387 13154
+ 13207 13208
= 13209 1
+ 13151 13205
+ 13154 13208
= 13212 13198
= 13208 1
+ 1 12686
+ 13151 13215
+ 5 12703
+ 13154 13217
= 13218 1
+ 12881 13215
+ 51 13220
+ 12885 13217
+ 51 13222
= 13223 221
= 13222 1
+ 12678 13215
+ 1 13226
+ 344 13217
+ 5 13228
= 13229 8
spec 12914 12686 12915
refl 13227
law 13232
subst 13230 13226 12890 13231 13233
spec 12921 13215 12922
subst 13225 13227 13157 13234 13235
refl 13221
law 13237
subst 13224 13220 13157 13236 13238
spec 13200 13215 13201
subst 13219 13221 13158 13239 13240
* 1 13151
+ 13204 13242
* 5 13154
+ 13207 13244
= 13245 1
+ 13151 13242
+ 13154 13244
= 13248 13198
= 13244 1
+ 52 12963
+ 9426 12965
= 13252 1
+ 1 12963
+ 5 12965
= 13255 8
refl 13254
law 13257
subst 13256 12963 12686 12972 13258
+ 1 12965
= 13252 13260
refl 13251
law 13262
subst 13261 52 1 9488 13263
subst 13253 13254 13215 13259 13264
spec 9495 12881 9496
subst 13250 13251 13215 13265 13266
refl 13247
law 13268
subst 13249 13242 13215 13267 13269
+ 1 13244
= 13245 13271
= 13207 1
+ 11504 13004
+ 11504 13006
= 13275 1
+ 51 13004
+ 51 13006
= 13278 221
refl 13277
law 13280
subst 13279 13004 12881 13033 13281
= 13275 13037
refl 13274
law 13284
subst 13283 11504 51 11519 13285
subst 13276 13277 13151 13282 13286
spec 11526 12881 11527
subst 13273 13274 13151 13287 13288
refl 13243
law 13290
subst 13272 13204 13151 13289 13291
subst 13246 13247 13216 13270 13292
spec 9591 13151 13060
subst 13214 13243 13216 13293 13294
subst 13214 13216 13158 13241 13295
refl 13211
law 13297
subst 13213 13205 13158 13296 13298
+ 1 13208
= 13209 13300
refl 13206
law 13302
subst 13301 13204 13151 13289 13303
subst 13210 13211 13159 13299 13304
* 13153 1
+ 55 9589
= 13306 13307
spec 9592 221 9593
spec 13308 13151 13309
subst 13156 13206 13159 13305 13310
subst 13156 13159 12693 13203 13311
* 198 1
s 13313
* 13150 13314
* 13153 12683
= 13316 13306
= 12683 1
+ 12881 51
+ 12885 51
= 13320 1
+ 51 12678
+ 1 13322
spec 2327 12678 2329
+ 12678 51
+ 1 13325
+ 344 51
+ 5 13327
= 13328 8
= 12748 13085
spec 15 12678 1290
spec 13330 51 13331
refl 13326
law 13333
subst 13329 13325 13322 13332 13334
spec 12921 51 12922
subst 13321 13326 13323 13335 13336
subst 13321 13323 13151 13324 13337
s 12881
= 1 13320
+ 12881 0
s 13341
+ 12885 0
s 13343
= 13344 198
add0 12881
law 13346
refl 13342
law 13348
subst 13345 13341 12881 13347 13349
addS 12881 0
law 13351
subst 13321 13342 13339 13350 13352
refl 13319
law 13354
subst 13340 13319 13339 13353 13355
= 12683 198
= 12682 1
* 221 1
* 2387 5
= 13360 1
+ 55 12678
+ 9881 344
= 13363 13085
refl 13362
law 13365
subst 13364 55 1 9969 13366
spec 9591 1 13060
subst 13361 13362 12881 13367 13368
= 12682 64
refl 13313
law 13371
subst 13370 198 221 2434 13372
subst 13358 13359 12881 13369 13373
refl 13314
law 13375
subst 13357 13313 12881 13374 13376
subst 13318 13339 13319 13356 13377
subst 13318 13319 13151 13338 13378
refl 13315
law 13380
subst 13317 13314 13151 13379 13381
* 1 12683
= 12684 13383
s 198
= 2170 1
+ 221 51
+ 2387 51
= 13388 1
+ 51 2413
+ 51 2416
= 13391 221
refl 13390
law 13393
subst 13392 2413 221 2415 13394
spec 11383 51 11958
subst 13389 13390 13150 13395 13396
s 221
= 1 13388
+ 221 0
s 13400
+ 2387 0
s 13402
= 13403 198
add0 221
law 13405
refl 13401
law 13407
subst 13404 13400 221 13406 13408
addS 221 0
law 13410
subst 13389 13401 13398 13409 13411
refl 13387
law 13413
subst 13399 13387 13398 13412 13414
= 2170 198
refl 13385
law 13417
subst 13416 198 221 2434 13418
subst 13386 13398 13387 13415 13419
subst 13386 13387 13150 13397 13420
* 13385 13314
refl 13422
law 13423
subst 13384 13385 13150 13421 13424
subst 12685 13315 13152 13382 13425
subst 12685 13152 12693 13312 13426
subst 12685 12693 12696 13149 13427
subst 12681 198 5 6190 13428
mp 12674 12675 13429
intro 13430
mp 12671 1290 13431
intro 13432
gen 13433
mp 201 6183 13434
intro 13435
dne 13436
intro 13437
gen 13438
mp 352 12665 13439
intro 13440
spec 203 1 1290
mp 197 13442 5472
intro 13443
gen 13444
mp 343 13441 13445
intro 13446
imp 321 89
all 13448
= 8061 17
imp 13450 89
all 13451
imp 13452 89
imp 13453 89
imp 621 13454
imp 13455 89
imp 13456 89
all 13457
imp 13458 89
* 198 5
spec 305 13460 1290
spec 13459 17 13461
imp 629 89
all 13463
imp 13464 89
spec 13463 1 1290
imp 8068 629
* 386 1
+ 13468 5
= 13469 517
imp 13470 89
all 13471
imp 13472 89
imp 13473 89
imp 1334 13474
imp 13475 89
imp 13476 1343
all 13477
= 314 524
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
imp 312 13483
imp 13484 89
= 524 323
imp 13486 89
all 13487
imp 13488 89
imp 13489 89
imp 312 13490
imp 13491 89
imp 13485 13492
all 13493
all 13494
spec 334 117 1290
spec 13495 17 13496
spec 13478 5 13497
spec 13467 1 13498
mp 321 13499 1290
mp 330 13466 13500
intro 13501
mp 13465 1290 13502
intro 13503
gen 13504
mp 13449 13462 13505
intro 13506
dne 13507
gen 13508
gen 13509
gen 13510
mp 341 13447 13511
intro 13512
mp 320 1290 8207
intro 13514
dne 13515
mp 312 1290 13516
mp 318 1290 1290
intro 13518
intro 13519
mp 320 1290 13520
intro 13521
dne 13522
spec 469 1 1290
= 1 8220
subst 13525 314 132 1290 8228
subst 3289 314 323 8229 13526
mp 324 13524 13527
intro 13528
mp 471 1290 13529
intro 13530
gen 13531
mp 317 13523 13532
intro 13533
dne 13534
mp 327 13517 13535
intro 13536
intro 13537
gen 13538
gen 13539
gen 13540
gen 13541
mp 335 13513 13542
intro 13543
= 294 173
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
imp 292 13549
imp 13550 89
imp 13551 89
all 13552
imp 13553 89
imp 304 13554
all 13555
= 6195 0
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
imp 6194 13561
imp 13562 89
imp 13563 89
all 13564
imp 13565 89
ind 304
+ 58 0
= 13568 0
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 225 13573
imp 13574 89
spec 13564 0 1290
mp 225 1290 2161
* 198 0
+ 13578 0
= 13579 0
spec 13570 0 1290
* 6 0
+ 13582 0
= 13583 1
mul0 198
law 13585
add0 13578
law 13587
subst 13584 13578 0 13586 13588
mp 13580 13581 13589
intro 13590
mp 13572 13577 13591
intro 13592
mp 13575 13576 13593
intro 13594
mp 13566 13567 13595
+ 576 5
= 13597 288
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
imp 6210 13602
imp 13603 89
imp 13604 89
all 13605
imp 13606 89
mp 298 1290 1290
intro 13608
intro 13609
mp 300 1290 13610
intro 13611
dne 13612
+ 8261 5
= 13614 566
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
imp 6225 13619
imp 13620 89
imp 13621 89
all 13622
imp 13623 89
= 6 288
imp 13625 89
= 2292 566
imp 13627 89
all 13628
imp 13629 89
+ 576 173
= 13631 288
imp 13632 89
all 13633
imp 13634 89
imp 13635 89
imp 13630 13636
imp 13637 89
spec 13622 6 1290
imp 11937 89
+ 1232 1
= 13641 5
imp 13642 89
all 13643
imp 13644 89
imp 13640 13645
imp 4503 13646
spec 215 6 1290
spec 13647 288 13648
mp 7381 13649 1290
mp 13626 13650 1290
mp 13630 1290 13651
+ 293 6
= 13653 173
spec 13633 1 1290
+ 573 173
= 13656 1
s 294
s 8250
= 13659 198
refl 13658
law 13661
subst 13660 294 17 1290 13662
addS 293 5
law 13664
subst 13657 13658 173 13663 13665
mp 13654 13655 13666
intro 13667
mp 13635 13652 13668
intro 13669
mp 13638 13639 13670
intro 13671
mp 13624 1290 13672
intro 13673
+ 576 0
= 13675 288
imp 13676 89
all 13677
imp 13678 89
imp 13679 89
imp 2742 13680
imp 13681 89
spec 13622 0 1290
mp 2742 1290 2744
* 288 198
+ 13685 0
= 13686 173
spec 13677 198 1290
+ 8675 0
= 13689 1
+ 293 288
= 8519 1
+ 64 1
+ 64 173
= 13693 13694
= 1 173
refl 6
law 13697
subst 13696 6 288 1290 13698
subst 2746 288 6 13699 2759
+ 58 6
refl 13701
law 13702
subst 13695 6 288 13700 13703
subst 13692 13653 173 13666 13704
mulS 288 1
law 13706
add0 13685
law 13708
subst 13690 13685 13691 13707 13709
subst 13690 13691 173 13705 13710
mp 13687 13688 13711
intro 13712
mp 13679 13684 13713
intro 13714
mp 13682 13683 13715
intro 13716
mp 13624 1290 13717
intro 13718
mp 13626 13674 13719
intro 13720
dne 13721
mp 13624 1290 13722
intro 13723
gen 13724
mp 297 13613 13725
intro 13726
dne 13727
intro 13728
mp 300 1290 8409
intro 13730
dne 13731
mp 292 13729 13732
mp 13607 1290 13733
intro 13734
gen 13735
mp 303 1290 13736
intro 13737
dne 13738
intro 13739
gen 13740
mp 13556 13596 13741
gen 13742
mp 306 13544 13743
intro 13744
= 8 288
imp 13746 89
all 13747
imp 13748 89
imp 13749 273
imp 234 13750
all 13751
imp 13752 277
imp 13753 89
imp 13754 89
imp 234 13755
imp 13756 89
imp 13757 89
all 13758
imp 13759 89
imp 285 13760
all 13761
imp 725 273
imp 234 13763
all 13764
imp 13765 205
imp 13766 89
imp 13767 89
imp 234 13768
imp 13769 89
imp 13770 89
all 13771
imp 13772 89
ind 285
= 59 173
imp 13775 89
all 13776
imp 13777 89
imp 725 13778
imp 234 13779
all 13780
imp 107 89
imp 13781 13782
imp 13783 89
imp 13784 89
imp 225 13785
imp 13786 89
spec 13771 198 1290
= 221 0
imp 13789 89
all 13790
imp 13791 89
spec 186 0 1290
spec 5496 1 5497
spec 5495 0 13794
mp 234 13795 1290
mp 725 13796 1290
mp 13792 13793 13797
intro 13798
dne 13799
intro 13800
intro 13801
gen 13802
mp 13781 1290 13803
mp 107 13804 8043
intro 13805
mp 13784 13577 13806
intro 13807
mp 13787 13788 13808
intro 13809
mp 13773 13774 13810
= 8 566
imp 13812 89
all 13813
imp 13814 89
imp 13815 273
imp 234 13816
all 13817
imp 640 89
imp 13818 13819
imp 13820 89
imp 13821 89
imp 234 13822
imp 13823 89
imp 13824 89
all 13825
imp 13826 89
* 5 173
= 221 13828
imp 13829 89
all 13830
imp 13831 89
* 17 288
= 59 13833
imp 13834 89
all 13835
imp 13836 89
imp 13749 13837
imp 234 13838
all 13839
= 118 13828
imp 13841 89
all 13842
imp 13843 89
imp 13844 89
imp 13840 13845
imp 13846 89
imp 13847 89
imp 13832 13848
imp 13849 89
spec 13825 13127 1290
spec 241 1 1290
spec 240 6 13852
mp 234 13853 1290
spec 225 5 1290
mp 5491 13854 13855
mp 13832 1290 13856
imp 13696 89
= 70 153
imp 13859 89
all 13860
imp 13861 89
imp 1155 13862
spec 254 1 1290
spec 253 5 13864
spec 13863 173 13865
imp 368 421
imp 234 13867
spec 13868 1 1290
mp 234 13869 1290
spec 256 17 11214
spec 214 173 8782
mp 13749 13872 1290
mp 13858 13873 1290
mp 292 13871 13874
mp 269 13870 13875
mp 273 13866 13876
mp 13837 1290 13877
intro 13878
= 64 13828
spec 13835 5 1290
= 5031 13833
subst 1178 1 173 1290 1581
* 1 288
= 293 13884
spec 66 173 1290
spec 13885 5 13886
subst 13882 173 1 13883 13887
mp 13880 13881 13888
intro 13889
mp 13837 1290 13890
intro 13891
mp 13858 13879 13892
intro 13893
dne 13894
intro 13895
intro 13896
gen 13897
mp 13840 1290 13898
= 8 13828
imp 13900 89
all 13901
imp 13902 89
spec 1911 1 1912
spec 4659 13127 13904
mp 126 13905 1290
spec 264 1 1290
spec 263 6 13907
mp 5491 13908 13855
mp 13903 13906 13909
mp 13844 13899 13910
intro 13911
mp 13847 13857 13912
intro 13913
mp 13850 13851 13914
intro 13915
intro 13916
mp 126 1290 1290
intro 13918
intro 13919
mp 278 1290 13920
intro 13921
dne 13922
mp 126 13917 13923
intro 13924
mp 276 1290 1290
intro 13926
intro 13927
mp 278 1290 13928
intro 13929
dne 13930
mp 276 13925 13931
intro 13932
mp 279 1290 1290
intro 13934
intro 13935
mp 281 1290 13936
intro 13937
dne 13938
mp 279 13933 13939
intro 13940
mp 281 1290 7347
intro 13942
dne 13943
mp 234 13941 13944
intro 13945
mp 282 13946 1290
mp 13827 1290 13947
intro 13948
gen 13949
mp 284 1290 13950
intro 13951
dne 13952
intro 13953
gen 13954
mp 13762 13811 13955
gen 13956
mp 287 13745 13957
intro 13958
+ 9429 1
= 13960 69
imp 13961 89
all 13962
imp 13963 89
= 25 9429
imp 13965 89
all 13966
imp 13967 89
= 118 2577
imp 13969 89
all 13970
imp 13971 89
+ 2577 1
= 13973 5
imp 13974 89
all 13975
imp 13976 89
imp 13977 126
imp 13972 13978
spec 4660 9426 4661
spec 13979 59 13980
= 5 9426
spec 8785 9426 8786
= 1 9429
refl 9426
law 13985
subst 13984 9426 5 9452 13986
mp 13982 13983 13987
mp 13968 13981 13988
= 13973 153
imp 13990 89
all 13991
imp 13992 89
imp 234 13993
imp 1302 13994
= 152 762
imp 13996 89
all 13997
imp 13998 89
imp 113 13999
imp 4716 14000
all 14001
= 5606 153
imp 14003 89
all 14004
imp 14005 89
imp 113 14006
imp 5884 14007
all 14008
all 14009
spec 162 5 1290
spec 14010 5 14011
spec 14002 51 14012
spec 13995 1 14013
mp 1298 14014 2079
mp 234 14015 1290
mp 13964 13989 14016
intro 14017
gen 14018
gen 14019
mp 265 13959 14020
intro 14021
+ 2609 1
= 14023 2416
imp 14024 89
all 14025
imp 14026 89
= 5144 18
imp 14028 89
all 14029
imp 14030 89
imp 14031 4657
all 14032
spec 171 5 1290
spec 14033 1 14034
spec 169 51 14035
= 174 2416
imp 14037 89
all 14038
imp 14039 89
= 14023 173
imp 14041 89
all 14042
imp 14043 89
+ 2614 1
= 14045 288
imp 14046 89
all 14047
imp 14048 89
= 14045 5
imp 14050 89
all 14051
imp 14052 89
imp 4503 14053
imp 14049 14054
+ 9600 1
= 14056 17
imp 14057 89
all 14058
imp 14059 89
= 14056 5
imp 14061 89
all 14062
imp 14063 89
imp 113 14064
imp 14060 14065
all 14066
spec 130 2416 1290
spec 14067 6 14068
spec 14055 2413 14069
= 2416 6
imp 11940 14053
spec 115 2416 1290
spec 14072 6 14073
subst 13696 6 2387 11951 13698
subst 11940 2387 6 14075 11938
mp 14071 14074 14076
mp 14044 14070 14077
= 7 2416
imp 14079 89
all 14080
imp 14081 89
imp 191 4503
imp 5900 14083
spec 4512 198 4513
spec 14084 2413 14085
mp 178 14086 1290
= 198 2413
imp 2290 191
spec 115 198 1290
spec 14089 2413 14090
subst 2417 2413 221 2415 2432
subst 2290 221 2413 14092 2434
mp 14088 14091 14093
mp 14082 14087 14094
mp 14040 14078 14095
mp 14027 14036 14096
intro 14097
gen 14098
gen 14099
mp 258 14022 14100
intro 14101
= 764 353
imp 14103 89
all 14104
imp 14105 89
* 117 64
= 14107 69
spec 14104 64 1290
* 132 10060
= 14110 1
* 243 5
* 762 17
= 14113 5031
refl 14112
law 14115
subst 14114 243 17 1290 14116
= 1 14113
spec 10741 1 10742
spec 10282 5 14119
subst 14118 14112 14107 14120 14116
subst 14111 14112 69 14117 14121
mp 14108 14109 14122
intro 14123
mp 14106 1290 14124
intro 14125
gen 14126
mp 246 1290 14127
intro 14128
dne 14129
intro 14130
gen 14131
gen 14132
gen 14133
mp 255 14102 14134
intro 14135
+ 11504 1
= 14137 69
imp 14138 89
all 14139
imp 14140 89
= 221 11504
imp 14142 89
all 14143
imp 14144 89
= 14137 5
imp 14146 89
all 14147
imp 14148 89
imp 14149 234
imp 14145 14150
spec 5496 11504 5497
spec 14151 59 14152
= 51 11504
= 51 1
imp 14155 234
spec 115 51 1290
spec 14156 11504 14157
= 1 11504
refl 11504
law 14160
subst 14159 11504 51 11519 14161
mp 14154 14158 14162
mp 14145 14153 14163
= 14137 153
imp 14165 89
all 14166
imp 14167 89
imp 234 14168
imp 498 14169
= 8978 762
imp 14171 89
all 14172
imp 14173 89
imp 113 14174
imp 364 14175
all 14176
spec 8993 5 8994
spec 14177 51 14178
spec 14170 1 14179
mp 230 14180 1290
mp 234 14181 1290
mp 14141 14164 14182
intro 14183
intro 14184
gen 14185
gen 14186
mp 242 14136 14187
intro 14188
gen 5503
mp 226 14189 14190
intro 14191
spec 4512 1 4513
spec 4571 5 14193
spec 7776 1 7777
mp 113 14195 1290
mp 192 14196 1290
mp 191 14194 14197
mp 209 14198 1290
mp 4596 4597 14199
intro 14200
dne 14201
intro 14202
intro 14203
gen 14204
gen 14205
mp 220 14192 14206
intro 14207
mp 197 13442 1290
= 567 117
imp 14210 89
all 14211
imp 14212 89
spec 14211 1 1290
+ 566 5
= 14215 1
= 1 138
refl 140
law 14218
subst 14217 140 17 1290 14219
subst 866 17 140 14220 2772
= 14215 133
+ 51 2610
+ 117 198
+ 132 6
= 1 14225
= 14225 1
+ 117 221
+ 132 2387
= 14229 1
+ 51 118
+ 51 4717
= 14232 221
spec 2574 1 2575
refl 14231
law 14235
subst 14233 118 2610 14234 14236
+ 132 221
+ 51 133
= 14238 14239
spec 9826 51 9827
spec 14240 1 14241
subst 14230 14231 14223 14237 14242
= 14225 133
refl 14224
law 14245
subst 14244 198 221 2434 14246
subst 14227 14228 14223 14243 14247
subst 14226 14224 14223 14248 14246
+ 2570 1
+ 9572 5
= 14251 1
+ 9572 1
= 14253 14239
spec 11384 117 11385
spec 14254 1 14255
subst 14252 14231 14223 14237 14256
= 14215 13
refl 670
law 14259
subst 14258 288 2570 10412 14260
subst 14216 14250 14223 14257 14261
subst 14216 14223 14224 14249 14262
subst 14222 198 5 6190 14263
subst 14216 140 17 14221 14264
mp 4566 14214 14265
intro 14266
mp 14213 1290 14267
intro 14268
gen 14269
mp 201 14209 14270
intro 14271
dne 14272
mp 4569 1290 14273
intro 14274
= 117 118
subst 14276 0 1 4842 4848
subst 4834 25 5 1290 14277
mp 37 1290 14278
intro 14279
dne 14280
mp 4569 1290 14281
intro 14282
mp 197 14275 14283
intro 14284
dne 14285
mp 4569 1290 14286
intro 14287
gen 14288
mp 112 1290 14289
intro 14290
dne 14291
intro 14292
intro 14293
gen 14294
gen 14295
mp 216 14208 14296
intro 14297
imp 191 89
= 8 173
imp 14300 89
all 14301
imp 14302 89
imp 14299 14303
all 14304
imp 211 14305
all 14306
imp 102 89
imp 14308 725
all 14309
ind 211
mp 102 1290 5330
intro 14312
dne 14313
intro 14314
gen 14315
mp 14310 14311 14316
= 25 288
imp 14318 89
all 14319
imp 14320 89
spec 180 1 1290
spec 179 17 14322
imp 13819 368
spec 14324 1 1290
imp 640 5868
spec 180 17 1290
spec 14326 1 14327
mp 126 14328 1290
subst 1897 198 5 6190 14329
mp 4569 1290 14330
intro 14331
mp 277 14325 14332
mp 269 14323 14333
subst 13815 198 5 6190 14334
mp 14321 1290 14335
intro 14336
gen 14337
mp 201 14209 14338
intro 14339
dne 14340
mp 14303 1290 14341
intro 14342
spec 102 6 1290
subst 13749 0 1 4842 14344
mp 14303 1290 14345
intro 14346
mp 197 14343 14347
intro 14348
dne 14349
intro 14350
gen 14351
intro 14352
gen 14353
mp 14307 14317 14354
mp 212 14298 14355
intro 14356
imp 2163 89
= 6 198
imp 14359 89
all 14360
imp 14361 89
imp 14358 14362
imp 203 14363
all 14364
imp 1593 89
imp 2157 89
all 14367
imp 14368 89
imp 14366 14369
ind 203
mp 1593 1290 1596
intro 14372
dne 14373
intro 14374
mp 14370 14371 14375
= 198 198
spec 14360 1 1290
mp 14377 14378 2459
intro 14379
intro 14380
intro 14381
gen 14382
mp 14365 14376 14383
mp 204 14357 14384
intro 14385
mp 191 14194 1290
spec 115 1 1290
spec 114 5 14388
mp 1178 14389 3906
mp 209 14387 14390
mp 4596 4597 14391
intro 14392
intro 14393
gen 14394
gen 14395
mp 195 14386 14396
intro 14397
nz 1
law 14399
+ 5 198
= 14401 2420
= 2438 1612
= 6 0
imp 14403 14404
+ 1 173
= 14406 13
= 173 5
imp 14407 14408
all 14409
spec 46 198 1290
spec 14410 0 14411
spec 14405 5 14412
+ 17 6
= 14414 1
subst 11922 5 2420 4950 1290
+ 17 2387
= 14417 1
+ 17 221
= 14419 11931
spec 9674 51 9675
spec 14420 1 14421
subst 14418 2326 11919 11929 14422
= 14414 25
refl 14401
law 14425
subst 14424 198 221 2434 14426
subst 14415 2325 11919 14423 14427
subst 14415 11919 7 11956 14428
subst 14415 7 2420 14416 14429
mp 14402 14413 14430
mp 2163 14400 14431
mp 89 1290 14432
intro 14433
gen 14434
mp 184 1290 14435
intro 14436
dne 14437
intro 14438
gen 14439
mp 187 14398 14440
intro 14441
spec 5898 1 1290
+ 288 5
= 14444 198
subst 893 5 25 4820 2467
= 14444 1
+ 51 42
s 25
s 140
= 1 14450
= 14450 1
+ 42 51
+ 995 51
= 14454 1
+ 1 2568
spec 2327 17 2329
+ 1 2609
+ 5 2614
= 14459 8
refl 14458
law 14461
subst 14460 2609 2568 2613 14462
= 4598 9672
spec 22 17 2347
spec 14464 51 14465
subst 14455 14458 14456 14463 14466
subst 14455 14456 14448 14457 14467
s 42
= 1 14454
+ 42 0
s 14471
+ 995 0
s 14473
= 14474 198
add0 42
law 14476
refl 14472
law 14478
subst 14475 14471 42 14477 14479
addS 42 0
law 14481
subst 14455 14472 14469 14480 14482
refl 14453
law 14484
subst 14470 14453 14469 14483 14485
= 14450 198
refl 14449
law 14488
subst 14487 25 42 4136 14489
subst 14452 14469 14453 14486 14490
subst 14452 14453 14448 14468 14491
subst 14451 14449 14448 14492 14489
+ 2570 5
= 14494 1
+ 51 140
= 14496 221
refl 11931
law 14498
subst 14497 25 42 4136 14499
= 14250 14231
spec 11384 17 11385
spec 14501 1 14502
subst 14495 11931 14448 14500 14503
= 14444 13
refl 174
law 14506
subst 14505 173 2568 2633 14507
subst 14447 11930 14448 14504 14508
subst 14447 14448 14449 14493 14509
subst 14445 25 5 14446 14510
mp 175 14443 14511
intro 14512
mp 5900 1290 14513
intro 14514
gen 14515
mp 112 1290 14516
intro 14517
dne 14518
intro 14519
gen 14520
gen 14521
mp 181 14442 14522
intro 14523
spec 135 1 1290
+ 118 5
= 14526 18
= 5144 118
= 4717 117
imp 14528 14529
= 4729 8
= 4728 5
imp 14531 14532
all 14533
spec 40 118 1290
spec 14534 17 14535
spec 14530 5 14536
+ 4717 17
= 14538 1
+ 1 995
+ 138 5
= 1 14541
= 14541 1
+ 933 5
= 14544 1
+ 5 2610
spec 32 117 9690
+ 17 4717
= 14548 25
refl 9672
law 14550
subst 14549 118 2610 14234 14551
+ 17 133
= 4607 14553
spec 9335 117 9336
spec 14554 1 14555
subst 14545 9672 14546 14552 14556
subst 14545 14546 14540 14547 14557
= 14541 13
refl 164
law 14560
subst 14559 140 995 4426 14561
subst 14543 4598 14540 14558 14562
subst 14542 164 14540 14563 14561
+ 2610 5
+ 4477 17
= 14566 1
+ 1 140
+ 5 138
= 14569 8
refl 14568
law 14571
subst 14570 140 995 4426 14572
+ 4477 1
= 14574 5127
spec 22 117 2347
spec 14575 5 14576
subst 14567 14568 14540 14573 14577
= 14538 42
refl 14526
law 14580
subst 14579 118 2610 14234 14581
subst 14539 14565 14540 14578 14582
subst 14539 14540 164 14564 14583
subst 14539 164 18 1290 14584
mp 14527 14537 14585
mp 119 14525 14586
intro 14587
mp 137 1290 14588
intro 14589
gen 14590
mp 167 1290 14591
intro 14592
dne 14593
intro 14594
gen 14595
gen 14596
gen 14597
mp 172 14524 14598
intro 14599
* 369 117
+ 14601 1
= 14602 151
imp 14603 89
all 14604
imp 14605 89
* 517 132
+ 14607 1
= 14608 14601
imp 14609 89
all 14610
imp 14611 89
+ 10037 764
+ 14601 14613
= 14614 151
spec 14610 14613 1290
+ 10061 64
+ 14607 14617
= 14618 5038
= 1 4741
refl 480
law 14621
subst 14620 480 132 1290 14622
subst 3615 132 480 14623 6021
* 4741 5
+ 10061 14625
+ 14607 14626
* 4741 1
= 14627 14628
= 1 4717
refl 118
law 14631
subst 14630 118 17 1290 14632
subst 866 17 118 14633 2772
= 14627 1
+ 10037 10165
+ 5111 14636
+ 64 14637
* 480 118
* 4741 4717
= 1 14640
= 14640 1
* 4484 2610
+ 17 517
* 14644 4477
= 14645 1
+ 64 10037
+ 5111 10165
+ 14647 14648
+ 10060 10061
* 132 517
+ 5117 14651
+ 14650 14652
= 14653 1
+ 10037 14648
+ 64 14655
+ 10061 14652
+ 10060 14657
= 14658 10078
+ 10061 5122
+ 5117 11369
= 14660 14661
spec 12359 5111 12360
spec 14662 10165 14663
refl 14656
law 14665
subst 14659 14655 14637 14664 14666
+ 14650 1
+ 10060 11369
= 14668 14669
spec 10185 10037 10186
spec 14670 14648 14671
subst 14654 14656 14638 14667 14672
* 5 2610
* 369 2610
+ 14674 14675
* 17 4477
* 517 4477
+ 14677 14678
= 14679 1
+ 14647 14675
+ 14650 14678
= 14682 14668
= 14678 1
+ 937 14601
+ 1096 14607
= 14686 1
+ 5111 14601
+ 5117 14607
= 14689 5122
spec 5154 117 5155
refl 14688
law 14692
subst 14690 14601 10165 14691 14693
+ 1 14607
= 14686 14695
refl 14685
law 14697
subst 14696 937 5111 5156 14698
subst 14687 14688 14648 14694 14699
* 517 8
+ 1096 1098
= 14701 14702
spec 6740 1 6741
spec 14703 117 14704
subst 14684 14685 14648 14700 14705
refl 14681
law 14707
subst 14683 14675 14648 14706 14708
+ 1 14678
= 14679 14710
= 14677 1
+ 59 10037
+ 69 10061
= 14714 12201
refl 14713
law 14716
subst 14715 59 64 11427 14717
spec 9443 1 9444
spec 72 117 14719
subst 14712 14713 14647 14718 14720
refl 14676
law 14722
subst 14711 14674 14647 14721 14723
subst 14680 14681 14649 14709 14724
* 14644 1
+ 70 1098
= 14726 14727
* 140 1
+ 243 59
= 14729 14730
all 14731
spec 80 5 1290
spec 14732 369 14733
spec 14728 2610 14734
subst 14646 14676 14649 14725 14735
subst 14646 14649 14638 14673 14736
* 4484 118
* 14644 4717
= 14739 14726
refl 14738
law 14741
subst 14740 118 2610 14234 14742
* 1 4717
= 14640 14744
spec 4206 5 4207
refl 14639
law 14747
subst 14745 480 4484 14746 14748
subst 14642 14738 14643 14743 14749
subst 14642 14643 14638 14737 14750
subst 14641 14639 14638 14751 14748
+ 5111 10037
+ 64 14753
+ 10165 14754
+ 5117 10061
+ 10060 14756
+ 14651 14757
= 14758 1
+ 10165 14753
+ 64 14760
+ 14651 14756
+ 10060 14762
= 14763 10078
= 14762 1
+ 10165 10037
+ 5111 14766
+ 14651 10061
+ 5117 14768
= 14769 5122
+ 14651 1
+ 1 14651
= 14771 14772
spec 15 10165 1290
spec 14773 10037 14774
refl 14767
law 14776
subst 14770 14766 14636 14775 14777
+ 14651 5122
+ 5117 14771
= 14779 14780
* 369 524
+ 14782 8
+ 14782 1
+ 5 14784
= 14783 14785
all 14786
spec 34 10165 1290
spec 14787 5111 14788
spec 14781 10037 14789
subst 14765 14767 14637 14778 14790
refl 14761
law 14792
subst 14764 14760 14637 14791 14793
+ 14651 10078
+ 10060 14771
= 14795 14796
spec 14787 64 14788
spec 14797 14753 14798
subst 14759 14761 14638 14794 14799
* 480 1
+ 10037 14801
+ 10165 14802
+ 14651 14626
= 14804 14771
= 14626 1
+ 64 5111
+ 10037 14807
+ 10060 5117
+ 10061 14809
= 14810 1
+ 10037 5111
+ 64 14812
+ 10061 5117
+ 10060 14814
= 14815 10078
spec 12202 5111 12203
refl 14813
law 14818
subst 14816 14812 14753 14817 14819
+ 10061 10078
= 14821 14669
spec 12359 64 12360
spec 14822 5111 14823
subst 14811 14813 14754 14820 14824
= 14626 11369
= 14625 1
* 4484 1
* 14644 5
= 14829 1
+ 59 937
+ 69 1096
= 14832 1
+ 64 937
+ 10060 1096
= 14835 10078
refl 14834
law 14837
subst 14836 937 5111 5156 14838
= 14832 6709
refl 14831
law 14841
subst 14840 59 64 11427 14842
subst 14833 14834 14807 14839 14843
spec 14728 1 14734
subst 14830 14831 14807 14844 14845
= 14625 64
refl 14801
law 14848
subst 14847 480 4484 14746 14849
subst 14827 14828 14807 14846 14850
refl 14802
law 14852
subst 14826 14801 14807 14851 14853
subst 14806 14808 14754 14825 14854
refl 14803
law 14856
subst 14805 14802 14754 14855 14857
+ 1 14626
= 14627 14859
+ 14601 14802
refl 14861
law 14862
subst 14860 14601 10165 14691 14863
subst 14635 14803 14755 14858 14864
subst 14635 14755 14638 14800 14865
subst 14635 14638 14639 14752 14866
subst 14629 118 17 14634 14867
subst 14619 480 132 14624 14868
mp 14615 14616 14869
intro 14870
mp 14612 1290 14871
intro 14872
gen 14873
mp 121 1290 14874
intro 14875
dne 14876
mp 14606 1290 14877
intro 14878
gen 14879
mp 136 1290 14880
intro 14881
dne 14882
intro 14883
intro 14884
gen 14885
gen 14886
gen 14887
gen 14888
mp 163 14600 14889
intro 14890
+ 369 117
+ 14892 1
= 14893 138
imp 14894 89
all 14895
imp 14896 89
+ 517 132
+ 14898 1
= 14899 14892
imp 14900 89
all 14901
imp 14902 89
+ 14892 8
= 14904 138
spec 14901 8 1290
+ 14898 18
= 14907 2610
= 14907 4742
= 14907 1
+ 5 5076
+ 1 14911
+ 480 118
+ 4741 4717
= 1 14914
= 14914 1
+ 4484 2610
+ 14644 4477
= 14918 1
+ 1 5076
+ 5 14920
spec 32 5076 9690
+ 369 2610
+ 5 14923
+ 517 4477
+ 17 14925
= 14926 25
= 14925 1
+ 1 14892
+ 5 14898
= 14930 8
spec 4206 117 4207
refl 14929
law 14933
subst 14931 14892 5076 14932 14934
+ 524 8
+ 5 4336
= 14936 14937
all 14938
spec 34 369 1290
spec 14939 1 14940
spec 4093 117 14941
subst 14928 14929 14920 14935 14942
refl 14924
law 14944
subst 14927 14923 14920 14943 14945
+ 14644 1
+ 17 4091
= 14947 14948
spec 9335 369 9336
spec 14949 2610 14950
subst 14919 14924 14921 14946 14951
subst 14919 14921 14912 14922 14952
+ 4484 118
+ 14644 4717
= 14955 14947
refl 14954
law 14957
subst 14956 118 2610 14234 14958
+ 1 4717
= 14914 14960
refl 14913
law 14962
subst 14961 480 4484 14746 14963
subst 14916 14954 14917 14959 14964
subst 14916 14917 14912 14953 14965
subst 14915 14913 14912 14966 14963
+ 5076 13
+ 5086 4565
= 14969 1
+ 1 4484
+ 117 14971
+ 5 14644
+ 132 14973
= 14974 1
+ 117 4484
+ 1 14976
+ 132 14644
+ 5 14978
= 14979 8
+ 132 25
= 14981 14553
spec 9826 5 9827
spec 14982 369 14983
refl 14977
law 14985
subst 14980 14976 14911 14984 14986
spec 5128 4484 9834
subst 14975 14977 14912 14987 14988
+ 369 13
+ 117 14990
+ 517 4565
+ 132 14992
= 14993 133
= 14992 1
+ 1 480
+ 5 4741
= 14997 8
refl 14996
law 14999
subst 14998 480 4484 14746 15000
spec 4093 5 14941
subst 14995 14996 14971 15001 15002
refl 14991
law 15004
subst 14994 14990 14971 15003 15005
+ 5086 1
+ 132 4091
= 15007 15008
= 6493 9823
all 15010
spec 23 117 1290
spec 15011 369 15012
spec 15009 13 15013
subst 14970 14991 14972 15006 15014
subst 14970 14972 14912 14989 15015
+ 5076 8
+ 5086 18
= 15018 15007
refl 15017
law 15020
subst 15019 8 13 6448 15021
+ 1 18
= 14907 15023
refl 14904
law 15025
subst 15024 14892 5076 14932 15026
subst 14910 15017 14968 15022 15027
subst 14910 14968 14912 15016 15028
subst 14910 14912 14913 14967 15029
subst 14909 118 17 14634 15030
subst 14908 480 132 14624 15031
mp 14905 14906 15032
intro 15033
mp 14903 1290 15034
intro 15035
gen 15036
mp 121 1290 15037
intro 15038
dne 15039
mp 14897 1290 15040
intro 15041
gen 15042
mp 136 1290 15043
intro 15044
dne 15045
intro 15046
intro 15047
gen 15048
gen 15049
gen 15050
gen 15051
mp 150 14891 15052
intro 15053
= 5126 17
spec 5882 8 1290
+ 369 18
= 15057 1
= 15057 13
= 1 4728
subst 15060 4717 117 1290 6976
refl 117
law 15062
subst 2858 117 4717 15061 15063
+ 1 4477
+ 4728 5
= 1 15066
= 15066 1
+ 4619 5
= 15069 1
+ 5 2564
spec 32 132 9690
+ 17 480
= 15073 25
spec 4081 1 4082
refl 5127
law 15076
subst 15074 133 2564 15075 15077
+ 17 1900
= 4620 15079
spec 9335 132 9336
spec 15080 1 15081
subst 15070 5127 15071 15078 15082
subst 15070 15071 15065 15072 15083
= 15066 13
spec 4081 5 4082
refl 5144
law 15087
subst 15085 4717 4477 15086 15088
subst 15068 14574 15065 15084 15089
subst 15067 5144 15065 15090 15088
+ 132 13
+ 369 4565
= 15093 1
+ 5 4728
= 15095 8
refl 14960
law 15097
subst 15096 4717 4477 15086 15098
spec 4094 1 4095
spec 9825 5 15100
subst 15094 14960 15065 15099 15101
= 15057 1900
refl 5126
law 15104
subst 15103 8 13 6448 15105
subst 15058 15092 15065 15102 15106
subst 15058 15065 5144 15091 15107
subst 15059 4717 117 15064 15108
subst 15058 118 17 14634 15109
mp 15055 15056 15110
intro 15111
mp 5884 1290 15112
intro 15113
gen 15114
mp 121 1290 15115
intro 15116
dne 15117
mp 4657 1290 15118
intro 15119
gen 15120
mp 121 1290 15121
intro 15122
dne 15123
intro 15124
intro 15125
gen 15126
gen 15127
gen 15128
mp 131 15054 15129
intro 15130
= 2420 1
spec 111 0 1290
= 2617 1
subst 15134 5 1 1290 4947
mp 15132 15133 15135
intro 15136
intro 15137
gen 15138
gen 15139
mp 116 15131 15140
intro 15141
= 2413 198
spec 105 51 1290
subst 1175 198 221 2434 2459
subst 2418 221 198 15145 2415
mp 15143 15144 15146
intro 15147
gen 15148
mp 108 15142 15149
intro 15150
spec 100 1 1290
mp 3 15152 5713
intro 15153
gen 15154
mp 103 15151 15155
intro 15156
= 1612 1
spec 95 0 1290
mp 15158 15159 2424
intro 15160
gen 15161
mp 98 15157 15162
intro 15163
* 1 0
= 15165 0
spec 90 0 1290
mul0 1
law 15168
mp 15166 15167 15169
intro 15170
gen 15171
mp 93 15164 15172
intro 15173
* 69 198
* 5 198
* 17 15176
= 15175 15177
imp 84 15178
all 15179
* 59 0
* 5 15165
= 15181 15182
ind 84
* 69 0
= 15185 1
= 3208 70
= 1 3204
refl 15165
law 15189
subst 15188 15165 0 15169 15190
refl 3204
law 15192
subst 15187 0 15165 15191 15193
= 1 3208
subst 15195 3204 0 3213 15193
subst 2101 3204 15182 15194 15196
mul0 59
law 15198
subst 15186 0 15182 15197 15199
mp 15183 15184 15200
* 353 6
= 15202 1
+ 82 69
* 353 5
+ 15205 353
= 15206 1
+ 83 69
+ 12607 353
= 15209 1
+ 59 5
* 17 15211
+ 69 17
* 117 15213
= 15214 243
* 17 6
= 1 15216
mulS 5 1
law 15218
refl 15176
law 15220
subst 15217 15176 15211 15219 15221
refl 15212
law 15223
subst 15215 15211 15176 15222 15224
= 1 15214
* 117 786
+ 12607 243
= 15227 15228
spec 10250 59 10251
spec 15229 5 15230
subst 15226 15212 15208 15231 15224
subst 15210 15212 15177 15225 15232
= 15206 11728
refl 15204
law 15235
subst 15234 82 83 1290 15236
subst 15207 15208 15177 15233 15237
mulS 69 1
law 15239
subst 15203 15204 15177 15238 15240
intro 15241
gen 15242
mp 15180 15201 15243
gen 15244
gen 15245
mp 87 15174 15246
intro 15247
* 968 5
= 15249 1
* 1 18
* 5 968
= 15252 1
+ 5031 64
+ 10037 10060
= 15255 1
+ 70 64
+ 153 10060
= 15258 1184
spec 66 1 1290
spec 65 5 15260
refl 15257
law 15262
subst 15259 64 59 15261 15263
+ 1 10060
= 15255 15265
spec 65 17 15260
refl 15254
law 15268
subst 15266 5031 70 15267 15269
subst 15256 15257 77 15264 15270
* 5 118
+ 10037 59
= 15272 15273
spec 73 17 9480
spec 15274 5 15275
subst 15253 15254 77 15271 15276
* 968 1
* 1 968
= 15278 15279
spec 66 18 1290
spec 15280 1 15281
subst 15250 15251 77 15277 15282
gen 15283
gen 15284
gen 15285
mp 81 15248 15286
intro 15287
* 17 14401
* 17 198
+ 69 15290
= 15289 15291
imp 72 15292
all 15293
* 5 1612
+ 59 3204
= 15295 15296
ind 72
* 17 2420
= 15299 1
= 69 1
+ 59 0
+ 69 0
= 15303 786
refl 15302
law 15305
subst 15304 0 3204 15196 15306
= 1 15303
add0 59
law 15309
subst 15308 15302 59 15310 15306
subst 15301 15302 15296 15307 15311
= 15299 70
refl 15295
law 15314
subst 15313 1612 1 2424 15315
subst 15300 59 15296 15312 15316
mp 15297 15298 15317
* 117 14414
= 15319 1
* 17 9
s 18
* 117 15322
= 15323 1
+ 68 17
* 117 18
+ 15326 117
= 15327 1
+ 71 17
+ 353 153
+ 15330 117
= 15331 1
+ 70 17
+ 69 15333
+ 153 117
+ 353 15335
= 15336 807
* 117 6
= 1 15338
mulS 17 1
law 15340
refl 15290
law 15342
subst 15339 15290 15333 15341 15343
refl 15334
law 15345
subst 15337 15333 15290 15344 15346
+ 15330 1
+ 353 1184
= 15348 15349
+ 2307 1
+ 838 8
= 15351 15352
all 15353
spec 23 69 1290
spec 15354 70 15355
spec 15350 17 15356
subst 15332 15334 15291 15347 15357
= 15327 2610
refl 15325
law 15360
subst 15359 68 71 1290 15361
subst 15328 15329 15291 15358 15362
mulS 17 8
law 15364
subst 15324 15325 15291 15363 15365
= 15319 243
addS 5 1
law 15368
refl 15289
law 15370
subst 15367 14401 9 15369 15371
subst 15320 15321 15291 15366 15372
intro 15373
gen 15374
mp 15294 15318 15375
gen 15376
gen 15377
mp 75 15288 15378
intro 15379
= 15176 13460
imp 65 15381
all 15382
= 15165 48
ind 65
= 3204 1
subst 2794 48 0 2793 2796
subst 15386 0 48 15387 15169
mp 15384 15385 15388
= 15216 1
= 15213 1
+ 64 5
* 6 17
= 1 15393
spec 62 1 1290
spec 61 5 15395
refl 13460
law 15397
subst 15394 13460 15392 15396 15398
= 15213 42
refl 15211
law 15401
subst 15400 59 64 1290 15402
subst 15391 15392 13460 15399 15403
subst 15390 15211 13460 15404 15219
intro 15405
gen 15406
mp 15383 15389 15407
gen 15408
mp 67 15380 15409
intro 15410
* 6 198
+ 15176 198
= 15412 15413
imp 61 15414
all 15415
+ 15165 0
= 13578 15417
ind 61
= 13582 1
= 1 3205
add0 15165
law 15422
refl 15417
law 15424
subst 15421 15417 15165 15423 15425
subst 2101 15165 15417 15426 15191
subst 15420 0 15417 15427 13586
mp 15418 15419 15428
* 173 6
= 15430 1
+ 5913 173
= 15432 1
+ 60 6
+ 69 5
+ 15435 173
= 15436 1
+ 60 5
s 15438
+ 15435 17
s 15440
= 15441 1
+ 15211 1
s 15443
+ 15213 5
s 15445
= 15446 1
+ 15211 198
+ 15213 6
= 15449 2438
refl 15448
law 15451
subst 15450 15211 15176 15222 15452
= 1 15449
addS 15211 1
law 15455
subst 15454 15448 15444 15456 15452
subst 15447 15448 15413 15453 15457
= 15441 198
+ 15435 1
+ 786 5
= 15460 15461
+ 450 1
+ 807 5
= 15463 15464
all 15465
spec 29 59 1290
spec 15466 1 15467
spec 15462 5 15468
refl 15439
law 15470
subst 15459 15438 15443 15469 15471
subst 15442 15444 15413 15458 15472
addS 60 5
law 15474
subst 15437 15439 15413 15473 15475
= 15432 14406
subst 15477 58 60 1290 13703
subst 15433 15434 15413 15476 15478
mulS 6 1
law 15480
subst 15431 13701 15413 15479 15481
intro 15482
gen 15483
mp 15416 15429 15484
gen 15485
mp 63 15411 15486
intro 15487
* 51 198
= 15489 198
imp 56 15490
all 15491
* 51 0
= 15493 0
ind 56
mul0 51
law 15496
mp 15494 15495 15497
* 51 6
= 15499 1
+ 55 51
+ 9881 51
= 15502 1
+ 55 0
s 15504
+ 9881 0
s 15506
= 15507 1
s 55
s 9881
= 15510 198
refl 15509
law 15512
subst 15511 55 1 1290 15513
= 15507 198
add0 55
law 15516
refl 15505
law 15518
subst 15515 15504 55 15517 15519
subst 15508 15509 198 15514 15520
addS 55 0
law 15522
subst 15503 15505 198 15521 15523
mulS 51 1
law 15525
subst 15500 15501 198 15524 15526
intro 15527
gen 15528
mp 15492 15498 15529
mp 57 15488 15530
intro 15531
= 9426 1
+ 15165 1
+ 3204 5
= 15535 1
= 15535 13
refl 15534
law 15538
subst 15537 15165 0 15169 15539
subst 15536 2 1 5713 15540
mulS 1 0
law 15542
subst 15533 15534 1 15541 15543
gen 15544
mp 54 15532 15545
intro 15546
* 0 198
= 15548 0
imp 49 15549
all 15550
* 0 0
= 15552 0
ind 49
mul0 0
law 15555
mp 15553 15554 15556
* 0 6
= 15558 1
+ 48 0
+ 1047 0
= 15561 1
add0 48
law 15563
subst 15562 48 0 1290 15564
mulS 0 1
law 15566
subst 15559 15560 0 15565 15567
intro 15568
gen 15569
mp 15551 15557 15570
mp 50 15547 15571
intro 15572
= 118 25
imp 15574 3240
= 133 8
imp 15576 3306
all 15577
spec 40 17 1290
spec 15578 5 15579
spec 15575 1 15580
= 995 1
spec 14 5 2414
subst 15582 13 8 15583 1290
subst 4827 42 8 15584 4136
mp 36 15581 15585
intro 15586
gen 15587
gen 15588
gen 15589
mp 47 15573 15590
intro 15591
+ 17 198
= 15593 14401
imp 15594 37
imp 38 15595
all 15596
= 2420 1612
imp 15598 109
ind 38
subst 15134 1612 1 2424 1290
subst 854 2420 1 15601 4950
intro 15602
mp 15599 15600 15603
= 14449 9
inj 25 8
law 15606
+ 117 6
= 15608 1
subst 15609 14401 9 15369 1290
= 1 15608
addS 17 1
law 15612
refl 15593
law 15614
subst 15611 15593 14449 15613 15615
subst 14452 15593 9 15610 15616
mp 15605 15607 15617
mp 36 1290 15618
intro 15619
intro 15620
gen 15621
mp 15597 15604 15622
gen 15623
gen 15624
mp 41 15592 15625
intro 15626
+ 117 18
= 15628 1
+ 968 5
= 15630 1
+ 4565 1
= 985 10105
spec 9335 17 9336
spec 15633 1 15634
= 15630 13
refl 19
law 15637
subst 15636 18 4565 4579 15638
subst 15631 15632 31 15635 15639
= 1 15630
+ 968 1
= 15642 10104
spec 5146 5 5147
spec 15643 1 15644
subst 15641 19 20 15645 15638
subst 15629 19 31 15640 15646
gen 15647
gen 15648
gen 15649
mp 35 15627 15650
intro 15651
+ 17 13
+ 140 17
= 1 15654
spec 5146 1 5147
spec 9334 5 15656
refl 26
law 15658
subst 15655 26 15653 15657 15659
= 15628 118
refl 20
law 15662
subst 15661 8 13 6448 15663
subst 15629 15653 26 15660 15664
subst 15631 20 26 15665 15645
gen 15666
gen 15667
gen 15668
mp 30 15652 15669
intro 15670
+ 18 198
+ 17 14401
= 15672 15673
imp 21 15674
all 15675
+ 8 0
+ 5 1612
= 15677 15678
ind 21
+ 18 0
= 15681 1
= 18 25
= 1 2420
refl 1612
law 15685
subst 15684 1612 1 2424 15686
subst 15683 1 1612 15687 4952
add0 8
law 15689
subst 15682 8 15678 15688 15690
mp 15679 15680 15691
+ 968 6
= 15693 1
s 19
s 15630
= 15696 1
s 20
s 15628
= 15699 1
+ 17 9
+ 117 15322
= 15702 118
= 1 14414
subst 15704 14401 9 15369 14426
refl 15701
law 15706
subst 15703 9 14401 15705 15707
= 1 15702
addS 17 8
law 15710
subst 15709 15701 15698 15711 15707
subst 15700 15701 15673 15708 15712
= 15696 198
refl 15695
law 15715
subst 15714 19 20 1290 15716
subst 15697 15698 15673 15713 15717
addS 18 1
law 15719
subst 15694 15695 15673 15718 15720
intro 15721
gen 15722
mp 15676 15692 15723
gen 15724
gen 15725
mp 24 15671 15726
intro 15727
= 14401 11914
imp 14 15729
all 15730
= 1612 2
ind 14
= 1 6483
refl 2
law 15735
subst 15734 2 1 5713 15736
subst 15132 1 2 15737 2424
mp 15732 15733 15738
= 15322 1
s 13
= 1 11917
spec 11 1 1290
spec 10 5 15743
subst 15742 11914 15741 15744 11962
= 15322 198
refl 9
law 15747
subst 15746 8 13 1290 15748
subst 15740 15741 11914 15745 15749
subst 14415 9 11914 15750 15369
intro 15751
gen 15752
mp 15731 15739 15753
gen 15754
mp 16 15728 15755
intro 15756
+ 6 198
s 14401
= 15758 15759
imp 10 15760
all 15761
+ 198 0
= 15763 2419
ind 10
+ 6 0
= 15766 1
subst 14359 1 1612 15687 2459
add0 198
law 15769
subst 15767 198 2419 15768 15770
mp 15764 15765 15771
+ 173 6
= 15773 1
s 7
s 11920
= 15776 1
s 9
s 15322
= 15779 198
refl 15778
law 15781
subst 15780 9 14401 15705 15782
= 15776 198
refl 15775
law 15785
subst 15784 7 9 1290 15786
subst 15777 15778 15759 15783 15787
addS 6 1
law 15789
subst 15774 15775 15759 15788 15790
intro 15791
gen 15792
mp 15762 15772 15793
gen 15794
mp 12 15757 15795
intro 15796
+ 0 198
= 15798 198
imp 3 15799
all 15800
= 1609 0
ind 3
mp 15802 15803 1611
+ 0 6
= 15805 1
s 2
s 6483
= 15808 198
refl 15807
law 15810
subst 15809 2 1 1290 15811
addS 0 1
law 15813
subst 15806 15807 198 15812 15814
intro 15815
gen 15816
mp 15801 15804 15817
mp 4 15797 15818"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ 0) * n2))) + 0)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n3) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n2))) → False)) → False) → (((∀ n8 : Nat, ((n1 = ((n8 * (Nat.succ ((Nat.succ n5) * n2))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n2))) → False)) → False) → (((∀ n8 : Nat, ((n1 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n2))) + n7)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((n0 * n8) = (Nat.succ n5)) → False)) → False) → (n7 = (Nat.succ n6))) → (((((∀ n8 : Nat, (((n0 * n8) = (Nat.succ n5)) → False)) → False) → False) → (n7 = n6)) → False)) → False))))))) → ((((n0 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → ((((n0 * n4) + n5) = n3) → False)) → False) → False)) → False)) → False)) → False))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ 0) * n2))) + 0)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n3)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n2)))) ∧ (∃ n8 : Nat, (n1 = ((n8 * (Nat.succ ((Nat.succ n5) * n2))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n2)))) ∧ (∃ n8 : Nat, (n1 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n2))) + n7)))) → (((∃ n8 : Nat, ((n0 * n8) = (Nat.succ n5))) → (n7 = (Nat.succ n6))) ∧ (((∃ n8 : Nat, ((n0 * n8) = (Nat.succ n5))) → False) → (n7 = n6))))))))) → (((n0 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (((n0 * n4) + n5) = n3)))))))))))))) :=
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
