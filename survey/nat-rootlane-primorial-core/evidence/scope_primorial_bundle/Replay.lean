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
* 83 0
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 4 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
v n5
= 3 101
imp 102 10
all 103
imp 104 10
* 1 26
s 106
= 25 107
imp 108 10
all 109
imp 110 10
* 2 107
+ 112 14
= 33 113
imp 114 10
all 115
imp 116 10
imp 117 10
imp 111 118
imp 119 10
s 1
* 121 26
s 122
= 32 123
imp 124 10
all 125
imp 126 10
* 2 123
+ 128 6
= 33 129
imp 130 10
all 131
imp 132 10
imp 133 10
imp 127 134
imp 135 10
= 85 1
imp 137 10
all 138
imp 139 10
* 6 2
= 141 5
imp 142 10
all 143
imp 144 10
= 2 83
imp 146 10
= 2 1
imp 147 148
imp 145 149
all 150
imp 151 10
imp 140 152
imp 153 10
* 6 24
= 2 155
imp 154 156
imp 154 10
= 2 6
imp 158 159
imp 160 10
imp 157 161
imp 162 10
imp 136 163
imp 120 164
imp 105 165
all 166
all 167
all 168
+ 83 2
= 170 6
imp 171 10
all 172
imp 173 10
imp 169 174
imp 64 175
imp 100 176
all 177
all 178
all 179
all 180
* 24 101
s 182
= 32 183
imp 184 10
all 185
imp 186 10
* 2 183
+ 188 6
= 26 189
imp 190 10
all 191
imp 192 10
imp 193 10
imp 187 194
imp 195 10
* 5 101
s 197
= 3 198
imp 199 10
all 200
imp 201 10
* 2 198
+ 203 0
= 26 204
imp 205 10
all 206
imp 207 10
imp 208 10
imp 202 209
imp 210 10
+ 14 2
= 212 4
imp 213 10
all 214
imp 215 10
= 3 33
imp 217 10
all 218
imp 219 10
* 1 40
s 221
= 25 222
imp 223 10
all 224
imp 225 10
v n9
* 2 222
+ 228 14
= 227 229
imp 230 10
all 231
imp 232 10
imp 233 10
imp 226 234
imp 235 10
* 121 40
s 237
= 32 238
imp 239 10
all 240
imp 241 10
* 2 238
+ 243 6
= 227 244
imp 245 10
all 246
imp 247 10
imp 248 10
imp 242 249
imp 250 10
imp 251 163
imp 236 252
imp 220 253
all 254
all 255
all 256
= 141 0
imp 258 10
all 259
imp 260 10
imp 257 261
imp 216 262
imp 211 263
imp 196 264
all 265
all 266
all 267
all 268
all 269
all 270
= 85 6
imp 272 10
all 273
imp 274 10
= 141 14
imp 276 10
all 277
imp 278 10
imp 147 159
imp 279 280
all 281
imp 282 10
imp 275 283
imp 284 10
* 83 4
s 286
= 85 287
imp 288 10
all 289
imp 290 10
* 2 287
+ 292 83
= 101 293
imp 294 10
all 295
imp 296 10
imp 297 10
imp 291 298
imp 299 10
* 1 4
s 301
= 25 302
imp 303 10
all 304
imp 305 10
* 2 302
+ 307 14
= 101 308
imp 309 10
all 310
imp 311 10
imp 312 10
imp 306 313
imp 314 10
= 3 26
imp 316 10
all 317
imp 318 10
* 1 33
s 320
= 25 321
imp 322 10
all 323
imp 324 10
* 2 321
+ 326 14
= 40 327
imp 328 10
all 329
imp 330 10
imp 331 10
imp 325 332
imp 333 10
* 121 33
s 335
= 32 336
imp 337 10
all 338
imp 339 10
* 2 336
+ 341 6
= 40 342
imp 343 10
all 344
imp 345 10
imp 346 10
imp 340 347
imp 348 10
imp 349 163
imp 334 350
imp 319 351
all 352
all 353
all 354
+ 6 2
= 356 0
imp 357 10
all 358
imp 359 10
imp 279 360
imp 360 279
imp 362 10
imp 361 363
imp 364 10
imp 355 365
imp 315 366
imp 300 367
imp 285 368
all 369
all 370
all 371
all 372
all 373
= 14 83
imp 375 10
* 84 2
+ 377 83
= 0 378
imp 379 10
all 380
imp 381 10
imp 163 159
imp 382 383
imp 376 384
all 385
all 386
all 387
s 84
+ 389 2
= 390 14
imp 391 10
all 392
imp 393 10
imp 285 365
all 395
= 25 6
imp 397 10
all 398
imp 399 10
imp 396 400
imp 174 401
imp 394 402
all 403
all 404
imp 405 10
imp 388 406
imp 407 10
imp 408 10
imp 374 409
imp 410 10
imp 411 10
imp 271 412
imp 413 10
imp 414 10
imp 181 415
imp 416 10
imp 417 10
imp 81 418
imp 419 10"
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
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
s 51
+ 747 1
= 748 313
imp 749 89
all 750
imp 751 89
= 59 591
imp 753 89
all 754
imp 755 89
= 1 51
imp 757 89
= 1 313
imp 758 759
imp 756 760
all 761
imp 762 89
imp 752 763
imp 764 89
* 5 183
= 1 766
imp 765 767
imp 765 89
= 1 5
imp 769 770
imp 771 89
imp 768 772
imp 773 89
imp 774 259
imp 255 775
all 776
all 777
all 778
* 51 127
s 780
= 748 781
imp 782 89
all 783
imp 784 89
* 1 781
+ 786 51
= 142 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 785 792
imp 793 89
= 695 394
imp 795 89
all 796
imp 797 89
* 313 542
s 799
= 184 800
imp 801 89
all 802
imp 803 89
* 1 800
+ 805 17
= 549 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 804 811
imp 812 89
s 313
* 814 542
s 815
= 7 816
imp 817 89
all 818
imp 819 89
* 1 816
+ 821 5
= 549 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 820 827
imp 828 89
imp 829 774
imp 813 830
imp 798 831
all 832
all 833
all 834
imp 835 259
imp 355 836
imp 794 837
all 838
all 839
all 840
all 841
= 70 5
imp 843 89
all 844
imp 845 89
= 268 5
imp 847 89
all 848
imp 849 89
imp 846 850
imp 272 851
all 852
all 853
all 854
imp 774 846
all 856
all 857
all 858
= 7 411
imp 860 89
all 861
imp 862 89
* 1 411
+ 864 5
= 542 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
* 591 394
s 873
= 695 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 127
= 542 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
= 25 142
imp 888 89
all 889
imp 890 89
= 695 549
imp 892 89
all 893
imp 894 89
* 313 720
s 896
= 184 897
imp 898 89
all 899
imp 900 89
v n9
* 1 897
+ 903 17
= 902 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 901 909
imp 910 89
* 814 720
s 912
= 7 913
imp 914 89
all 915
imp 916 89
* 1 913
+ 918 5
= 902 919
imp 920 89
all 921
imp 922 89
imp 923 89
imp 917 924
imp 925 89
imp 926 774
imp 911 927
imp 895 928
all 929
all 930
all 931
imp 932 446
imp 891 933
imp 887 934
imp 872 935
all 936
all 937
all 938
all 939
all 940
all 941
imp 207 123
imp 846 943
all 944
all 945
= 48 5
imp 947 89
all 948
imp 949 89
imp 950 206
all 951
imp 298 119
imp 846 953
all 954
all 955
= 59 51
imp 957 89
all 958
imp 959 89
imp 960 757
all 961
= 748 5
imp 963 89
all 964
imp 965 89
imp 758 770
imp 298 967
all 968
imp 969 89
imp 966 970
imp 971 89
imp 960 89
imp 972 973
all 974
= 748 17
imp 976 89
all 977
imp 978 89
= 1 17
imp 758 980
imp 446 981
all 982
imp 983 89
imp 979 984
imp 985 89
imp 846 119
imp 119 846
imp 988 89
imp 987 989
imp 990 89
imp 972 991
imp 986 992
all 993
all 994
imp 231 89
all 996
imp 997 89
imp 998 206
all 999
imp 298 298
imp 102 1001
all 1002
imp 1003 89
imp 92 1004
imp 1005 89
imp 1006 89
imp 102 1007
imp 1008 89
all 1009
+ 69 1
= 1011 127
imp 1012 89
imp 453 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
imp 259 1021
all 1022
all 1023
= 17 0
= 1 127
imp 1025 1026
+ 268 5
= 1028 142
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 453 1033
imp 1034 89
imp 523 1035
imp 1036 89
imp 1027 1037
imp 1038 89
imp 1015 1039
all 1040
all 1041
all 1042
all 1043
= 5 0
imp 1045 980
+ 70 5
= 1047 127
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
imp 409 1052
imp 1053 89
imp 255 1054
imp 1055 89
imp 1046 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
all 1061
all 1062
imp 446 298
imp 527 1064
all 1065
imp 1066 89
imp 298 1067
imp 1068 89
imp 1069 89
imp 446 1070
imp 1071 89
imp 527 298
imp 446 1073
all 1074
imp 1075 89
imp 446 1076
imp 1077 89
imp 1078 89
imp 298 1079
imp 1080 89
imp 1072 1081
all 1082
all 1083
all 1084
= 268 18
imp 1086 89
all 1087
imp 1088 89
imp 1089 850
imp 272 1090
all 1091
all 1092
all 1093
imp 1089 272
imp 850 1095
all 1096
all 1097
all 1098
+ 17 163
+ 0 268
= 1100 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 846
all 1109
all 1110
* 394 5
+ 142 1112
* 394 1
+ 127 1114
= 1113 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
+ 127 1112
+ 17 1114
= 1123 1124
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
= 1113 1124
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1131 1138
imp 1122 1139
all 1140
all 1141
all 1142
all 1143
* 142 5
+ 127 1145
* 142 1
+ 17 1147
= 1146 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
+ 17 1145
+ 127 1147
= 1156 1157
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1155 1164
all 1165
all 1166
all 1167
= 1147 127
imp 1169 89
all 1170
imp 1171 89
imp 1155 1131
imp 1172 1173
all 1174
all 1175
all 1176
all 1177
imp 846 1108
all 1179
all 1180
imp 398 298
imp 527 1182
all 1183
imp 1184 89
imp 527 1185
imp 1186 89
imp 1187 89
imp 446 1188
imp 1189 89
imp 446 1182
all 1191
imp 1192 89
imp 527 1193
imp 1194 89
imp 1195 89
imp 298 1196
imp 1197 89
imp 1190 1198
imp 1122 1199
all 1200
all 1201
all 1202
all 1203
imp 1025 1045
= 7 142
imp 1206 89
all 1207
imp 1208 89
+ 378 1
= 1210 142
imp 1211 89
imp 1209 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 523 1217
imp 1218 89
imp 1205 1219
imp 1220 89
imp 1015 1221
all 1222
all 1223
all 1224
all 1225
imp 1045 206
imp 255 1018
imp 1228 89
imp 1227 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
all 1234
all 1235
* 142 127
+ 1237 17
= 1238 394
imp 1239 89
imp 798 1240
imp 1241 89
= 7 394
imp 1243 89
all 1244
imp 1245 89
+ 1145 1
= 1247 394
imp 1248 89
imp 1246 1249
imp 1250 89
= 127 5
= 17 1
imp 1253 89
imp 1252 1254
imp 1255 89
imp 1251 1256
imp 1242 1257
all 1258
all 1259
all 1260
all 1261
all 1262
all 1263
imp 1039 1015
imp 1221 1265
imp 523 1266
all 1267
all 1268
all 1269
all 1270
imp 1039 1012
imp 1221 1272
all 1273
all 1274
all 1275
all 1276
+ 142 268
= 1100 1278
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
imp 1058 1285
all 1286
all 1287
all 1288
= 127 0
= 5 17
imp 1290 1291
= 184 142
imp 1293 89
all 1294
imp 1295 89
+ 1147 17
= 1297 127
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
imp 1296 1302
imp 1303 89
imp 389 1304
imp 1305 89
imp 1292 1306
imp 1307 89
imp 398 1073
all 1309
imp 1310 89
imp 446 1311
imp 1312 89
imp 1313 89
imp 527 1314
imp 1315 89
imp 1198 1316
imp 1308 1317
all 1318
all 1319
all 1320
all 1321
imp 1072 89
all 1323
imp 1324 89
imp 405 1325
all 1326
all 1327
all 1328
all 1325
all 1330
* 378 1
= 1332 163
imp 1333 89
all 1334
imp 1335 89
imp 846 1336
all 1337
all 1338
all 1339
imp 1025 89
imp 1336 846
imp 1341 1342
all 1343
all 1344
all 1345
= 268 394
imp 1347 89
all 1348
imp 1349 89
= 268 142
imp 1351 89
all 1352
imp 1353 89
= 59 542
imp 1355 89
all 1356
imp 1357 89
imp 398 527
imp 1358 1359
all 1360
imp 1361 89
imp 1354 1362
imp 1363 89
imp 1364 89
imp 1350 1365
imp 1366 89
* 17 394
= 59 1368
imp 1369 89
all 1370
imp 1371 89
* 17 142
= 59 1373
imp 1374 89
all 1375
imp 1376 89
* 17 127
= 59 1378
imp 1379 89
all 1380
imp 1381 89
imp 1377 1382
imp 1372 1383
imp 1367 1384
all 1385
all 1386
all 1387
all 1388
all 1389
all 988
all 1391
imp 298 757
imp 446 1393
all 1394
= 55 17
imp 1396 89
all 1397
imp 1398 89
imp 298 960
imp 446 1400
all 1401
imp 1402 89
imp 97 1403
imp 1404 89
imp 1405 89
imp 1399 1406
imp 1407 89
imp 1395 1408
all 1409
all 1410
imp 446 757
imp 298 1412
all 1413
= 59 378
imp 1415 89
all 1416
imp 1417 89
imp 1418 446
imp 446 1418
imp 1420 89
imp 1419 1421
imp 1422 89
imp 1414 1423
all 1424
all 1425
all 1426
imp 527 757
imp 298 1428
all 1429
imp 1418 298
imp 298 1418
imp 1432 89
imp 1431 1433
imp 1434 89
imp 1430 1435
all 1436
all 1437
all 1438
= 748 127
imp 1440 89
all 1441
imp 1442 89
imp 758 1026
imp 527 1444
all 1445
imp 1446 89
imp 1443 1447
imp 1448 89
imp 272 89
imp 1450 850
imp 276 1451
imp 1451 276
imp 1453 89
imp 1452 1454
imp 1455 89
imp 1449 1456
all 1457
all 1458
all 1459
imp 446 393
imp 393 446
imp 1462 89
imp 1461 1463
imp 1464 89
= 748 591
imp 1466 89
all 1467
imp 1468 89
= 59 593
imp 1470 89
all 1471
imp 1472 89
= 1 591
imp 758 1474
imp 1473 1475
all 1476
imp 1477 89
imp 1469 1478
imp 1479 89
* 17 313
= 5 1481
imp 1480 1482
imp 1480 89
imp 1484 1291
imp 1485 89
imp 1483 1486
imp 1487 89
= 8 591
imp 1489 89
all 1490
imp 1491 89
imp 298 1492
imp 1492 298
imp 1494 89
imp 1493 1495
imp 1496 89
imp 1488 1497
imp 1465 1498
imp 972 1499
all 1500
all 1501
all 1502
all 1503
* 51 142
s 1505
= 748 1506
imp 1507 89
all 1508
imp 1509 89
* 1 1506
+ 1511 51
= 394 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1510 1517
imp 1518 89
= 695 542
imp 1520 89
all 1521
imp 1522 89
* 313 549
s 1524
= 184 1525
imp 1526 89
all 1527
imp 1528 89
* 1 1525
+ 1530 17
= 720 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 1529 1536
imp 1537 89
* 814 549
s 1539
= 7 1540
imp 1541 89
all 1542
imp 1543 89
* 1 1540
+ 1545 5
= 720 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1544 1551
imp 1552 89
imp 1553 774
imp 1538 1554
imp 1523 1555
all 1556
all 1557
all 1558
imp 298 294
imp 299 89
imp 1560 1561
imp 1562 89
imp 1559 1563
imp 499 1564
imp 1519 1565
imp 972 1566
all 1567
all 1568
all 1569
all 1570
all 1571
+ 1 1
= 5 1573
imp 1574 89
all 1575
imp 1576 89
* 747 1
= 1578 5
imp 1579 89
all 1580
imp 1581 89
imp 1577 1582
imp 1582 1577
imp 1584 89
imp 1583 1585
imp 1586 89
all 1587
* 0 0
+ 1589 1
= 1590 0
imp 1591 89
all 1592
imp 1593 89
* 51 51
= 246 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1594 1600
imp 1601 89
imp 201 89
imp 1603 219
all 1604
all 1605
s 369
+ 1607 1
* 6 6
= 1608 1609
imp 1610 89
all 1611
imp 1612 89
all 1613
+ 369 1
= 1615 369
imp 1616 89
all 1617
imp 1618 89
imp 1613 89
imp 1619 1620
imp 1621 89
all 1622
= 1615 17
imp 1624 89
all 1625
imp 1626 89
= 184 1609
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
imp 1627 1632
imp 1633 89
= 1615 313
imp 1635 89
all 1636
imp 1637 89
+ 814 1
= 1639 1609
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1638 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1634 1649
all 1650
all 1651
imp 1634 89
all 1653
imp 1654 89
all 1655
= 5 51
imp 1657 89
imp 972 89
imp 202 1659
imp 1658 1660
imp 846 1661
all 1662
all 1663
imp 201 1659
imp 979 1665
imp 846 1666
all 1667
all 1668
= 592 127
imp 1670 89
all 1671
imp 1672 89
s 161
+ 1674 1
= 1675 163
imp 1676 89
all 1677
imp 1678 89
imp 123 1679
imp 255 1680
imp 1673 1681
all 1682
all 1683
all 1684
all 1685
= 7 369
imp 1687 89
all 1688
imp 1689 89
imp 966 1690
all 1691
imp 1634 409
imp 979 1693
all 1694
all 1695
all 1693
imp 966 1697
all 1698
imp 770 89
imp 1700 89
imp 758 1701
imp 1702 89
imp 1703 89
imp 298 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1659 1709
imp 966 1710
all 1711
imp 1045 89
imp 207 1713
imp 846 1714
all 1715
all 1716
imp 409 89
imp 966 1718
imp 1719 89
imp 1720 89
imp 298 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1659 1726
imp 966 1727
all 1728
* 17 17
+ 1730 1
= 1731 127
imp 1732 89
all 1733
imp 1734 89
= 1615 127
imp 1736 89
all 1737
imp 1738 89
= 695 1609
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 1739 1744
imp 1745 89
imp 1746 123
imp 1735 1747
all 1748
all 1749
all 1750
all 1747
imp 298 89
imp 1752 1753
imp 966 1754
all 1755
imp 1756 89
imp 966 1757
imp 1758 89
imp 972 1759
imp 1759 972
imp 1761 89
imp 1760 1762
imp 1763 89
all 1764
imp 446 89
imp 219 1766
imp 966 1767
all 1768
imp 1769 986
imp 1631 1770
imp 979 1771
all 1772
all 1773
= 748 747
imp 1775 89
all 1776
imp 1777 89
= 59 747
imp 1779 89
all 1780
imp 1781 89
= 1 747
imp 758 1783
imp 1782 1784
all 1785
imp 1786 89
imp 1778 1787
imp 1788 89
imp 1577 1783
imp 1783 1577
imp 1791 89
imp 1790 1792
imp 1793 89
imp 972 1794
all 1795
= 17 51
imp 1797 89
+ 1578 51
= 127 1799
imp 1800 89
all 1801
imp 1802 89
imp 774 770
imp 1803 1804
imp 1798 1805
all 1806
all 1807
all 1808
imp 972 1753
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 758 1814
all 1815
= 747 0
imp 1817 770
= 246 747
imp 1819 89
all 1820
imp 1821 89
= 7 747
imp 1823 89
all 1824
imp 1825 89
+ 1578 5
= 1827 17
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
imp 1826 1832
imp 1833 89
imp 1822 1834
imp 1835 89
imp 1818 1836
imp 1837 89
imp 207 757
imp 1838 1839
all 1840
all 1841
+ 17 142
+ 1843 1112
+ 17 127
+ 1845 1114
= 1844 1846
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1853 1122
all 1854
all 1855
all 1856
all 1857
imp 1122 1853
all 1859
all 1860
all 1861
all 1862
+ 127 17
+ 1864 1147
= 1146 1865
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 850
imp 850 1872
imp 1874 89
imp 1873 1875
imp 1876 89
all 1877
all 1878
all 1879
+ 1845 1
= 1881 5
imp 1882 89
all 1883
imp 1884 89
imp 201 1885
imp 1155 1886
all 1887
all 1888
all 1889
+ 5 127
= 184 1891
imp 1892 89
all 1893
imp 1894 89
imp 1895 123
imp 1155 1896
all 1897
all 1898
all 1899
= 184 127
imp 1901 89
all 1902
imp 1903 89
imp 453 119
imp 1904 1905
imp 1155 1906
all 1907
all 1908
all 1909
+ 17 268
= 1100 1911
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
all 1918
all 1919
* 0 5
+ 127 1921
+ 17 48
= 1922 1923
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 119
imp 119 1930
imp 1932 89
imp 1931 1933
imp 1934 89
all 1935
all 1936
= 142 0
= 5 127
imp 1938 1939
= 246 394
imp 1941 89
all 1942
imp 1943 89
+ 1114 17
= 1945 142
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
imp 541 1950
imp 1951 89
imp 1944 1952
imp 1953 89
imp 1940 1954
imp 1955 89
imp 1938 980
+ 1114 5
= 1958 127
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1246 1963
imp 1964 89
imp 1944 1965
imp 1966 89
imp 1957 1967
imp 1968 89
* 542 5
+ 394 1970
* 542 1
+ 142 1972
= 1971 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 119
imp 119 1980
imp 1982 89
imp 1981 1983
imp 1984 89
imp 1969 1985
imp 1956 1986
all 1987
all 1988
all 1989
all 1990
all 1991
imp 1025 1939
+ 268 17
= 1994 142
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
imp 1904 1999
imp 2000 89
imp 523 2001
imp 2002 89
imp 1993 2003
imp 2004 89
imp 1039 119
imp 2005 2006
all 2007
all 2008
all 2009
all 2010
= 1047 0
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 409 2016
imp 2017 89
imp 255 2018
imp 2019 89
imp 1227 2020
imp 2021 89
imp 2022 206
all 2023
all 2024
= 70 127
imp 2026 89
all 2027
imp 2028 89
imp 206 2029
imp 2029 206
imp 2031 89
imp 2030 2032
imp 2033 89
imp 1058 2034
all 2035
all 2036
all 2037
+ 142 69
+ 127 70
= 2039 2040
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 1045 1026
= 1047 142
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 409 2053
imp 2054 89
imp 255 2055
imp 2056 89
imp 2048 2057
imp 2058 89
imp 2059 980
all 2060
imp 201 2061
imp 2047 2062
all 2063
all 2064
all 2065
imp 1838 206
all 2067
imp 1577 2068
imp 2068 1577
imp 2070 89
imp 2069 2071
imp 2072 89
all 2073
imp 1577 89
imp 1838 757
all 2076
imp 2075 2077
imp 2077 2075
imp 2079 89
imp 2078 2080
imp 2081 89
all 2082
* 747 5
+ 2084 51
= 1578 2085
imp 2086 89
all 2087
all 2088
imp 2088 89
imp 2090 89
all 2091
= 2085 1573
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
= 5 1799
imp 2099 89
all 2100
imp 2101 89
imp 2075 2102
imp 2102 2075
imp 2104 89
imp 2103 2105
imp 2106 89
all 2107
imp 1582 89
imp 2102 2109
all 2110
s 747
= 748 2112
imp 2113 89
all 2114
imp 2115 89
= 59 2112
imp 2117 89
all 2118
imp 2119 89
= 1 2112
imp 758 2121
imp 2120 2122
all 2123
imp 2124 89
imp 2116 2125
imp 2126 89
+ 2112 1
= 2128 17
imp 2129 89
all 2130
imp 2131 89
imp 972 1563
all 2133
imp 2134 201
imp 259 2135
imp 2132 2136
all 2137
all 2138
imp 2139 89
imp 1809 2140
imp 2141 89
imp 2142 89
imp 1572 2143
imp 2144 89
imp 2145 89
imp 942 2146
imp 2147 89
imp 2148 89
imp 842 2149
imp 2150 89
hyp
mp 746 2152 2152
mp 842 2152 2152
mp 942 2152 2152
mp 1572 2152 2152
mp 1809 2152 2152
mp 2139 2157 2152
intro 2158
mp 2142 2156 2159
intro 2160
mp 2145 2155 2161
intro 2162
mp 2148 2154 2163
intro 2164
mp 2151 2153 2165
intro 2166
intro 2167
spec 367 1 2152
mp 259 2169 2152
= 695 17
imp 2171 89
all 2172
imp 2173 89
spec 1815 1 2152
= 51 1
imp 2176 89
imp 966 2177
spec 204 51 2152
spec 2178 1 2179
= 2128 6
imp 2181 89
all 2182
imp 2183 89
imp 2184 966
spec 282 747 2152
spec 2185 1 2186
= 2128 5
imp 2188 89
all 2189
imp 2190 89
* 2112 1
= 2192 17
imp 2193 89
all 2194
imp 2195 89
= 2192 5
imp 2197 89
all 2198
imp 2199 89
imp 207 2191
imp 2200 2201
spec 945 2112 2152
spec 2202 5 2203
= 2128 127
imp 2205 89
all 2206
imp 2207 89
imp 2196 2208
imp 2208 2196
imp 2210 89
imp 2209 2211
imp 972 1465
spec 2213 2112 2152
mp 2127 2214 2152
mp 2210 2152 2152
intro 2216
intro 2217
mp 2212 2215 2218
intro 2219
dne 2220
mp 2208 2221 2152
mp 2196 2204 2222
= 0 5
= 0 1
imp 2225 89
imp 259 2226
spec 204 0 2152
spec 2227 5 2228
mp 255 2229 2152
refl 5
law 2231
subst 980 5 0 2152 2232
mp 2224 2230 2233
intro 2234
mp 1713 2223 2235
subst 2191 5 208 2152 2236
mp 2184 2187 2237
mp 966 2180 2238
refl 1
law 2240
subst 770 1 51 2152 2241
mp 2176 2239 2242
intro 2243
mp 758 2175 2244
= 592 17
imp 2246 89
all 2247
imp 2248 89
+ 593 1
= 2250 127
imp 2251 89
all 2252
imp 2253 89
= 2250 5
imp 2255 89
all 2256
imp 2257 89
imp 136 2258
imp 2254 2259
s 542
+ 2261 1
= 2262 17
imp 2263 89
all 2264
imp 2265 89
= 2262 5
imp 2267 89
all 2268
imp 2269 89
imp 123 2270
imp 2266 2271
all 2272
spec 140 313 2152
spec 2273 5 2274
spec 2260 17 2275
= 592 5
imp 2277 89
all 2278
imp 2279 89
= 2250 17
imp 2281 89
all 2282
imp 2283 89
imp 123 2258
imp 2284 2285
spec 2273 1 2274
spec 2286 5 2287
imp 393 89
spec 589 1 2152
spec 588 127 2290
spec 974 1 2152
mp 972 2292 2152
+ 17 51
= 59 2294
imp 2295 89
all 2296
imp 2297 89
= 70 150
imp 2299 89
all 2300
imp 2301 89
imp 2302 846
imp 2029 2303
spec 1093 1 2152
spec 1092 5 2305
spec 2304 51 2306
mp 298 2307 2152
+ 5 51
= 127 1
= 183 1
+ 51 5
= 1 2294
= 25 42
spec 15 5 2152
spec 2314 51 2315
refl 2309
law 2317
subst 2313 2309 2312 2316 2318
= 2294 1
+ 5 0
s 2321
+ 17 0
s 2323
= 2324 208
add0 5
law 2326
refl 2322
law 2328
subst 2325 2321 5 2327 2329
addS 5 0
law 2331
subst 2320 2322 6 2330 2332
subst 2313 2309 6 2333 2318
subst 2311 2309 2312 2316 2334
subst 2311 2312 2309 2319 2335
subst 2310 6 2309 2336 2152
= 8 394
imp 2338 89
all 2339
imp 2340 89
imp 527 2341
imp 2341 527
imp 2343 89
imp 2342 2344
imp 2345 89
imp 972 2346
spec 2347 1 2152
mp 972 2348 2152
mp 1462 2152 2152
intro 2350
intro 2351
mp 1464 2349 2352
intro 2353
dne 2354
mp 393 2355 2152
subst 846 17 2309 2337 2356
mp 2298 2308 2357
mp 960 2293 2358
intro 2359
mp 2289 2291 2360
mp 2280 2288 2361
spec 945 1 2152
spec 944 5 2363
mp 298 2364 2152
imp 966 259
imp 1822 2366
imp 123 259
imp 255 2368
all 2369
spec 140 51 2152
spec 2370 747 2371
spec 2367 5 2372
spec 117 51 2152
mp 1822 2373 2374
= 2128 183
imp 2376 89
all 2377
imp 2378 89
spec 2185 5 2186
= 2192 127
imp 2381 89
all 2382
imp 2383 89
spec 2202 17 2203
= 2128 142
imp 2386 89
all 2387
imp 2388 89
imp 2384 2389
imp 2389 2384
imp 2391 89
imp 2390 2392
spec 2347 2112 2152
mp 2127 2394 2152
mp 2391 2152 2152
intro 2396
intro 2397
mp 2393 2395 2398
intro 2399
dne 2400
mp 2389 2401 2152
mp 2384 2385 2402
= 0 17
spec 2227 17 2228
mp 523 2405 2152
refl 17
law 2407
subst 1026 17 0 2152 2408
mp 2404 2406 2409
intro 2410
mp 1341 2403 2411
subst 2191 17 6 2152 2412
mp 2379 2380 2413
mp 979 2375 2414
mp 255 2229 2415
mp 2224 2416 2233
intro 2417
mp 1713 2365 2418
mp 219 2362 2419
mp 2249 2276 2420
subst 1026 17 6 2152 2408
spec 117 5 2152
subst 136 6 17 2422 2423
mp 405 2421 2424
intro 2425
mp 298 2152 2152
intro 2427
intro 2428
mp 1810 2152 2429
intro 2430
dne 2431
mp 298 2426 2432
intro 2433
mp 972 2152 2152
intro 2435
intro 2436
mp 1810 2152 2437
intro 2438
dne 2439
mp 972 2434 2440
intro 2441
mp 1811 2442 2152
mp 1673 2152 2443
intro 2444
gen 2445
mp 1813 2245 2446
intro 2447
dne 2448
mp 2174 2152 2449
intro 2450
gen 2451
mp 211 2170 2452
intro 2453
dne 2454
intro 2455
intro 2456
intro 2457
gen 2458
gen 2459
mp 2139 2168 2460
intro 2461
imp 2120 89
imp 972 2463
imp 2464 89
imp 2465 89
all 2466
= 2112 51
imp 2468 89
spec 1815 2112 2152
= 51 2112
spec 2178 2112 2179
spec 117 747 2152
mp 2116 2472 2473
refl 2112
law 2475
subst 2121 2112 51 2152 2476
mp 2471 2474 2477
intro 2478
mp 2469 2470 2479
imp 2121 89
= 1578 2112
imp 2482 89
all 2483
imp 2484 89
= 2112 1799
imp 2486 89
all 2487
imp 2488 89
spec 2110 2112 2152
* 747 51
+ 2491 51
= 2112 2492
spec 2487 51 2152
= 2112 1
+ 51 51
+ 51 2496
= 1 2492
= 2492 1
+ 2496 51
+ 2496 1
+ 51 246
= 2501 2502
+ 2312 1
+ 51 8
= 2504 2505
all 2506
spec 23 51 2152
spec 2507 51 2508
spec 2503 51 2509
+ 1 51
= 2492 2511
= 2491 1
* 2496 51
= 2514 1
+ 1595 1595
= 2516 1
+ 51 1595
= 2518 246
spec 56 51 2152
refl 2518
law 2521
subst 2519 1595 51 2520 2522
+ 1 1595
= 2516 2524
refl 2516
law 2526
subst 2525 1595 51 2520 2527
subst 2517 2518 2496 2523 2528
* 2496 1
+ 55 55
= 2530 2531
* 2312 1
+ 55 59
= 2533 2534
all 2535
spec 80 51 2152
spec 2536 51 2537
spec 2532 51 2538
subst 2515 2516 2496 2529 2539
= 2491 52
= 1 2496
= 2496 1
+ 51 0
s 2544
= 2545 208
add0 51
law 2547
refl 2545
law 2549
subst 2546 2544 51 2548 2550
addS 51 0
law 2552
subst 2543 2545 747 2551 2553
refl 2496
law 2555
subst 2542 2496 747 2554 2556
refl 2491
law 2558
subst 2541 747 2496 2557 2559
subst 2513 2514 2496 2540 2560
refl 2492
law 2562
subst 2512 2491 2496 2561 2563
subst 2499 2500 2497 2510 2564
subst 2498 2492 2497 2565 2563
s 2496
= 1 2500
= 2500 1
+ 2496 0
s 2570
= 2571 208
add0 2496
law 2573
refl 2571
law 2575
subst 2572 2570 2496 2574 2576
addS 2496 0
law 2578
subst 2569 2571 2567 2577 2579
refl 2500
law 2581
subst 2568 2500 2567 2580 2582
= 2112 208
subst 2584 747 2496 2557 2476
subst 2495 2567 2500 2583 2585
subst 2495 2500 2497 2510 2586
subst 2495 2497 2492 2566 2587
mp 2493 2494 2588
intro 2589
mp 2489 2490 2590
subst 2120 1 747 2152 2152
mp 2485 2591 2592
intro 2593
dne 2594
intro 2595
= 8 747
imp 2597 89
all 2598
imp 2599 89
spec 229 1 2152
spec 228 747 2601
= 7 2112
imp 2603 89
all 2604
imp 2605 89
spec 282 1 2152
spec 281 747 2607
= 8 2112
imp 2609 89
all 2610
imp 2611 89
spec 225 1 2152
spec 224 2112 2613
= 2112 0
imp 2615 89
spec 944 2112 2363
mp 2120 2617 2152
= 0 2112
= 246 2112
imp 2620 89
all 2621
imp 2622 89
spec 2227 2112 2228
spec 250 747 2152
mp 2623 2624 2625
subst 2121 2112 0 2152 2476
mp 2619 2626 2627
intro 2628
mp 2616 2618 2629
mp 2612 2614 2630
mp 2481 2631 2152
mp 2606 2608 2632
mp 2600 2602 2633
mp 966 2152 2152
intro 2635
intro 2636
mp 971 2152 2637
intro 2638
dne 2639
mp 966 2634 2640
mp 1783 2596 2641
mp 2127 2152 2642
intro 2643
subst 972 1 2112 2152 2152
mp 2127 2152 2645
intro 2646
mp 2481 2644 2647
intro 2648
dne 2649
intro 2650
mp 2120 2152 2152
intro 2652
intro 2653
mp 2464 2152 2654
intro 2655
dne 2656
mp 2120 2651 2657
intro 2658
mp 2464 2152 2437
intro 2660
dne 2661
mp 972 2659 2662
intro 2663
mp 2465 2664 2152
mp 2127 2152 2665
intro 2666
gen 2667
mp 2467 2480 2668
intro 2669
dne 2670
mp 2127 2462 2671
intro 2672
spec 2107 1 2152
mp 2104 2152 2152
intro 2675
intro 2676
mp 2106 2674 2677
intro 2678
dne 2679
mp 2102 2680 2152
spec 1587 1 2152
mp 1584 2152 2152
intro 2683
intro 2684
mp 1586 2682 2685
intro 2686
dne 2687
mp 1582 2688 2152
mp 1577 2681 2689
intro 2690
intro 2691
gen 2692
mp 2111 2673 2693
intro 2694
imp 1817 206
+ 2084 1
= 2697 17
imp 2698 89
imp 1826 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 1822 2704
imp 2705 89
imp 2696 2706
imp 2707 89
imp 2708 89
all 2709
spec 1235 1 2152
spec 1234 747 2711
= 17 1799
imp 2713 89
all 2714
imp 2715 89
imp 1817 980
= 1827 127
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 1826 2722
imp 2723 89
imp 1822 2724
imp 2725 89
imp 2717 2726
imp 2727 89
imp 2728 89
all 2729
imp 2059 89
all 2731
imp 2732 89
spec 1062 5 2152
spec 2733 747 2734
= 17 2085
spec 1801 5 2152
* 747 17
+ 2738 51
= 1 2739
= 2739 1
imp 1817 1045
+ 2738 1
= 2743 127
imp 2744 89
imp 1826 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 1822 2750
imp 2751 89
imp 2742 2752
imp 2753 89
imp 1817 1025
* 747 127
+ 2756 1
= 2757 142
imp 2758 89
imp 1826 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 1822 2764
imp 2765 89
imp 2755 2766
imp 2767 89
imp 1817 1026
= 1827 142
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
imp 1826 2774
imp 2775 89
imp 1822 2776
imp 2777 89
imp 2769 2778
imp 2779 89
imp 2780 2744
imp 2768 2781
= 2743 394
imp 2783 89
imp 1826 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 1822 2789
imp 2790 89
imp 2742 2791
imp 2792 89
= 1 142
imp 1817 2794
= 1827 394
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 1826 2800
imp 2801 89
imp 1822 2802
imp 2803 89
imp 2795 2804
imp 2805 89
= 2697 142
imp 2806 2807
imp 2793 2808
all 2809
= 1210 542
imp 2811 89
imp 1209 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 523 2817
imp 2818 89
imp 1205 2819
imp 2820 89
= 1 394
imp 1025 2822
= 1028 542
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 453 2828
imp 2829 89
imp 523 2830
imp 2831 89
imp 2823 2832
imp 2833 89
= 1011 394
imp 2834 2835
imp 2821 2836
all 2837
all 2838
spec 1276 17 2152
spec 2839 747 2840
spec 2810 5 2841
spec 2782 1 2842
mp 2754 2843 2152
mp 2728 2844 2152
= 2739 2743
imp 2780 757
= 127 1573
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2847
imp 2852 2853
imp 2853 2852
imp 2855 89
imp 2854 2856
spec 2082 17 2152
mp 2854 2152 2152
intro 2859
intro 2860
mp 2857 2858 2861
intro 2862
dne 2863
mp 2852 2864 2152
spec 2847 1 2865
mp 2728 2866 2152
subst 770 1 51 2867 2241
refl 2085
law 2869
subst 2846 51 1 2868 2870
subst 2741 2697 17 2845 2871
subst 2740 2085 17 2872 2870
mp 2736 2737 2873
intro 2874
mp 1803 2152 2875
intro 2876
gen 2877
mp 2730 2735 2878
intro 2879
dne 2880
mp 2716 2152 2881
intro 2882
gen 2883
mp 2710 2712 2884
intro 2885
dne 2886
intro 2887
mp 2103 2152 2888
= 17 1573
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
subst 980 5 1799 2152 2232
spec 2097 1 2152
subst 2075 1799 5 2895 2896
mp 2894 2152 2897
intro 2898
gen 2899
mp 2101 2152 2900
intro 2901
dne 2902
intro 2903
mp 2104 2889 2904
intro 2905
gen 2906
mp 2108 2695 2907
intro 2908
spec 2091 1 2152
imp 2096 2090
imp 2090 2096
imp 2912 89
imp 2911 2913
spec 1587 1799 2152
mp 2911 2152 2152
intro 2916
intro 2917
mp 2914 2915 2918
intro 2919
dne 2920
mp 2096 2921 2152
mp 2090 2910 2922
intro 2923
gen 2924
mp 2098 2909 2925
intro 2926
= 1578 2739
imp 2928 89
spec 2088 5 2152
spec 2929 1 2930
mp 2086 2931 2152
mp 89 2152 2932
intro 2933
gen 2934
mp 2088 2152 2935
intro 2936
dne 2937
intro 2938
gen 2939
mp 2092 2927 2940
intro 2941
imp 219 89
s 2739
+ 2944 1
= 2945 2739
imp 2946 89
all 2947
imp 2948 89
spec 196 2085 2152
+ 2739 1
= 2951 2739
imp 2952 89
all 2953
imp 2954 89
+ 2756 51
s 2956
+ 2957 1
= 2958 2956
imp 2959 89
all 2960
imp 2961 89
+ 2956 1
= 2963 5
imp 2964 89
all 2965
imp 2966 89
= 2958 5
imp 2968 89
all 2969
imp 2970 89
imp 2967 2971
imp 2962 2972
* 747 142
+ 2974 51
s 2975
+ 2976 1
= 2977 17
imp 2978 89
all 2979
imp 2980 89
= 2977 5
imp 2982 89
all 2983
imp 2984 89
imp 123 2985
imp 2981 2986
all 2987
s 2085
spec 140 2989 2152
spec 2988 2085 2990
spec 2973 2085 2991
* 747 183
+ 2993 1
= 2994 2739
imp 2995 89
all 2996
imp 2997 89
= 2945 2993
imp 2999 89
all 3000
imp 3001 89
* 747 313
= 2958 3003
imp 3004 89
all 3005
imp 3006 89
+ 3003 1
= 3008 5
imp 3009 89
all 3010
imp 3011 89
imp 3012 2971
imp 3007 3013
* 747 6
spec 2988 3015 2990
spec 3014 2085 3016
= 2989 3015
= 2944 1
imp 3019 2971
spec 125 2989 2152
spec 3020 3015 3021
+ 5 5
+ 51 3023
+ 51 3024
= 1 2993
= 2993 1
* 2496 2312
+ 51 17
* 2496 3029
= 3030 1
+ 2312 2312
+ 3029 3029
= 3033 1
+ 5 2312
+ 51 3035
+ 17 3029
+ 51 3037
= 3038 246
+ 17 246
+ 51 25
= 3040 3041
+ 127 8
+ 5 128
= 3043 3044
all 3045
spec 34 5 2152
spec 3046 51 3047
spec 3042 5 3048
refl 3036
law 3050
subst 3039 3035 3024 3049 3051
+ 3029 1
= 3053 3041
spec 2507 5 2508
spec 3054 2312 3055
subst 3034 3036 3025 3052 3056
* 51 2312
+ 3058 3058
* 51 3029
+ 3060 3060
= 3061 1
+ 2312 3058
+ 3029 3060
= 3064 3053
= 3060 1
* 51 5
+ 1595 3067
* 51 17
+ 1595 3069
= 3070 1
+ 51 3067
+ 51 3069
= 3073 246
spec 56 5 2152
refl 3072
law 3076
subst 3074 3067 5 3075 3077
+ 1 3069
= 3070 3079
refl 3068
law 3081
subst 3080 1595 51 2520 3082
subst 3071 3072 2312 3078 3083
* 51 246
+ 1595 55
= 3085 3086
* 51 8
+ 3067 55
= 3088 3089
all 3090
spec 74 51 2152
spec 3091 51 3092
spec 3087 5 3093
subst 3066 3068 2312 3084 3094
refl 3063
law 3096
subst 3065 3058 2312 3095 3097
+ 1 3060
= 3061 3099
refl 3059
law 3101
subst 3100 3058 2312 3095 3102
subst 3062 3063 3032 3098 3103
spec 2532 2312 2538
subst 3031 3059 3032 3104 3105
subst 3031 3032 3025 3057 3106
* 2496 6
* 2496 183
= 3109 2530
refl 3108
law 3111
subst 3110 6 2312 2335 3112
* 1 183
= 2993 3114
refl 3015
law 3116
subst 3115 747 2496 2557 3117
subst 3027 3108 3028 3113 3118
subst 3027 3028 3025 3107 3119
subst 3026 3015 3025 3120 3117
+ 3024 51
+ 17 17
+ 51 3123
+ 3124 51
= 3125 1
+ 3023 51
+ 51 3127
+ 3123 51
+ 51 3129
= 3130 246
= 3129 1
+ 5 2309
+ 17 2294
= 3134 25
refl 3133
law 3136
subst 3135 2309 2312 2316 3137
+ 3123 1
+ 17 25
= 3139 3140
= 174 3043
all 3142
spec 23 5 2152
spec 3143 5 3144
spec 3141 51 3145
subst 3132 3133 3035 3138 3146
subst 3132 3035 3024 3049 3147
refl 3128
law 3149
subst 3131 3127 3024 3148 3150
+ 3124 1
+ 51 3139
= 3152 3153
spec 2507 3023 2508
spec 3154 51 3155
subst 3126 3128 3025 3151 3156
s 3024
= 1 3125
+ 3024 0
s 3160
+ 3124 0
s 3162
= 3163 208
add0 3024
law 3165
refl 3161
law 3167
subst 3164 3160 3024 3166 3168
addS 3024 0
law 3170
subst 3126 3161 3158 3169 3171
refl 3122
law 3173
subst 3159 3122 3158 3172 3174
= 2944 208
= 2739 2511
= 2738 1
* 2496 5
* 2496 17
= 3180 1
+ 3067 3067
+ 3069 3069
= 3183 1
+ 5 3067
+ 17 3069
= 3186 25
refl 3185
law 3188
subst 3187 3067 5 3075 3189
= 3183 3079
refl 3182
law 3192
subst 3191 3067 5 3075 3193
subst 3184 3185 3023 3190 3194
spec 2532 5 2538
subst 3181 3182 3023 3195 3196
* 1 17
= 2738 3198
refl 2084
law 3200
subst 3199 747 2496 2557 3201
subst 3178 3179 3023 3197 3202
subst 3177 2084 3023 3203 2870
subst 2741 3127 3024 3148 3204
refl 2989
law 3206
subst 3176 2085 3024 3205 3207
subst 3019 3158 3122 3175 3208
subst 3019 3122 3025 3157 3209
subst 3019 3025 3015 3121 3210
mp 3018 3022 3211
mp 3002 3017 3212
= 2697 2739
imp 3214 89
all 3215
imp 3216 89
= 2994 2084
imp 3218 89
all 3219
imp 3220 89
= 3008 2738
imp 3222 89
all 3223
imp 3224 89
= 2743 5
imp 3226 89
all 3227
imp 3228 89
imp 3229 3012
imp 3225 3230
* 747 591
+ 3232 1
= 3233 17
imp 3234 89
all 3235
imp 3236 89
= 3233 5
imp 3238 89
all 3239
imp 3240 89
imp 123 3241
imp 3237 3242
all 3243
spec 140 3015 2152
spec 3244 1578 3245
spec 3231 2085 3246
= 695 5
imp 3248 89
all 3249
imp 3250 89
= 3008 2084
imp 3252 89
all 3253
imp 3254 89
imp 3251 3255
imp 1778 3256
= 2743 2084
imp 3258 89
all 3259
imp 3260 89
imp 123 3261
imp 1778 3262
all 3263
= 2743 163
imp 3265 89
all 3266
imp 3267 89
imp 123 3268
imp 1443 3269
all 3270
all 3271
spec 172 747 2152
spec 3272 747 3273
spec 3264 6 3274
spec 3257 1 3275
spec 107 747 2152
mp 1778 3276 3277
spec 588 5 2290
mp 2943 3279 2152
mp 201 3278 3280
mp 3221 3247 3281
= 2084 1
imp 3283 3229
spec 125 1578 2152
spec 3284 2085 3285
mp 2086 3286 2152
mp 3217 3282 3287
mp 2998 3213 3288
mp 2949 2992 3289
spec 107 2085 2152
mp 2955 3290 3291
mp 2949 2950 3292
mp 89 2152 3293
intro 3294
s 2738
+ 3296 1
= 3297 2738
imp 3298 89
all 3299
imp 3300 89
spec 196 2084 2152
= 2743 2738
imp 3303 89
all 3304
imp 3305 89
s 2756
+ 3307 1
= 3308 2756
imp 3309 89
all 3310
imp 3311 89
= 2757 5
imp 3313 89
all 3314
imp 3315 89
= 3308 5
imp 3317 89
all 3318
imp 3319 89
imp 3316 3320
imp 3312 3321
s 2974
+ 3323 1
= 3324 17
imp 3325 89
all 3326
imp 3327 89
= 3324 5
imp 3329 89
all 3330
imp 3331 89
imp 123 3332
imp 3328 3333
all 3334
s 2084
spec 140 3336 2152
spec 3335 2084 3337
spec 3322 2084 3338
= 2697 2738
imp 3340 89
all 3341
imp 3342 89
= 3297 2084
imp 3344 89
all 3345
imp 3346 89
= 3308 2738
imp 3348 89
all 3349
imp 3350 89
imp 3229 3320
imp 3351 3352
spec 3335 1578 3337
spec 3353 2084 3354
= 3336 1578
= 3296 1
imp 3357 3320
spec 125 3336 2152
spec 3358 1578 3359
= 1 2084
refl 1578
law 3362
subst 3361 1578 2085 2152 3363
subst 2740 2085 3024 3205 2870
s 3023
= 1 3129
+ 3023 0
s 3368
+ 3123 0
s 3370
= 3371 208
add0 3023
law 3373
refl 3369
law 3375
subst 3372 3368 3023 3374 3376
addS 3023 0
law 3378
subst 3132 3369 3366 3377 3379
refl 3127
law 3381
subst 3367 3127 3366 3380 3382
= 3296 208
refl 3336
law 3385
subst 3384 2084 3023 3203 3386
subst 3357 3366 3127 3383 3387
subst 3357 3127 3024 3148 3388
subst 3357 3024 2085 3365 3389
subst 3357 2085 1578 3364 3390
mp 3356 3360 3391
mp 3347 3355 3392
spec 3264 1 3274
spec 3263 5 3394
mp 1778 3395 3277
mp 219 3396 2152
mp 3343 3393 3397
mp 3301 3339 3398
spec 107 2084 2152
mp 3306 3399 3400
mp 3301 3302 3401
mp 89 2152 3402
intro 3403
mp 2943 3295 3404
intro 3405
dne 3406
intro 3407
gen 3408
gen 3409
mp 2089 2942 3410
intro 3411
imp 2728 1839
spec 1841 5 2152
spec 3413 1 3414
mp 1838 3415 2152
= 1578 17
imp 3417 89
all 3418
imp 3419 89
imp 2893 3420
imp 3420 2893
imp 3422 89
imp 3421 3423
spec 1587 5 2152
mp 3422 2152 2152
intro 3426
intro 3427
mp 3424 3425 3428
intro 3429
dne 3430
imp 206 3420
imp 3420 206
imp 3433 89
imp 3432 3434
= 1578 127
imp 3436 89
all 3437
imp 3438 89
imp 206 3439
imp 3439 206
imp 3441 89
imp 3440 3442
imp 3443 89
imp 2728 3444
= 70 142
imp 3446 89
all 3447
imp 3448 89
imp 206 3449
imp 3449 206
imp 3451 89
imp 3450 3452
imp 3453 89
imp 2059 3454
all 3455
spec 2037 5 2152
spec 3456 747 3457
spec 3445 1 3458
mp 1838 3459 2152
mp 3432 2152 2152
intro 3461
intro 3462
mp 3435 3460 3463
intro 3464
dne 3465
mp 206 3466 2152
mp 3420 3431 3467
mp 2893 2152 3468
intro 3469
mp 207 3416 3470
intro 3471
gen 3472
intro 3473
mp 2078 2152 3474
imp 1838 89
all 3476
spec 1062 1 2152
spec 1061 747 3478
= 0 51
= 246 51
imp 3481 89
all 3482
imp 3483 89
spec 2227 51 2228
spec 250 0 2152
mp 3484 3485 3486
imp 2728 757
spec 3488 1 2152
mp 1838 3489 2152
imp 2728 206
all 3491
imp 2893 3492
imp 3492 2893
imp 3494 89
imp 3493 3495
spec 2073 5 2152
mp 3493 2152 2152
intro 3498
intro 3499
mp 3496 3497 3500
intro 3501
dne 3502
mp 2893 3503 2152
spec 3491 1 3504
mp 1838 3505 2152
subst 770 1 0 3506 2241
subst 2225 1 51 3490 3507
mp 3480 3487 3508
mp 89 2152 3509
intro 3510
gen 3511
mp 3477 3479 3512
intro 3513
dne 3514
intro 3515
intro 3516
mp 2079 3475 3517
intro 3518
gen 3519
mp 2083 3412 3520
intro 3521
+ 17 2084
+ 0 1578
= 3523 3524
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
+ 127 69
+ 0 70
= 3532 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 1058 206
all 3541
imp 259 3542
imp 3540 3543
spec 2065 1 2152
spec 2064 0 3545
spec 3544 747 3546
imp 1582 3531
spec 1180 747 2152
spec 3548 1 3549
mp 1583 2152 2152
intro 3551
intro 3552
mp 1586 2682 3553
intro 3554
dne 3555
mp 1577 3556 2152
mp 1582 3550 3557
mp 3531 3547 3558
= 2496 747
spec 1820 51 2152
refl 747
law 3562
subst 1783 747 2496 2557 3563
mp 3560 3561 3564
intro 3565
mp 1822 3559 3566
intro 3567
mp 2069 2152 3568
imp 3531 1582
spec 1110 747 2152
spec 3570 1 3571
+ 127 2084
= 3573 3524
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
+ 142 2084
+ 17 1578
= 3581 3582
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
spec 3491 1 2152
mp 1838 3590 2152
+ 127 1578
= 3523 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
= 3573 3582
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 3599
all 3607
spec 1167 747 2152
spec 3608 1 3609
spec 3607 5 3610
+ 142 1578
= 3523 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 2728 3619
+ 394 268
= 1100 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 2059 3628
all 3629
spec 1288 5 2152
spec 3630 747 3631
spec 3620 1 3632
mp 1838 3633 2152
mp 3599 3611 3634
subst 3589 1 0 3591 3635
mp 3580 2152 3636
intro 3637
gen 3638
mp 3477 3479 3639
intro 3640
dne 3641
mp 3531 3572 3642
mp 1582 2688 3643
intro 3644
mp 2070 3569 3645
intro 3646
gen 3647
mp 2074 3522 3648
intro 3649
imp 1209 119
imp 1296 3651
imp 1131 3652
all 3653
spec 1909 5 2152
spec 3654 1 3655
spec 1907 17 3656
+ 394 163
= 3658 1278
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
+ 542 1147
= 1146 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
+ 542 1145
= 3674 1148
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3681 1155
imp 3673 3682
+ 142 1970
+ 127 1972
= 3684 3685
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
+ 127 1970
+ 17 1972
= 3693 3694
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
= 3684 3694
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3701 3708
imp 3692 3709
all 3710
all 3711
spec 1143 5 2152
spec 3712 1 3713
spec 1141 127 3714
spec 3683 17 3715
imp 1025 2794
= 1028 394
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
imp 453 3722
imp 3723 89
imp 523 3724
imp 3725 89
imp 3717 3726
imp 3727 89
= 1156 3666
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3728 3735
imp 1045 2822
= 1047 542
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
imp 409 3742
imp 3743 89
imp 255 3744
imp 3745 89
imp 3737 3746
imp 3747 89
+ 549 268
= 1100 3749
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3748 3756
all 3757
spec 1288 127 2152
spec 3758 5 3759
spec 3736 1 3760
mp 2059 3761 2152
mp 3628 3716 3762
mp 3665 3763 2152
mp 1285 3657 3764
mp 2056 2152 2152
intro 3766
intro 3767
mp 2058 2152 3768
intro 3769
dne 3770
= 246 313
imp 3772 89
all 3773
imp 3774 89
= 246 591
imp 3776 89
all 3777
imp 3778 89
imp 2280 259
imp 3779 3780
spec 2370 183 2371
spec 3781 5 3782
= 2 127
imp 3784 89
all 3785
imp 3786 89
imp 112 250
spec 190 0 2152
spec 3788 17 3789
spec 112 17 2152
mp 3787 3790 3791
mp 3775 3783 3792
mp 2174 3793 2152
mp 255 3771 3794
mp 409 2152 2152
intro 3796
intro 3797
mp 2054 3795 3798
intro 3799
dne 3800
mp 409 3765 3801
mp 2174 3802 2152
intro 3803
gen 3804
intro 3805
intro 3806
gen 3807
gen 3808
gen 3809
mp 2066 3650 3810
intro 3811
+ 142 163
= 3813 1101
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
+ 0 1147
= 1156 3821
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 850
spec 1110 5 2152
spec 3829 17 3830
+ 394 1145
= 3832 1148
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
+ 17 1112
= 3840 1115
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 1131 3847
all 3848
spec 1167 5 2152
spec 3849 1 3850
spec 1165 17 3851
+ 394 1147
= 1156 3853
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 1039 3860
imp 1045 2794
= 1047 394
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 409 3867
imp 3868 89
imp 255 3869
imp 3870 89
imp 3862 3871
imp 3872 89
+ 542 268
= 1100 3874
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3873 3881
all 3882
spec 1288 17 2152
spec 3883 5 3884
spec 3861 1 3885
mp 1058 3886 2152
mp 1285 3852 3887
subst 3839 1 0 2152 3888
mp 3820 3831 3889
intro 3890
mp 2030 2152 3891
imp 1025 206
= 1028 0
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
imp 453 3898
imp 3899 89
imp 523 3900
imp 3901 89
imp 3893 3902
imp 3903 89
imp 3904 89
all 3905
imp 2022 89
all 3907
imp 3908 89
spec 1062 0 2152
spec 3909 5 3910
imp 1290 206
+ 1147 5
= 3913 0
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
imp 1209 3918
imp 3919 89
imp 389 3920
imp 3921 89
imp 3912 3922
imp 3923 89
imp 3924 206
spec 2024 17 2152
spec 3925 1 3926
mp 3904 3927 2152
= 3832 3821
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 119
imp 119 3935
imp 3937 89
imp 3936 3938
= 17 142
imp 1290 3940
= 695 142
imp 3942 89
all 3943
imp 3944 89
+ 1147 127
= 3946 394
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 3945 3951
imp 3952 89
imp 389 3953
imp 3954 89
imp 3941 3955
imp 3956 89
+ 542 1112
+ 0 1114
= 3958 3959
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3966 1253
imp 1253 3966
imp 3968 89
imp 3967 3969
imp 3970 89
imp 3924 3971
imp 3957 3972
= 5 394
imp 1938 3974
= 1945 542
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
imp 541 3980
imp 3981 89
imp 1944 3982
imp 3983 89
imp 3975 3984
imp 3985 89
imp 1938 206
= 1958 0
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
imp 1246 3992
imp 3993 89
imp 1944 3994
imp 3995 89
imp 3987 3996
imp 3997 89
+ 549 1970
+ 0 1972
= 3999 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 119
imp 119 4007
imp 4009 89
imp 4008 4010
imp 4011 89
imp 3998 4012
imp 3986 4013
all 4014
= 394 0
= 5 542
imp 4016 4017
= 246 542
imp 4019 89
all 4020
imp 4021 89
+ 1972 17
= 4023 549
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
imp 713 4028
imp 4029 89
imp 4022 4030
imp 4031 89
imp 4018 4032
imp 4033 89
imp 4016 980
= 7 542
imp 4036 89
all 4037
imp 4038 89
+ 1972 5
= 4040 127
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 4039 4045
imp 4046 89
imp 4022 4047
imp 4048 89
imp 4035 4049
imp 4050 89
* 549 5
+ 720 4052
* 549 1
+ 142 4054
= 4053 4055
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 119
imp 119 4062
imp 4064 89
imp 4063 4065
imp 4066 89
imp 4051 4067
imp 4034 4068
all 4069
all 4070
= 542 0
imp 4072 1939
= 246 549
imp 4074 89
all 4075
imp 4076 89
= 184 549
imp 4078 89
all 4079
imp 4080 89
+ 4054 17
= 4082 142
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
imp 4081 4087
imp 4088 89
imp 4077 4089
imp 4090 89
imp 4073 4091
imp 4092 89
imp 4072 980
= 7 549
imp 4095 89
all 4096
imp 4097 89
+ 4054 5
= 4099 127
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
imp 4098 4104
imp 4105 89
imp 4077 4106
imp 4107 89
imp 4094 4108
imp 4109 89
* 720 5
+ 394 4111
* 720 1
+ 142 4113
= 4112 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 119
imp 119 4121
imp 4123 89
imp 4122 4124
imp 4125 89
imp 4110 4126
imp 4093 4127
all 4128
all 4129
all 4130
spec 1991 17 2152
spec 4131 127 4132
spec 4071 0 4133
spec 4015 5 4134
spec 3973 1 4135
mp 2005 4136 2152
mp 3904 4137 2152
mp 3936 2152 2152
intro 4139
intro 4140
mp 3939 4138 4141
intro 4142
dne 4143
= 1147 5
imp 4145 89
all 4146
imp 4147 89
= 3840 3959
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4148 4155
spec 1180 17 2152
spec 4156 127 4157
mp 1354 4158 2152
mp 3935 4144 4159
subst 1253 1 0 3928 4160
mp 1045 2152 4161
intro 4162
gen 4163
mp 3906 3911 4164
intro 4165
dne 4166
intro 4167
mp 2031 3892 4168
intro 4169
intro 4170
gen 4171
gen 4172
gen 4173
mp 2038 3812 4174
intro 4175
= 0 0
imp 1045 4177
+ 70 0
= 4179 0
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
imp 255 4184
imp 4185 89
imp 255 4186
imp 4187 89
imp 4178 4188
imp 4189 89
= 1994 0
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 1904 4195
imp 4196 89
imp 523 4197
imp 4198 89
imp 1205 4199
imp 4200 89
imp 3904 119
imp 4201 4202
imp 1290 1045
= 1297 0
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 1296 4209
imp 4210 89
imp 389 4211
imp 4212 89
imp 4204 4213
imp 4214 89
imp 3924 119
imp 4215 4216
all 4217
all 4203
all 4219
spec 2010 0 2152
spec 4220 5 4221
spec 4218 1 4222
spec 4203 0 4223
mp 2022 4224 2152
refl 0
law 4226
intro 4227
mp 4178 2152 4228
mp 255 2152 2152
* 5 0
+ 4231 0
= 4232 0
spec 4181 0 2152
* 17 0
+ 4235 0
= 4236 1
+ 0 0
add0 0
law 4239
+ 1 0
= 4236 4241
mul0 5
law 4243
refl 4232
law 4245
subst 4242 4231 0 4244 4246
subst 4237 4238 0 4240 4247
mp 4233 4234 4248
intro 4249
mp 4183 4230 4250
intro 4251
intro 4252
mp 4187 4229 4253
intro 4254
mp 4190 4225 4255
intro 4256
gen 4257
gen 4258
mp 2025 4176 4259
intro 4260
imp 3945 1996
imp 4262 89
= 1297 394
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 1296 4268
imp 4269 89
= 127 17
imp 798 4265
imp 4272 89
imp 4271 89
imp 119 4274
= 592 394
imp 4276 89
all 4277
imp 4278 89
+ 1145 127
= 4280 394
imp 4281 89
imp 4279 4282
imp 4283 89
= 2250 542
imp 4285 89
all 4286
imp 4287 89
* 394 17
+ 4289 142
= 4290 542
imp 4291 89
imp 4288 4292
imp 4293 89
+ 1112 1
= 4295 542
imp 4296 89
imp 4039 4297
imp 4298 89
= 142 1
imp 4300 89
imp 37 4301
imp 4302 89
imp 4299 4303
imp 4294 4304
= 2262 549
imp 4306 89
all 4307
imp 4308 89
* 542 127
+ 4310 394
= 4311 549
imp 4312 89
imp 4309 4313
imp 4314 89
+ 1970 1
= 4316 549
imp 4317 89
imp 4098 4318
imp 4319 89
= 394 1
imp 4321 89
imp 1252 4322
imp 4323 89
imp 4320 4324
imp 4315 4325
all 4326
= 695 720
imp 4328 89
all 4329
imp 4330 89
* 549 142
+ 4332 17
= 4333 720
imp 4334 89
imp 4331 4335
imp 4336 89
= 7 720
imp 4338 89
all 4339
imp 4340 89
+ 4052 1
= 4342 720
imp 4343 89
imp 4341 4344
imp 4345 89
= 142 5
imp 4347 1254
imp 4348 89
imp 4346 4349
imp 4337 4350
all 4351
all 4352
= 695 902
imp 4354 89
all 4355
imp 4356 89
* 720 127
+ 4358 17
= 4359 902
imp 4360 89
imp 4357 4361
imp 4362 89
= 7 902
imp 4364 89
all 4365
imp 4366 89
+ 4111 1
= 4368 902
imp 4369 89
imp 4367 4370
imp 4371 89
imp 4372 1256
imp 4363 4373
all 4374
all 4375
all 4376
v n10
= 1238 4378
imp 4379 89
imp 798 4380
imp 4381 89
= 1247 4378
imp 4383 89
imp 1246 4384
imp 4385 89
imp 4386 1256
imp 4382 4387
all 4388
all 4389
all 4390
all 4391
spec 1263 394 2152
spec 4392 142 4393
spec 4377 5 4394
spec 4353 127 4395
spec 4327 1 4396
spec 4305 17 4397
mp 4284 4398 2152
mp 4273 4399 2152
mp 4271 2152 2152
intro 4401
intro 4402
mp 4275 4400 4403
intro 4404
dne 4405
intro 4406
mp 798 2152 2152
mp 4264 4408 2152
intro 4409
mp 4273 4407 4410
mp 4271 2152 4411
intro 4412
gen 4413
mp 4266 2152 4414
intro 4415
dne 4416
intro 4417
mp 4267 2152 2152
intro 4419
intro 4420
mp 4269 2152 4421
intro 4422
dne 4423
mp 4267 4418 4424
intro 4425
mp 1296 2152 2152
intro 4427
intro 4428
mp 4269 2152 4429
intro 4430
dne 4431
mp 1296 4426 4432
intro 4433
= 5 142
imp 1290 4435
imp 389 4270
imp 4437 89
imp 4436 4438
mp 4437 2152 2152
intro 4440
intro 4441
mp 4439 2152 4442
intro 4443
dne 4444
= 0 127
imp 4446 89
= 2 142
imp 4448 89
all 4449
imp 4450 89
imp 2226 259
imp 112 4452
spec 225 0 2152
spec 4453 127 4454
spec 112 127 2152
mp 4451 4455 4456
subst 206 0 127 2152 4227
mp 1290 2152 4458
intro 4459
mp 4447 4457 4460
mp 389 4445 4461
mp 4270 4434 4462
intro 4463
mp 3945 2152 2152
mp 1995 4465 2152
intro 4466
mp 4263 4464 4467
mp 37 2152 4468
intro 4469
gen 4470
mp 1997 2152 4471
intro 4472
dne 4473
intro 4474
mp 1998 2152 2152
intro 4476
intro 4477
mp 2000 2152 4478
intro 4479
dne 4480
mp 1998 4475 4481
intro 4482
mp 1904 2152 2152
intro 4484
intro 4485
mp 2000 2152 4486
intro 4487
dne 4488
mp 1904 4483 4489
intro 4490
mp 2002 2152 2152
intro 4492
intro 4493
mp 2004 2152 4494
intro 4495
dne 4496
imp 2404 89
spec 4453 17 4454
mp 3787 4499 3791
subst 206 0 17 2152 4227
mp 1025 2152 4501
intro 4502
mp 4498 4500 4503
mp 523 4497 4504
mp 2001 4491 4505
mp 119 2152 4506
intro 4507
mp 1027 2152 2152
intro 4509
intro 4510
mp 1038 2152 4511
intro 4512
dne 4513
mp 1025 4514 2152
subst 770 1 127 4515 2241
mp 1993 2152 2152
intro 4517
intro 4518
mp 2004 2152 4519
intro 4520
dne 4521
mp 1025 4522 2152
subst 1253 127 1 4516 4523
mp 119 2152 4524
intro 4525
mp 1341 4508 4526
intro 4527
dne 4528
intro 4529
intro 4530
gen 4531
gen 4532
gen 4533
gen 4534
mp 2011 4261 4535
intro 4536
imp 1938 89
+ 142 4052
+ 17 4054
= 4539 4540
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4039 1253
imp 1523 4548
imp 4547 4549
+ 127 4111
+ 17 4113
= 4551 4552
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 4098 119
imp 4081 4560
imp 4559 4561
all 4562
spec 1909 142 2152
spec 4563 5 4564
spec 4550 1 4565
= 1971 3694
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
+ 394 1972
= 3693 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
+ 542 4054
= 4539 4582
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
+ 542 4052
= 4590 4540
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4597 4547
imp 4589 4598
+ 127 4113
= 4112 4600
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
= 4112 4552
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4559 4614
imp 4607 4615
all 4616
* 902 5
+ 142 4618
* 902 1
+ 127 4620
= 4619 4621
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
+ 127 4618
+ 17 4620
= 4629 4630
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
= 4619 4630
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4637 4644
imp 4628 4645
all 4646
all 4647
spec 1143 142 2152
spec 4648 5 4649
spec 4617 127 4650
spec 4599 1 4651
imp 4016 2794
= 4040 394
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
imp 4039 4658
imp 4659 89
imp 4022 4660
imp 4661 89
imp 4653 4662
imp 4663 89
+ 17 4052
= 4665 4582
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4664 4672
spec 3758 142 3759
spec 4673 5 4674
mp 1956 4675 2152
mp 4581 4652 4676
+ 394 4054
= 4590 4678
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
+ 394 4052
= 4686 4540
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 4597
imp 4685 4694
+ 549 4111
= 4696 4600
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
= 4696 4552
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4559 4710
imp 4703 4711
all 4712
spec 4648 127 4649
spec 4713 17 4714
spec 4695 1 4715
mp 1980 4716 2152
+ 17 1970
= 4718 1973
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
+ 127 4052
= 4726 4540
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
+ 127 4054
= 4665 4734
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4733 4741
+ 17 4111
= 4743 4600
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4559 4750
all 4751
spec 1167 142 2152
spec 4752 1 4753
spec 4742 17 4754
imp 4016 1026
= 4040 142
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 4039 4761
imp 4762 89
imp 4022 4763
imp 4764 89
imp 4756 4765
imp 4766 89
= 4665 4678
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 4767 4774
spec 3883 142 3884
spec 4775 1 4776
mp 1969 4777 2152
mp 4725 4755 4778
mp 3708 4717 4779
mp 4573 4677 4780
mp 3701 4566 4781
mp 1953 2152 2152
intro 4783
intro 4784
mp 1955 2152 4785
intro 4786
dne 4787
= 0 142
imp 4789 89
= 2 394
imp 4791 89
all 4792
imp 4793 89
spec 4453 142 4454
spec 112 142 2152
mp 4794 4795 4796
subst 206 0 142 2152 4227
mp 1938 2152 4798
intro 4799
mp 4790 4797 4800
mp 1944 4788 4801
mp 541 2152 2152
intro 4803
intro 4804
mp 1951 4802 4805
intro 4806
dne 4807
mp 541 4782 4808
mp 1966 2152 2152
intro 4810
intro 4811
mp 1968 2152 4812
intro 4813
dne 4814
mp 1944 4815 4801
mp 1246 2152 2152
intro 4817
intro 4818
mp 1964 4816 4819
intro 4820
dne 4821
mp 1246 4809 4822
mp 119 2152 4823
intro 4824
mp 1957 2152 2152
intro 4826
intro 4827
mp 1968 2152 4828
intro 4829
dne 4830
mp 1938 4831 2152
subst 770 1 17 4832 2241
+ 394 1921
+ 142 48
= 4834 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 4271
imp 4271 4842
imp 4844 89
imp 4843 4845
+ 542 1921
= 4847 1923
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 4300
imp 4300 4854
imp 4856 89
imp 4855 4857
imp 4858 89
spec 1936 127 2152
spec 4859 17 4860
mp 4843 2152 2152
intro 4862
intro 4863
mp 4846 4861 4864
intro 4865
dne 4866
+ 542 69
+ 394 70
= 4868 4869
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
subst 4876 142 0 2152 2152
mp 4842 4867 4877
subst 4300 17 1 4833 4878
mp 1940 2152 2152
intro 4880
intro 4881
mp 1955 2152 4882
intro 4883
dne 4884
mp 1938 4885 2152
subst 1253 127 1 4879 4886
mp 119 2152 4887
intro 4888
mp 4538 4825 4889
intro 4890
dne 4891
intro 4892
mp 1981 2152 4893
= 3693 1973
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
= 1971 3685
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
= 4590 4055
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4547 4597
imp 4915 4916
spec 4713 5 4714
spec 4917 17 4918
= 4665 4055
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4547 4926
spec 4752 5 4753
spec 4927 127 4928
mp 4581 4929 4676
mp 4908 4919 4930
subst 980 5 1 2152 2232
subst 4774 1 5 4932 4778
mp 4901 4931 4933
intro 4934
mp 1982 4894 4935
intro 4936
intro 4937
intro 4938
gen 4939
gen 4940
gen 4941
gen 4942
gen 4943
mp 1992 4537 4944
intro 4945
* 0 17
+ 142 4947
= 4948 1
= 1922 1
add0 17
law 4951
= 1922 128
spec 49 1 2152
refl 1923
law 4955
subst 4953 48 0 4954 4956
subst 4950 2323 17 4952 4957
subst 4949 1923 17 4958 2152
= 1 4948
+ 127 0
add0 127
law 4962
= 4948 143
spec 49 5 2152
refl 1922
law 4966
subst 4964 1921 0 4965 4967
subst 4949 4961 127 4963 4968
subst 4960 1922 127 4969 4967
subst 4300 1922 17 4959 4970
mp 4271 2152 4971
intro 4972
gen 4973
mp 1926 2152 4974
intro 4975
dne 4976
mp 37 2152 4977
intro 4978
gen 4979
mp 1929 2152 4980
intro 4981
dne 4982
intro 4983
mp 1931 2152 4984
+ 142 1921
= 4986 1923
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
+ 17 1921
= 4994 1923
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
spec 1919 0 2152
spec 5001 5 5002
subst 4993 5 1 2152 5003
intro 5004
mp 1932 4985 5005
intro 5006
gen 5007
gen 5008
mp 1937 4946 5009
intro 5010
+ 5 4235
+ 5 70
= 5012 5013
imp 5014 89
all 5015
imp 5016 89
spec 1916 0 2152
+ 1 4231
= 5019 5019
spec 5015 0 2152
refl 5019
law 5022
mp 5020 5021 5023
intro 5024
mp 5017 5018 5025
intro 5026
gen 5027
gen 5028
mp 1920 5011 5029
intro 5030
imp 294 1253
imp 136 5032
spec 229 5 2152
spec 5033 1 5034
+ 5 142
= 695 5036
imp 5037 89
all 5038
imp 5039 89
imp 5040 136
imp 1138 5041
+ 5 394
= 184 5043
imp 5044 89
all 5045
imp 5046 89
imp 5047 123
imp 3701 5048
all 5049
spec 1899 17 2152
spec 5050 5 5051
spec 5042 1 5052
mp 1155 5053 2152
= 128 1891
imp 5055 89
all 5056
imp 5057 89
imp 665 3251
imp 3945 5059
imp 123 2280
imp 2249 5061
all 5062
spec 140 6 2152
spec 5063 17 5064
spec 5060 42 5065
mp 1904 5066 2152
spec 5056 1 2152
+ 1 127
= 128 5069
spec 15 17 2152
spec 5070 1 5071
mp 2314 5068 5072
intro 5073
mp 5058 5067 5074
mp 1895 5054 5075
mp 123 5035 5076
= 7 1845
imp 5078 89
all 5079
imp 5080 89
= 184 5036
imp 5082 89
all 5083
imp 5084 89
imp 5085 123
imp 1131 5086
spec 5050 1 5051
spec 5087 5 5088
+ 142 1114
= 3840 5090
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 1138 5097
= 4718 3685
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 3701 5105
all 5106
spec 1167 17 2152
spec 5107 5 5108
spec 5098 1 5109
mp 1155 5110 2152
mp 1164 5089 5111
= 128 1845
imp 5113 89
all 5114
imp 5115 89
imp 665 201
imp 1296 5117
+ 5 17
imp 123 3251
imp 2174 5120
all 5121
spec 140 208 2152
spec 5122 17 5123
spec 5118 5119 5124
mp 453 5125 2152
= 18 5119
spec 5114 5 2152
spec 5070 5 5071
mp 5127 5128 5129
intro 5130
mp 5116 5126 5131
mp 5081 5112 5132
mp 219 5077 5133
intro 5134
intro 5135
intro 5136
gen 5137
gen 5138
gen 5139
mp 1910 5031 5140
intro 5141
= 184 17
imp 5143 89
all 5144
imp 5145 89
spec 196 5 2152
+ 1891 1
= 5148 17
imp 5149 89
all 5150
imp 5151 89
= 695 1843
imp 5153 89
all 5154
imp 5155 89
+ 1843 1
= 5157 5
imp 5158 89
all 5159
imp 5160 89
imp 5161 3251
imp 5156 5162
spec 5063 42 5064
spec 5163 5 5164
mp 1895 5165 2152
imp 201 5161
imp 1131 5167
+ 17 394
+ 5169 1
= 5170 5
imp 5171 89
all 5172
imp 5173 89
imp 201 5174
imp 3701 5175
all 5176
spec 1889 17 2152
spec 5177 1 5178
spec 5168 5 5179
mp 1164 5180 5111
imp 302 453
spec 589 5 2152
spec 5182 1 5183
mp 215 5184 2152
mp 409 5181 5185
mp 5152 5166 5186
mp 5146 5147 5187
intro 5188
dne 5189
intro 5190
intro 5191
gen 5192
gen 5193
gen 5194
mp 1900 5142 5195
intro 5196
= 25 183
imp 5198 89
all 5199
imp 5200 89
= 128 313
imp 5202 89
all 5203
imp 5204 89
imp 3251 136
imp 5205 5206
= 143 17
imp 5208 89
all 5209
imp 5210 89
imp 123 665
imp 5211 5212
all 5213
spec 140 5 2152
spec 5214 6 5215
spec 5207 1 5216
mp 5201 5217 2423
mp 201 5218 2152
+ 127 142
+ 5220 1
= 5221 17
imp 5222 89
all 5223
imp 5224 89
= 174 17
imp 5226 89
all 5227
imp 5228 89
= 5221 150
imp 5230 89
all 5231
imp 5232 89
+ 142 394
+ 5234 1
= 5235 148
imp 5236 89
all 5237
imp 5238 89
= 149 5
imp 5240 89
all 5241
imp 5242 89
= 5235 5
imp 5244 89
all 5245
imp 5246 89
imp 5243 5247
imp 5239 5248
+ 394 542
+ 5250 1
= 5251 17
imp 5252 89
all 5253
imp 5254 89
= 5251 5
imp 5256 89
all 5257
imp 5258 89
imp 123 5259
imp 5255 5260
all 5261
spec 140 1845 2152
spec 5262 25 5263
spec 5249 5 5264
= 128 127
imp 5266 89
all 5267
imp 5268 89
= 143 142
imp 5270 89
all 5271
imp 5272 89
+ 394 1
= 5274 5
imp 5275 89
all 5276
imp 5277 89
+ 142 5
= 5235 5279
imp 5280 89
all 5281
imp 5282 89
imp 5278 5283
imp 5273 5284
= 5274 394
imp 5286 89
all 5287
imp 5288 89
+ 394 17
+ 5290 1
= 5291 505
imp 5292 89
all 5293
imp 5294 89
imp 123 5295
imp 5289 5296
all 5297
+ 542 1
= 5299 127
imp 5300 89
all 5301
imp 5302 89
+ 542 17
+ 5304 1
= 5305 150
imp 5306 89
all 5307
imp 5308 89
imp 123 5309
imp 5303 5310
all 5311
all 5312
spec 159 17 2152
spec 5313 17 5314
spec 5298 127 5315
spec 5285 1 5316
spec 107 17 2152
mp 5269 5317 5318
= 1114 5
imp 5320 89
all 5321
imp 5322 89
imp 207 5278
imp 5323 5324
spec 945 127 2152
spec 5325 1 5326
+ 148 1114
= 1113 5328
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 5335 4148
imp 4148 5335
imp 5337 89
imp 5336 5338
+ 5290 1972
= 1971 5340
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 5347 5323
imp 5323 5347
imp 5349 89
imp 5348 5350
imp 5351 89
+ 1864 4054
= 4726 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
= 1972 5
imp 5361 89
all 5362
imp 5363 89
imp 5360 5364
imp 5364 5360
imp 5366 89
imp 5365 5367
imp 5368 89
all 5369
spec 1879 127 2152
spec 5370 17 5371
spec 5352 1 5372
mp 5336 2152 2152
intro 5374
intro 5375
mp 5339 5373 5376
intro 5377
dne 5378
= 1 150
refl 25
law 5381
subst 5380 25 5 2152 5382
subst 4573 5 25 5383 2152
mp 5335 5379 5384
mp 4148 5327 5385
mp 207 5386 2152
mp 665 5319 5387
mp 5233 5265 5388
= 150 1
imp 5390 5243
spec 125 25 2152
spec 5391 5 5392
mp 120 5393 2152
mp 5229 5389 5394
intro 5395
imp 2310 89
imp 2280 5397
spec 204 17 2152
spec 5398 5 5399
mp 2174 5400 2152
= 4961 1
= 4961 128
subst 770 1 0 2152 2241
refl 2323
law 5405
subst 5403 0 1 5404 5406
subst 5402 25 5 2152 5407
= 1 4961
subst 5409 2323 17 4952 5406
subst 2310 2323 5 5408 5410
mp 37 5401 5411
intro 5412
mp 207 5396 5413
mp 5225 2152 5414
intro 5415
gen 5416
mp 122 5219 5417
intro 5418
dne 5419
intro 5420
intro 5421
gen 5422
gen 5423
gen 5424
mp 1890 5197 5425
intro 5426
imp 4155 4148
spec 1110 17 2152
spec 5428 1 5429
+ 1864 1145
+ 4961 1147
= 5431 5432
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
+ 1845 1112
+ 2323 1114
= 5440 5441
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
= 1123 3959
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 5448 5455
+ 1843 1970
+ 1845 1972
= 5457 5458
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 3692
all 5466
+ 1843 4052
+ 1845 4054
= 5468 5469
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
= 4539 4734
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 5476 5483
all 5484
all 5485
spec 1857 17 2152
spec 5486 1 5487
spec 5467 0 5488
spec 5456 5 5489
+ 142 127
+ 5491 1112
= 5492 1124
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
= 1 2323
refl 2321
law 5501
subst 5500 2321 5 2327 5502
refl 8
law 5504
spec 5098 8 5109
mp 1872 5506 2152
subst 5097 8 8 5505 5507
subst 5499 5 2321 5503 5508
mp 5439 5490 5509
mp 3828 5430 5510
intro 5511
mp 1873 2152 5512
= 5431 1157
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
+ 5491 1114
= 3840 5521
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5499 5528
spec 5107 8 5108
spec 5529 5 5530
+ 142 0
+ 5532 1114
= 3840 5533
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5455 5448
imp 3692 5465
all 5542
imp 5483 5476
all 5544
all 5545
spec 1862 17 2152
spec 5546 1 5547
spec 5543 0 5548
spec 5541 5 5549
spec 4156 1 4157
mp 850 5551 2152
mp 3828 5550 5552
subst 5540 8 8 5505 5553
subst 5499 2321 5 2327 5554
mp 5520 5531 5555
intro 5556
mp 1874 5513 5557
intro 5558
gen 5559
gen 5560
gen 5561
mp 1880 5427 5562
intro 5563
+ 127 394
+ 5565 1970
+ 5220 1972
= 5566 5567
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
+ 142 542
+ 5575 4052
+ 5234 4054
= 5576 5577
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
* 542 17
+ 5565 5585
= 5586 5567
imp 5587 89
all 5588
imp 5589 89
spec 5582 5 2152
spec 5588 1 2152
= 5586 1
+ 17 1113
+ 394 5585
+ 127 5595
= 5596 1
+ 17 1115
+ 127 3684
= 5599 1
* 1 394
+ 5601 1845
+ 5220 1970
= 1 5603
= 5603 1
+ 1845 5601
* 5 542
+ 5220 5607
= 5608 1
+ 5601 127
+ 17 5610
+ 5607 1
+ 127 5612
+ 5607 128
= 5613 5614
+ 142 8
+ 5 143
= 5616 5617
all 5618
spec 34 17 2152
spec 5619 5601 5620
spec 5615 127 5621
+ 127 5601
+ 17 5623
+ 142 5607
+ 127 5625
= 5626 128
+ 1 142
= 143 5628
spec 15 127 2152
spec 5629 5601 5630
refl 5624
law 5632
subst 5627 5623 5610 5631 5633
+ 127 143
= 5221 5635
+ 5279 1
= 5637 5616
all 5638
spec 23 17 2152
spec 5639 127 5640
spec 5636 5601 5641
subst 5609 5624 5611 5634 5642
subst 5609 5611 5602 5622 5643
= 5603 5221
* 1 542
= 1972 5646
spec 66 394 2152
spec 5647 1 5648
refl 1846
law 5650
subst 5645 1114 5601 5649 5651
subst 5605 5606 5602 5644 5652
subst 5604 1846 5602 5653 5651
= 5599 128
= 3684 1
= 3684 143
refl 1115
law 5658
subst 5657 1114 5601 5649 5659
subst 5656 5623 5610 5631 5660
refl 5598
law 5662
subst 5655 1115 5610 5661 5663
subst 5600 5611 5602 5622 5664
subst 5600 5602 1846 5654 5665
= 5596 128
refl 5594
law 5668
subst 5667 1113 1115 2152 5669
subst 5597 5598 1846 5666 5670
* 5 394
+ 5672 1843
= 1 5596
+ 5672 142
+ 17 5675
* 17 542
+ 5677 1
+ 127 5678
+ 5677 128
= 5679 5680
spec 5619 5672 5620
spec 5681 142 5682
= 5595 1
+ 142 5672
+ 1 394
= 5274 5686
spec 15 142 2152
spec 5687 5672 5688
= 5595 5274
spec 5647 5 5648
refl 1113
law 5692
subst 5690 1112 5672 5691 5693
subst 5684 5685 5675 5689 5694
subst 5667 1113 5675 5695 5669
subst 5597 5676 5673 5683 5696
subst 5674 5594 5673 5697 5669
+ 1843 5672
+ 5565 5677
= 5700 1
+ 17 5685
+ 394 5677
+ 127 5703
= 5704 128
refl 5702
law 5706
subst 5705 5685 5675 5689 5707
+ 5565 1
+ 127 5274
= 5709 5710
spec 5639 142 5640
spec 5711 5672 5712
subst 5701 5702 5676 5708 5713
subst 5701 5676 5673 5683 5714
= 5586 5709
refl 1844
law 5717
subst 5716 1112 5672 5691 5718
subst 5593 5699 5673 5715 5719
subst 5593 5673 5594 5698 5720
subst 5593 5594 1846 5671 5721
mp 1847 5592 5722
intro 5723
mp 5590 5591 5724
intro 5725
mp 5584 2152 5726
intro 5727
gen 5728
mp 1118 2152 5729
intro 5730
dne 5731
mp 5574 2152 5732
intro 5733
gen 5734
mp 1121 2152 5735
intro 5736
dne 5737
intro 5738
gen 5739
gen 5740
gen 5741
gen 5742
mp 1863 5564 5743
intro 5744
= 5595 1973
imp 5746 89
all 5747
imp 5748 89
spec 4683 5 2152
spec 5747 1 2152
= 5594 5598
+ 1 5595
+ 1 3684
= 5753 5754
= 5595 3684
imp 5755 5756
* 549 127
+ 542 5758
+ 1 5759
= 5760 13
= 5759 5
imp 5761 5762
all 5763
spec 46 1113 2152
spec 5764 1115 5765
spec 5757 17 5766
= 1 5599
subst 5768 5598 5602 5665 5663
subst 5605 5602 5598 5769 5653
subst 5593 1846 5598 5770 2152
= 1 5586
subst 5772 1844 5673 5720 5718
subst 5597 5673 1844 5773 5697
subst 5597 1844 5598 5771 5774
mp 5752 5767 5775
mp 1116 5751 5776
intro 5777
mp 5749 5750 5778
intro 5779
mp 4685 2152 5780
intro 5781
gen 5782
mp 1849 2152 5783
intro 5784
dne 5785
mp 1980 2152 5786
intro 5787
gen 5788
mp 1852 2152 5789
intro 5790
dne 5791
intro 5792
gen 5793
gen 5794
gen 5795
gen 5796
mp 1858 5745 5797
intro 5798
= 8 51
imp 5800 89
all 5801
imp 5802 89
spec 228 51 2601
spec 281 51 2607
mp 1835 2152 2152
intro 5806
intro 5807
mp 1837 2152 5808
intro 5809
dne 5810
spec 250 51 2152
mp 1822 5811 5812
mp 1826 2152 2152
intro 5814
intro 5815
mp 1833 5813 5816
intro 5817
dne 5818
mp 1826 5805 5819
mp 5803 5804 5820
spec 4453 1 4454
spec 112 1 2152
mp 112 5822 5823
subst 206 0 1 2152 4227
mp 206 2152 5825
intro 5826
mp 2226 5824 5827
mp 259 5821 5828
intro 5829
intro 5830
gen 5831
gen 5832
mp 1842 5799 5833
intro 5834
imp 409 1815
all 5836
all 5837
= 7 6
imp 5839 89
all 5840
imp 5841 89
= 7 183
imp 5843 89
all 5844
imp 5845 89
imp 5846 1815
spec 5837 208 2152
spec 5847 1 5848
spec 107 208 2152
mp 5842 5849 5850
gen 5851
intro 5852
all 5847
imp 5837 5854
all 5855
= 7 0
imp 5857 89
all 5858
imp 5859 89
imp 5860 1815
all 5861
ind 5837
spec 196 1 2152
= 184 0
imp 5865 89
all 5866
imp 5867 89
imp 112 201
imp 5868 5869
spec 5122 0 5123
spec 5870 1 5871
mp 5860 5872 2152
mp 112 5873 5823
mp 195 5864 5874
intro 5875
dne 5876
intro 5877
gen 5878
mp 5862 5863 5879
spec 1728 1 2152
imp 2177 966
imp 259 5882
spec 225 51 2152
spec 5883 1 5884
mp 259 5885 5828
refl 51
law 5887
subst 757 51 1 2152 5888
mp 757 2152 5889
intro 5890
mp 2177 5886 5891
mp 966 5881 5892
mp 1659 5893 2152
imp 972 1766
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 453 1815
spec 5900 1 2152
mp 409 5901 2152
mp 966 2180 2152
mp 2176 5903 2242
intro 5904
mp 758 5902 5905
imp 527 89
imp 972 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
spec 5910 1 2152
imp 850 846
imp 2029 5914
spec 854 1 2152
spec 853 5 5916
spec 5915 17 5917
mp 298 5918 2152
mp 2029 5919 2152
mp 446 2435 5920
intro 5921
mp 5896 5913 5922
intro 5923
intro 5924
mp 298 5925 2432
intro 5926
mp 972 5927 2440
intro 5928
mp 1811 5929 2152
mp 5912 2152 5930
intro 5931
gen 5932
mp 1813 5906 5933
intro 5934
dne 5935
intro 5936
mp 1719 2152 3798
intro 5938
dne 5939
mp 409 5937 5940
intro 5941
mp 1719 2152 2637
intro 5943
dne 5944
mp 966 5942 5945
intro 5946
mp 1720 2152 2152
intro 5948
intro 5949
mp 1722 2152 5950
intro 5951
dne 5952
mp 1720 5947 5953
intro 5954
mp 1722 2152 2429
intro 5956
dne 5957
mp 298 5955 5958
intro 5959
mp 1723 5960 2152
mp 5899 2152 5961
intro 5962
gen 5963
mp 1725 5894 5964
intro 5965
dne 5966
mp 1814 2152 5967
intro 5968
imp 92 89
imp 972 5970
imp 5971 89
spec 1812 1 2152
spec 92 1 2152
mp 92 2435 5974
intro 5975
mp 5972 5973 5976
intro 5977
mp 1814 2152 5978
intro 5979
mp 1659 5969 5980
intro 5981
dne 5982
mp 1814 2152 5983
intro 5984
imp 1789 2109
imp 5986 89
spec 1812 747 2152
mp 1789 2152 2152
spec 102 747 2152
subst 1582 0 1 5404 5990
mp 1582 5989 5991
intro 5992
mp 5987 5988 5993
intro 5994
mp 1814 2152 5995
intro 5996
mp 207 5985 5997
intro 5998
dne 5999
intro 6000
intro 6001
imp 1209 1815
spec 6003 1 2152
imp 136 201
imp 1904 6005
spec 5122 5 5123
spec 6006 17 6007
mp 409 6008 2152
= 695 6
imp 6010 89
all 6011
imp 6012 89
imp 6013 136
spec 282 5 2152
spec 6014 17 6015
mp 616 6016 2152
mp 405 6009 6017
mp 453 6004 6018
intro 6019
gen 6020
mp 5837 6002 6021
intro 6022
gen 6023
intro 6024
gen 6025
mp 5856 5880 6026
mp 5838 5853 6027
mp 1816 5835 6028
intro 6029
mp 771 2152 2152
intro 6031
intro 6032
mp 773 2152 6033
intro 6034
dne 6035
= 128 51
imp 6037 89
all 6038
imp 6039 89
imp 393 2310
imp 665 6041
spec 229 17 2152
spec 6042 51 6043
= 695 747
imp 6045 89
all 6046
imp 6047 89
= 592 6
imp 6049 89
all 6050
imp 6051 89
imp 6052 665
spec 282 17 2152
spec 6053 51 6054
= 183 747
= 313 1
imp 6057 2280
spec 125 183 2152
spec 6058 747 6059
= 313 1573
imp 6061 89
all 6062
imp 6063 89
imp 6064 6056
imp 6056 6064
imp 6066 89
imp 6065 6067
spec 1795 183 2152
mp 765 6069 2152
mp 6065 2152 2152
intro 6071
intro 6072
mp 6068 6070 6073
intro 6074
dne 6075
= 591 1573
imp 6077 89
all 6078
imp 6079 89
+ 208 208
= 313 6081
spec 6078 208 2152
= 591 1
s 1799
= 2989 1
+ 51 1573
+ 51 6087
+ 6 6
= 1 6089
= 6089 1
+ 246 246
= 3032 1
+ 1 246
+ 51 6094
= 3036 246
+ 5 246
= 6097 2505
spec 34 1 2152
spec 33 51 6099
spec 6098 1 6100
refl 6095
law 6102
subst 6096 6094 6087 6101 6103
spec 2507 1 2508
spec 2506 246 6105
subst 6093 6095 6088 6104 6106
+ 246 208
+ 2312 6
= 6109 2504
= 6 1
spec 15 1 2152
spec 14 51 6112
= 1 2309
= 2309 1
s 4241
= 2322 208
add0 1
law 6118
refl 6116
law 6120
subst 6117 4241 1 6119 6121
addS 1 0
law 6123
subst 6115 6116 208 6122 6124
refl 2511
law 6126
subst 6114 2511 208 6125 6127
subst 6111 2511 246 6113 6128
refl 6108
law 6130
subst 6110 208 246 6129 6131
+ 1 6
= 6089 6133
refl 6081
law 6135
subst 6134 208 246 6129 6136
subst 6091 6108 6092 6132 6137
subst 6091 6092 6088 6107 6138
subst 6090 6081 6088 6139 6136
+ 6087 51
= 3122 1
+ 1573 51
+ 51 6143
= 3128 246
= 3127 1
+ 1 2511
= 3133 8
refl 6147
law 6149
subst 6148 2511 246 6113 6150
+ 3023 1
+ 5 8
= 6152 6153
spec 23 1 2152
spec 22 1 6155
spec 6154 51 6156
subst 6146 6147 6094 6151 6157
subst 6146 6094 6087 6101 6158
refl 6144
law 6160
subst 6145 6143 6087 6159 6161
+ 3024 1
+ 51 6152
= 6163 6164
spec 2507 1573 2508
spec 6165 51 6166
subst 6142 6144 6088 6162 6167
s 6087
= 1 3122
+ 6087 0
s 6171
= 3161 208
add0 6087
law 6174
refl 6172
law 6176
subst 6173 6171 6087 6175 6177
addS 6087 0
law 6179
subst 6142 6172 6169 6178 6180
refl 6141
law 6182
subst 6170 6141 6169 6181 6183
= 2989 208
= 2085 1
= 2085 2511
= 3179 1
= 3182 1
+ 1 55
= 3185 8
spec 56 1 2152
refl 6190
law 6193
subst 6191 55 1 6192 6194
+ 1 3067
= 3182 6196
refl 2531
law 6198
subst 6197 55 1 6192 6199
subst 6189 6190 1573 6195 6200
spec 2532 1 2538
subst 6188 2531 1573 6201 6202
= 2084 64
subst 6204 747 2496 2557 3363
subst 3283 2530 1573 6203 6205
refl 1799
law 6207
subst 6187 1578 1573 6206 6208
subst 6186 6143 6087 6159 6209
refl 6085
law 6211
subst 6185 1799 6087 6210 6212
subst 6086 6169 6141 6184 6213
subst 6086 6141 6088 6168 6214
subst 6086 6088 6081 6140 6215
= 591 208
refl 313
law 6218
subst 6217 127 1799 2152 6219
subst 6084 6085 6081 6216 6220
mp 6082 6083 6221
intro 6222
mp 6080 2152 6223
intro 6224
gen 6225
mp 1802 2152 6226
intro 6227
dne 6228
mp 6064 6076 6229
mp 6056 6060 6230
mp 6048 6055 6231
mp 6040 6044 6232
= 748 6
imp 6234 89
all 6235
imp 6236 89
imp 6237 259
spec 282 51 2152
spec 6238 17 6239
= 747 183
= 747 1
imp 6242 966
spec 125 747 2152
spec 6243 183 6244
refl 183
law 6246
subst 759 183 747 6230 6247
mp 6241 6245 6248
mp 752 6240 6249
mp 523 6233 6250
mp 1797 2152 6251
intro 6252
mp 769 6036 6253
intro 6254
intro 6255
intro 6256
gen 6257
gen 6258
gen 6259
mp 1809 6030 6260
intro 6261
= 747 51
imp 6263 89
mp 969 2152 2152
intro 6265
intro 6266
mp 971 2152 6267
intro 6268
dne 6269
spec 968 747 6270
mp 1582 6271 3557
= 51 747
spec 2178 747 2179
mp 1778 2152 2152
intro 6275
intro 6276
mp 1788 2152 6277
intro 6278
dne 6279
mp 1778 6274 6280
subst 1783 747 51 2152 3563
mp 6273 6281 6282
intro 6283
mp 6264 6272 6284
subst 1783 747 1 6285 3563
intro 6286
mp 1790 2152 6287
subst 770 1 747 2152 2241
= 747 2496
= 747 1573
imp 6291 89
spec 6292 51 2152
mp 6290 6293 2557
intro 6294
subst 1577 747 1 6289 6295
intro 6296
mp 1791 6288 6297
intro 6298
intro 6299
gen 6300
mp 1796 6262 6301
intro 6302
imp 1782 89
imp 5803 6304
imp 966 6305
all 6306
* 747 747
= 2128 6308
imp 6309 89
all 6310
imp 6311 89
= 2128 1609
imp 6313 89
all 6314
imp 6315 89
imp 219 6304
imp 966 6317
all 6318
imp 6319 1789
imp 6316 6320
imp 1778 6321
spec 1773 747 2152
spec 6322 51 6323
+ 747 0
= 6325 747
spec 1776 0 2152
= 6325 1
= 6325 4241
refl 6325
law 6330
subst 6329 747 2496 2557 6331
subst 6328 2570 2496 2574 6332
subst 6328 2496 747 3564 6333
mp 6326 6327 6334
intro 6335
mp 1778 6324 6336
+ 2112 51
= 6338 6308
spec 6310 51 2152
= 6338 1
+ 51 2497
= 1 6308
= 6308 1
* 2496 2496
= 6345 1
+ 2496 2496
spec 2503 2496 2509
* 51 2496
+ 6349 6349
= 6350 1
+ 2496 6349
= 6352 2501
= 6349 1
spec 3087 51 3093
subst 6354 2516 2496 2529 6355
refl 6352
law 6357
subst 6353 6349 2496 6356 6358
+ 1 6349
= 6350 6360
refl 6350
law 6362
subst 6361 6349 2496 6356 6363
subst 6351 6352 6347 6359 6364
spec 2532 2496 2538
subst 6346 6350 6347 6365 6366
subst 6346 6347 6342 6348 6367
* 2496 747
= 6369 2530
refl 6369
law 6371
subst 6370 747 2496 2557 6372
* 1 747
= 6308 6374
refl 6308
law 6376
subst 6375 747 2496 2557 6377
subst 6344 6369 6345 6373 6378
subst 6344 6345 6342 6368 6379
subst 6343 6308 6342 6380 6377
+ 2497 51
= 6382 1
+ 51 2500
= 6384 246
refl 6384
law 6386
subst 6385 2500 2497 2510 6387
+ 2497 1
+ 51 2501
= 6389 6390
spec 2507 2496 2508
spec 6391 51 6392
subst 6383 6384 6342 6388 6393
= 6338 2511
refl 6338
law 6396
subst 6395 2112 2497 2587 6397
subst 6341 6382 6342 6394 6398
subst 6341 6342 6308 6381 6399
mp 6339 6340 6400
intro 6401
mp 6312 6337 6402
= 748 51
imp 6404 89
all 6405
imp 6406 89
spec 196 51 2152
imp 123 966
imp 979 6409
all 6410
spec 140 747 2152
spec 6411 1 6412
spec 6410 51 6413
mp 966 6414 2152
mp 5803 6415 2152
mp 6407 6408 6416
intro 6417
intro 6418
intro 6419
gen 6420
mp 6307 6403 6421
mp 1789 6303 6422
intro 6423
= 1615 142
imp 6425 89
all 6426
imp 6427 89
= 592 1609
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 6428 6433
imp 6434 89
imp 6435 123
all 6436
imp 6437 1766
imp 966 6438
all 6439
imp 6440 89
imp 979 6441
imp 6442 89
imp 986 6443
imp 6443 986
imp 6445 89
imp 6444 6446
spec 1764 5 2152
mp 6445 2152 2152
intro 6449
intro 6450
mp 6447 6448 6451
intro 6452
dne 6453
mp 979 2152 2152
imp 294 5907
imp 966 6456
spec 6457 1 2152
mp 966 6458 2152
imp 3251 89
imp 6460 294
spec 1605 5 2152
spec 6461 1 6462
imp 6435 89
all 6464
spec 1655 17 2152
= 592 142
imp 6467 89
all 6468
imp 6469 89
spec 196 127 2152
* 313 313
+ 6472 1
= 6473 142
imp 6474 89
all 6475
imp 6476 89
= 592 6472
imp 6478 89
all 6479
imp 6480 89
* 591 591
= 2250 6482
imp 6483 89
all 6484
imp 6485 89
+ 6482 1
= 6487 5
imp 6488 89
all 6489
imp 6490 89
imp 6491 2258
imp 6486 6492
* 183 183
spec 2273 6494 2274
spec 6493 127 6495
mp 6481 6496 2152
= 6473 369
imp 6498 89
all 6499
imp 6500 89
= 6487 1730
imp 6502 89
all 6503
imp 6504 89
= 1731 5
imp 6506 89
all 6507
imp 6508 89
imp 6509 6491
imp 6505 6510
* 593 593
+ 6512 1
= 6513 17
imp 6514 89
all 6515
imp 6516 89
= 6513 5
imp 6518 89
all 6519
imp 6520 89
imp 123 6521
imp 6517 6522
all 6523
* 1 1
spec 140 6494 2152
spec 6524 6525 6526
spec 6511 127 6527
= 6487 69
imp 6529 89
all 6530
imp 6531 89
imp 2280 6532
imp 2249 6533
* 593 17
+ 6535 1
= 6536 163
imp 6537 89
all 6538
imp 6539 89
imp 123 6540
imp 2254 6541
all 6542
= 2262 127
imp 6544 89
all 6545
imp 6546 89
* 2261 17
+ 6548 1
= 6549 163
imp 6550 89
all 6551
imp 6552 89
imp 123 6553
imp 6547 6554
all 6555
all 6556
spec 172 183 2152
spec 6557 1 6558
spec 6543 183 6559
spec 6534 1 6560
imp 136 2280
imp 1673 6562
all 2286
spec 140 183 2152
spec 6564 5 6565
spec 6563 1 6566
mp 2174 6567 2152
= 1615 394
imp 6569 89
all 6570
imp 6571 89
= 2250 1609
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
imp 6572 6577
imp 6578 89
imp 6579 136
spec 6580 1 2152
mp 6435 6581 2152
mp 123 6568 6582
mp 3251 6561 6583
mp 3251 6584 6583
mp 6501 6528 6585
mp 6428 2152 2152
intro 6587
intro 6588
mp 6434 2152 6589
intro 6590
dne 6591
mp 6428 6586 6592
mp 6477 6497 6593
mp 6470 6471 6594
mp 89 2152 6595
intro 6596
gen 6597
mp 6465 6466 6598
intro 6599
dne 6600
intro 6601
mp 1603 6463 6602
mp 219 6459 6603
mp 446 6604 2152
intro 6605
intro 6606
intro 6607
gen 6608
mp 6440 6455 6609
intro 6610
mp 6443 6454 6611
intro 6612
intro 6613
intro 6614
gen 6615
gen 6616
mp 1774 6424 6617
intro 6618
mp 966 2152 2640
imp 1746 89
all 6621
spec 1655 5 2152
imp 3251 1659
imp 1443 6624
imp 850 6625
spec 1668 5 2152
spec 6626 17 6627
mp 2029 6628 2152
mp 979 6629 2152
= 695 183
imp 6631 89
all 6632
imp 6633 89
imp 201 3251
imp 6634 6635
spec 5063 208 5064
spec 6636 17 6637
imp 136 6013
spec 190 5 2152
spec 6639 1 6640
imp 6435 136
spec 6642 1 2152
mp 1746 6643 2152
mp 123 6641 6644
mp 188 6638 6645
imp 6435 1209
spec 1698 17 2152
mp 1443 2152 2152
intro 6649
intro 6650
mp 1448 2152 6651
intro 6652
dne 6653
mp 1443 6648 6654
spec 6647 1 6655
mp 1746 6656 2152
mp 453 6646 6657
mp 1904 6630 6658
mp 1449 6659 2152
mp 89 2152 6660
intro 6661
gen 6662
mp 6622 6623 6663
intro 6664
dne 6665
intro 6666
intro 6667
intro 6668
gen 6669
mp 1756 6620 6670
intro 6671
intro 6672
mp 1760 2152 6673
mp 966 5881 2152
mp 1659 6675 2152
imp 6579 123
all 6677
imp 6678 5907
imp 966 6679
spec 6680 1 2152
spec 1716 1 2152
spec 1715 17 6682
= 64 17
spec 444 5 2152
* 5 17
= 6686 1
= 1 69
= 70 3198
spec 66 5 2152
spec 6689 1 6690
refl 59
law 6692
subst 6688 59 64 6691 6693
subst 6687 59 17 2152 6694
mp 6684 6685 6695
intro 6696
mp 446 6683 6697
spec 2367 17 2372
mp 1822 6699 2374
mp 1443 6700 2152
mp 523 2405 6701
mp 2404 6702 2409
intro 6703
mp 1341 6698 6704
mp 206 6705 5825
intro 6706
mp 2226 5824 6707
mp 259 5885 6708
imp 3251 1254
spec 204 5 2152
spec 6710 17 6711
mp 1904 6712 2152
= 70 17
spec 53 5 2152
subst 6714 51 1 2242 6715
subst 6688 59 5 6716 6693
subst 1253 59 17 2152 6717
mp 1291 6713 6718
intro 6719
mp 757 6720 5889
intro 6721
mp 2177 6709 6722
mp 966 6681 6723
= 1731 142
imp 6725 89
all 6726
imp 6727 89
* 127 127
+ 6729 1
= 6730 394
imp 6731 89
all 6732
imp 6733 89
imp 6734 6580
= 1731 542
imp 6736 89
all 6737
imp 6738 89
= 1615 542
imp 6740 89
all 6741
imp 6742 89
= 2262 1609
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
imp 6743 6748
imp 6749 89
imp 6750 123
imp 6739 6751
all 6752
spec 1750 127 2152
spec 6753 5 6754
spec 6735 1 6755
all 1212
imp 6757 89
= 1731 378
imp 6759 89
all 6760
imp 6761 89
= 6730 1237
imp 6763 89
all 6764
imp 6765 89
+ 1237 1
= 6767 5
imp 6768 89
all 6769
imp 6770 89
= 6730 5
imp 6772 89
all 6773
imp 6774 89
imp 6771 6775
imp 6766 6776
* 142 142
+ 6778 1
= 6779 17
imp 6780 89
all 6781
imp 6782 89
= 6779 5
imp 6784 89
all 6785
imp 6786 89
imp 123 6787
imp 6783 6788
all 6789
spec 140 369 2152
spec 6790 69 6791
spec 6777 127 6792
= 25 17
imp 6794 89
all 6795
imp 6796 89
= 128 142
imp 6798 89
all 6799
imp 6800 89
= 6730 1145
imp 6802 89
all 6803
imp 6804 89
imp 136 6805
imp 6801 6806
= 143 394
imp 6808 89
all 6809
imp 6810 89
= 162 1112
imp 6812 89
all 6813
imp 6814 89
imp 123 6815
imp 6811 6816
all 6817
= 5274 127
imp 6819 89
all 6820
imp 6821 89
+ 4289 1
= 6823 163
imp 6824 89
all 6825
imp 6826 89
imp 123 6827
imp 6822 6828
all 6829
all 6830
spec 172 5 2152
spec 6831 17 6832
spec 6818 5 6833
spec 6807 5 6834
imp 132 89
imp 665 89
imp 6837 393
spec 221 17 2152
spec 6838 5 6839
mp 6836 6840 2152
mp 405 6835 6841
spec 107 5 2152
mp 6797 6842 6843
mp 6762 6793 6844
= 69 127
= 378 1
imp 6847 6771
spec 125 69 2152
spec 6848 127 6849
mp 6846 6850 2152
mp 6758 6845 6851
mp 6728 6756 6852
mp 6435 6853 2152
intro 6854
gen 6855
mp 6437 6724 6856
mp 446 6857 6697
mp 89 2152 6858
intro 6859
all 6642
spec 6680 5 2152
mp 979 6862 2152
= 6730 142
imp 6864 89
all 6865
imp 6866 89
= 6779 394
imp 6868 89
all 6869
imp 6870 89
imp 6579 665
imp 6871 6872
spec 6753 17 6754
spec 6873 1 6874
= 6730 378
imp 6876 89
all 6877
imp 6878 89
= 6779 1237
imp 6880 89
all 6881
imp 6882 89
imp 6771 6787
imp 6883 6884
* 394 394
+ 6886 1
= 6887 17
imp 6888 89
all 6889
imp 6890 89
= 6887 5
imp 6892 89
all 6893
imp 6894 89
imp 123 6895
imp 6891 6896
all 6897
spec 140 1730 2152
spec 6898 69 6899
spec 6885 127 6900
= 6779 1145
imp 6902 89
all 6903
imp 6904 89
imp 665 6905
imp 5273 6906
= 6823 1112
imp 6908 89
all 6909
imp 6910 89
imp 123 6911
imp 5289 6912
all 6913
+ 5585 1
= 6915 163
imp 6916 89
all 6917
imp 6918 89
imp 123 6919
imp 5303 6920
all 6921
all 6922
spec 172 17 2152
spec 6923 17 6924
spec 6914 17 6925
spec 6907 5 6926
mp 5269 6927 5318
mp 132 6928 2152
mp 6879 6901 6929
mp 6758 6930 6851
mp 6867 6875 6931
mp 6435 6932 2152
intro 6933
gen 6934
mp 6861 6863 6935
mp 2029 6936 2152
mp 89 2152 6937
intro 6938
mp 215 6860 6939
intro 6940
dne 6941
mp 89 2152 6942
intro 6943
gen 6944
mp 297 2152 6945
intro 6946
dne 6947
intro 6948
mp 409 6949 5940
intro 6950
mp 966 6951 5945
intro 6952
mp 1720 6953 5953
intro 6954
mp 298 6955 5958
intro 6956
mp 1723 6957 2152
mp 89 2152 6958
intro 6959
gen 6960
mp 1725 6676 6961
intro 6962
dne 6963
intro 6964
dne 6965
intro 6966
mp 1756 2152 2152
intro 6968
intro 6969
mp 1758 2152 6970
intro 6971
dne 6972
mp 1756 6967 6973
intro 6974
mp 1758 2152 2637
intro 6976
dne 6977
mp 966 6975 6978
intro 6979
mp 1759 6980 2152
intro 6981
mp 1761 6674 6982
intro 6983
gen 6984
mp 1765 6619 6985
intro 6986
spec 1605 1 2152
spec 1604 5 6988
= 695 127
imp 6990 89
all 6991
imp 6992 89
spec 196 17 2152
+ 1609 1
= 6995 127
imp 6996 89
all 6997
imp 6998 89
= 592 6494
imp 7000 89
all 7001
imp 7002 89
+ 6494 1
= 7004 5
imp 7005 89
all 7006
imp 7007 89
imp 7008 2280
imp 7003 7009
* 208 208
spec 6564 7011 6565
spec 7010 17 7012
mp 1743 2152 2152
intro 7014
intro 7015
mp 1745 2152 7016
intro 7017
dne 7018
mp 1743 7013 7019
= 6995 1730
imp 7021 89
all 7022
imp 7023 89
= 7004 6729
imp 7025 89
all 7026
imp 7027 89
imp 6775 7008
imp 7028 7029
= 6473 17
imp 7031 89
all 7032
imp 7033 89
= 6473 5
imp 7035 89
all 7036
imp 7037 89
imp 123 7038
imp 7034 7039
all 7040
spec 140 7011 2152
spec 7041 369 7042
spec 7030 17 7043
= 7004 163
imp 7045 89
all 7046
imp 7047 89
imp 201 7048
imp 1904 7049
* 313 17
+ 7051 1
= 7052 1145
imp 7053 89
all 7054
imp 7055 89
imp 123 7056
imp 3945 7057
all 7058
* 591 17
+ 7060 1
= 7061 163
imp 7062 89
all 7063
imp 7064 89
imp 123 7065
imp 1673 7066
all 7067
all 7068
spec 172 208 2152
spec 7069 5 7070
spec 7059 208 7071
spec 7050 5 7072
mp 409 7073 2152
mp 409 7074 2152
mp 7024 7044 7075
mp 1735 7076 2152
mp 6999 7020 7077
mp 6993 6994 7078
intro 7079
mp 1718 6989 7080
intro 7081
intro 7082
gen 7083
gen 7084
gen 7085
mp 1751 6987 7086
intro 7087
spec 1711 1 2152
mp 966 7089 2152
mp 1659 7090 2152
imp 453 89
imp 966 7092
imp 7093 89
imp 7094 89
imp 446 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
spec 7098 1 2152
spec 1715 5 6682
mp 298 7102 2152
mp 979 2375 2152
mp 255 2229 7104
mp 2224 7105 2233
intro 7106
mp 1713 7103 7107
mp 206 7108 5825
intro 7109
mp 2226 5824 7110
mp 259 5885 7111
mp 2177 7112 5891
mp 966 2152 7113
spec 224 5 2613
mp 1713 2365 7107
mp 219 7115 7116
mp 1700 7117 2152
mp 409 7114 7118
intro 7119
mp 1720 2427 7120
intro 7121
mp 1723 7101 7122
intro 7123
intro 7124
mp 1700 2152 2152
intro 7126
intro 7127
mp 1702 2152 7128
intro 7129
dne 7130
mp 1700 7125 7131
intro 7132
mp 758 2152 2152
intro 7134
intro 7135
mp 1702 2152 7136
intro 7137
dne 7138
mp 758 7133 7139
intro 7140
mp 1703 2152 2152
intro 7142
intro 7143
mp 1705 2152 7144
intro 7145
dne 7146
mp 1703 7141 7147
intro 7148
mp 1705 2152 2429
intro 7150
dne 7151
mp 298 7149 7152
intro 7153
mp 1706 7154 2152
mp 7100 2152 7155
intro 7156
gen 7157
mp 1708 7091 7158
intro 7159
dne 7160
intro 7161
intro 7162
gen 7163
mp 1729 7088 7164
intro 7165
spec 951 1 2152
subst 298 5 0 2152 2152
mp 950 7167 7168
mp 206 2152 7169
intro 7170
intro 7171
intro 7172
gen 7173
gen 7174
mp 1717 7166 7175
intro 7176
imp 980 89
imp 7178 89
imp 758 7179
imp 7180 89
imp 7181 89
imp 446 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
spec 7185 1 2152
mp 1700 7134 2152
intro 7189
mp 1703 2427 7190
intro 7191
mp 1706 7188 7192
intro 7193
mp 7187 2152 7194
intro 7195
dne 7196
intro 7197
intro 7198
gen 7199
mp 969 2635 7200
intro 7201
mp 972 2152 7202
intro 7203
dne 7204
intro 7205
intro 7206
gen 7207
mp 1712 7177 7208
intro 7209
imp 1746 453
imp 1443 7211
spec 1695 5 2152
spec 7212 1 7213
mp 979 7214 2152
mp 1634 7215 2152
intro 7216
gen 7217
intro 7218
gen 7219
mp 1699 7210 7220
intro 7221
= 1731 17
imp 7223 89
all 7224
imp 7225 89
= 184 1730
imp 7227 89
all 7228
imp 7229 89
= 695 6729
imp 7231 89
all 7232
imp 7233 89
imp 6775 3251
imp 7234 7235
spec 5063 369 5064
spec 7236 5 7237
spec 1691 5 2152
mp 979 7239 2152
mp 7230 7238 7240
= 1731 369
imp 7242 89
all 7243
imp 7244 89
= 6730 1730
imp 7246 89
all 7247
imp 7248 89
imp 6509 6775
imp 7249 7250
spec 6790 6525 6791
spec 7251 5 7252
= 6730 69
imp 7254 89
all 7255
imp 7256 89
imp 136 7257
imp 132 7258
spec 6831 1 6832
spec 170 5 7260
spec 7259 1 7261
mp 123 7262 2152
mp 123 7263 2152
mp 7245 7253 7264
mp 1627 2152 2152
intro 7266
intro 7267
mp 1633 2152 7268
intro 7269
dne 7270
mp 1627 7265 7271
mp 7226 7241 7272
mp 5146 5147 7273
intro 7274
mp 215 5184 7275
intro 7276
intro 7277
gen 7278
gen 7279
mp 1696 7222 7280
intro 7281
s 3067
+ 7283 1
= 7284 369
imp 7285 89
all 7286
imp 7287 89
= 7 7283
imp 7289 89
all 7290
imp 7291 89
s 3069
= 184 7293
imp 7294 89
all 7295
imp 7296 89
+ 7293 1
= 7298 5
imp 7299 89
all 7300
imp 7301 89
imp 7302 201
imp 7297 7303
s 55
spec 5122 7305 5123
spec 7304 6525 7306
= 208 7305
imp 6111 201
spec 125 208 2152
spec 7309 7305 7310
= 1 7283
= 7283 1
= 7283 208
refl 7305
law 7315
subst 7314 55 1 6192 7316
subst 7313 208 2511 6128 7317
subst 7313 2511 246 6113 7318
subst 7312 7305 246 7319 7316
subst 6111 246 7305 7320 6129
mp 7308 7311 7321
mp 7292 7307 7322
= 7298 1730
imp 7324 89
all 7325
imp 7326 89
imp 6509 7302
imp 7327 7328
+ 781 1
= 7330 17
imp 7331 89
all 7332
imp 7333 89
= 7330 5
imp 7335 89
all 7336
imp 7337 89
imp 123 7338
imp 7334 7339
all 7340
spec 140 7305 2152
spec 7341 6525 7342
spec 7329 6525 7343
= 7298 69
imp 7345 89
all 7346
imp 7347 89
imp 123 7348
imp 255 7349
imp 979 7350
= 7298 163
imp 7352 89
all 7353
imp 7354 89
imp 123 7355
imp 255 7356
imp 1443 7357
all 7358
all 7359
spec 1685 51 2152
spec 7360 1 7361
spec 7359 1 7362
spec 7351 1 7363
mp 966 7364 2152
spec 2367 1 2372
mp 1822 7366 2374
mp 966 7367 2152
mp 259 7365 7368
spec 107 1 2152
mp 107 7369 7370
mp 7288 7344 7371
= 6525 6525
= 369 1
imp 7374 6509
spec 125 6525 2152
spec 7375 6525 7376
refl 6525
law 7378
mp 7373 7377 7379
mp 1619 7372 7380
mp 7288 7323 7381
intro 7382
gen 7383
mp 1692 7282 7384
intro 7385
= 1675 7060
imp 7387 89
all 7388
imp 7389 89
* 394 127
s 7391
+ 7392 1
* 593 127
= 7393 7394
imp 7395 89
all 7396
imp 7397 89
+ 7394 1
= 7399 5
imp 7400 89
all 7401
imp 7402 89
= 7393 5
imp 7404 89
all 7405
imp 7406 89
imp 7403 7407
imp 7398 7408
* 542 142
s 7410
+ 7411 1
= 7412 17
imp 7413 89
all 7414
imp 7415 89
= 7412 5
imp 7417 89
all 7418
imp 7419 89
imp 123 7420
imp 7416 7421
all 7422
* 313 5
s 163
spec 140 7425 2152
spec 7423 7424 7426
spec 7409 70 7427
+ 161 51
+ 7429 1
= 7430 7060
imp 7431 89
all 7432
imp 7433 89
= 1675 7429
imp 7435 89
all 7436
imp 7437 89
+ 7391 51
= 7393 7439
imp 7440 89
all 7441
imp 7442 89
+ 7439 1
= 7444 5
imp 7445 89
all 7446
imp 7447 89
imp 7448 7407
imp 7443 7449
+ 163 51
spec 7423 7451 7426
spec 7450 7424 7452
= 7425 7451
= 1674 1
imp 7455 7407
spec 125 7425 2152
spec 7456 7451 7457
* 5 127
+ 51 7459
= 1 7429
= 7429 1
+ 7459 51
+ 1373 1
+ 1 1373
= 7464 7465
spec 15 7459 2152
spec 7466 51 7467
= 7429 2511
* 1 142
= 1147 7470
spec 66 127 2152
spec 7471 5 7472
refl 7451
law 7474
subst 7469 163 7459 7473 7475
subst 7462 7463 7460 7468 7476
subst 7461 7451 7460 7477 7475
s 7459
+ 1373 51
= 1 7480
= 7480 1
+ 7459 0
s 7483
+ 1373 0
s 7485
= 7486 208
add0 7459
law 7488
refl 7484
law 7490
subst 7487 7483 7459 7489 7491
addS 7459 0
law 7493
subst 7482 7484 7479 7492 7494
refl 7463
law 7496
subst 7481 7463 7479 7495 7497
= 1674 208
refl 7425
law 7500
subst 7499 163 7459 7473 7501
subst 7455 7479 7463 7498 7502
subst 7455 7463 7460 7468 7503
subst 7455 7460 7451 7478 7504
mp 7454 7458 7505
mp 7438 7453 7506
+ 161 17
+ 7508 1
= 7509 7060
imp 7510 89
all 7511
imp 7512 89
= 7430 7508
imp 7514 89
all 7515
imp 7516 89
+ 7391 127
= 7444 7518
imp 7519 89
all 7520
imp 7521 89
+ 7518 1
= 7523 5
imp 7524 89
all 7525
imp 7526 89
imp 7527 7448
imp 7522 7528
+ 7410 51
+ 7530 1
= 7531 17
imp 7532 89
all 7533
imp 7534 89
= 7531 5
imp 7536 89
all 7537
imp 7538 89
imp 123 7539
imp 7535 7540
all 7541
+ 163 5
spec 140 7451 2152
spec 7542 7543 7544
spec 7529 7424 7545
= 162 161
imp 7547 89
all 7548
imp 7549 89
+ 7391 1
= 7551 7391
imp 7552 89
all 7553
imp 7554 89
+ 7391 5
= 7444 7556
imp 7557 89
all 7558
imp 7559 89
imp 259 7560
imp 7555 7561
+ 7410 1
= 7563 7410
imp 7564 89
all 7565
imp 7566 89
+ 7410 17
+ 7568 1
+ 7410 5
= 7569 7570
imp 7571 89
all 7572
imp 7573 89
imp 123 7574
imp 7567 7575
all 7576
* 549 394
+ 7578 1
= 7579 127
imp 7580 89
all 7581
imp 7582 89
+ 7578 17
+ 7584 1
= 7585 150
imp 7586 89
all 7587
imp 7588 89
imp 123 7589
imp 7583 7590
all 7591
all 7592
spec 159 163 2152
spec 7593 163 7594
spec 7577 51 7595
spec 7562 5 7596
spec 107 163 2152
mp 7550 7597 7598
mp 255 7599 2152
mp 7517 7546 7600
= 7543 7424
= 7508 1
imp 7603 7527
spec 125 7543 2152
spec 7604 7424 7605
+ 5 7459
= 1 7060
= 7060 1
+ 51 127
* 7610 5
+ 51 142
* 7612 17
= 7613 1
+ 3067 163
+ 3069 161
= 7616 1
+ 5 163
+ 17 161
= 7619 25
refl 7618
law 7621
subst 7620 163 7459 7473 7622
+ 1 161
= 7616 7624
refl 7615
law 7626
subst 7625 3067 5 3075 7627
subst 7617 7618 7607 7623 7628
* 7612 1
+ 55 1147
= 7630 7631
spec 2536 127 2537
spec 7632 5 7633
subst 7614 7615 7607 7629 7634
= 7060 3198
+ 127 51
spec 5629 51 5630
+ 142 51
= 1 7639
= 7639 1
s 4961
s 5532
= 7643 208
refl 7642
law 7645
subst 7644 4961 127 4963 7646
addS 127 0
law 7648
subst 7641 7642 313 7647 7649
refl 7637
law 7651
subst 7640 7637 313 7650 7652
subst 6084 7637 7610 7638 7653
refl 7424
law 7655
subst 7636 313 7610 7654 7656
subst 7609 7611 7607 7635 7657
subst 7608 7424 7607 7658 7656
+ 7459 5
spec 7466 5 7467
= 7508 42
refl 7543
law 7663
subst 7662 163 7459 7473 7664
subst 7603 7660 7607 7661 7665
subst 7603 7607 7424 7659 7666
mp 7602 7606 7667
mp 7513 7601 7668
mp 7434 7507 7669
mp 7390 7428 7670
= 2250 142
imp 7672 89
all 7673
imp 7674 89
= 7399 1145
imp 7676 89
all 7677
imp 7678 89
imp 136 7679
imp 7675 7680
= 2262 394
imp 7682 89
all 7683
imp 7684 89
= 6549 1112
imp 7686 89
all 7687
imp 7688 89
imp 123 7689
imp 7685 7690
all 7691
s 549
+ 7693 1
= 7694 127
imp 7695 89
all 7696
imp 7697 89
* 7693 17
+ 7699 1
= 7700 163
imp 7701 89
all 7702
imp 7703 89
imp 123 7704
imp 7698 7705
all 7706
all 7707
spec 172 313 2152
spec 7708 17 7709
spec 7692 5 7710
spec 7681 1 7711
mp 1673 7712 2152
mp 123 7713 2152
mp 7065 7671 7714
intro 7715
intro 7716
intro 7717
gen 7718
gen 7719
gen 7720
gen 7721
mp 1686 7386 7722
intro 7723
imp 1254 1659
imp 1798 7725
imp 850 7726
spec 1663 5 2152
spec 7727 1 7728
mp 846 7729 2152
= 51 5
spec 2178 5 2179
mp 979 7732 2152
subst 980 5 51 2152 2232
mp 7731 7733 7734
intro 7735
mp 1658 7730 7736
spec 6710 1 6711
mp 201 7738 2152
mp 202 7737 7739
intro 7740
intro 7741
intro 7742
gen 7743
gen 7744
mp 1669 7724 7745
intro 7746
spec 968 5 6270
mp 846 7748 2152
mp 1658 7749 2152
mp 119 2152 7750
intro 7751
intro 7752
intro 7753
intro 7754
gen 7755
gen 7756
mp 1664 7747 7757
intro 7758
= 1615 183
imp 7760 89
all 7761
imp 7762 89
s 183
+ 7764 1
= 7765 1609
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
imp 7763 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 1655 7775
all 7776
= 1615 0
imp 7778 89
all 7779
imp 7780 89
= 246 1609
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 7781 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
ind 1655
spec 7789 0 2152
mp 1602 7793 2152
intro 7794
mp 7791 7792 7795
= 1615 591
imp 7797 89
all 7798
imp 7799 89
s 591
+ 7801 1
= 7802 1609
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
imp 7800 7807
imp 7808 89
imp 7809 89
all 7810
imp 7811 89
imp 1746 7812
spec 1651 5 2152
spec 7813 1 7814
mp 1634 7815 2152
mp 1649 2152 7816
intro 7817
gen 7818
mp 1654 2152 7819
intro 7820
dne 7821
intro 7822
gen 7823
mp 7777 7796 7824
mp 1656 7759 7825
intro 7826
= 6995 183
imp 7828 89
all 7829
imp 7830 89
s 6
* 7832 7832
= 7765 7833
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
imp 7831 7838
imp 7839 89
spec 1647 208 2152
* 7764 7764
= 7 7842
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
imp 7008 7847
imp 7848 89
= 8 6494
imp 7850 89
all 7851
imp 7852 89
= 1609 1
imp 7853 7854
imp 7008 7855
spec 229 7011 2152
spec 7856 6 7857
= 1639 5
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
= 8 313
imp 7864 89
all 7865
imp 7866 89
imp 7863 7867
spec 1605 6 2152
spec 7868 7011 7869
mp 7770 7870 2152
mp 7831 7858 7871
mp 1631 2152 2152
intro 7873
intro 7874
mp 1633 2152 7875
intro 7876
dne 7877
mp 1631 7872 7878
spec 1622 208 2152
subst 7849 7011 6 7879 7880
mp 7840 7841 7881
intro 7882
mp 1649 2152 7883
intro 7884
spec 1647 1 2152
imp 136 6509
imp 1735 7887
= 6730 17
imp 7889 89
all 7890
imp 7891 89
imp 123 6775
imp 7892 7893
all 7894
spec 140 6525 2152
spec 7895 5 7896
spec 7888 6 7897
mp 1627 7898 7271
mp 5201 7899 2423
mp 7763 2152 7900
mp 7769 7901 2152
intro 7902
mp 7772 7886 7903
intro 7904
mp 1649 2152 7905
intro 7906
mp 7770 7885 7907
intro 7908
dne 7909
intro 7910
gen 7911
gen 7912
mp 1652 7827 7913
intro 7914
spec 107 6525 2152
mp 1619 2152 7916
spec 1613 1 2152
mp 1613 7917 7918
intro 7919
gen 7920
mp 1623 7915 7921
intro 7922
s 6525
+ 7924 1573
= 7925 7011
spec 1611 1573 2152
+ 1607 3023
= 7928 1
+ 1 6525
+ 1 7930
+ 51 7931
= 1 1609
* 246 246
* 2312 2312
= 7935 1
+ 246 7930
spec 2506 7930 6105
* 1 246
+ 3085 7939
* 5 2312
+ 3058 7941
= 7942 1
+ 246 7939
+ 2312 7941
= 7945 2504
= 7941 1
+ 52 6525
* 5 51
+ 7949 369
+ 1 369
= 7950 7951
spec 53 1 2152
refl 7948
law 7954
subst 7952 52 1 7953 7955
* 5 246
+ 7949 59
= 7957 7958
spec 74 1 2152
spec 73 51 7960
spec 7959 1 7961
subst 7947 7948 7930 7956 7962
refl 7944
law 7964
subst 7946 7939 7930 7963 7965
+ 1 7941
= 7942 7967
= 3058 1
= 3068 1
+ 51 55
= 3072 246
refl 7971
law 7973
subst 7972 55 1 6192 7974
= 3068 6196
refl 3086
law 7977
subst 7976 1595 51 2520 7978
subst 7970 7971 246 7975 7979
spec 3087 1 3093
subst 7969 3086 246 7980 7981
refl 7940
law 7983
subst 7968 3085 246 7982 7984
subst 7943 7944 7937 7966 7985
spec 2536 1 2537
spec 2535 246 7987
subst 7936 7940 7937 7986 7988
subst 7936 7937 7932 7938 7989
* 246 208
* 2312 6
= 7992 2533
refl 7991
law 7994
subst 7993 208 246 6129 7995
* 1 6
= 1609 7997
refl 7011
law 7999
subst 7998 208 246 6129 8000
subst 7854 7991 7934 7996 8001
subst 7854 7934 7932 7990 8002
subst 7933 7011 7932 8003 8000
+ 51 6525
+ 8005 1573
+ 51 369
+ 8007 3023
= 8008 1
+ 6525 1573
+ 51 8010
+ 369 3023
+ 51 8012
= 8013 246
= 8012 1
+ 6525 1
+ 1 8016
+ 369 5
+ 5 8018
= 8019 8
= 1615 7951
spec 15 6525 2152
spec 8021 1 8022
refl 8017
law 8024
subst 8020 8016 7930 8023 8025
+ 369 8
+ 5 1615
= 8027 8028
+ 1730 8
+ 5 1731
= 8030 8031
all 8032
spec 34 6525 2152
spec 8033 1 8034
spec 8029 1 8035
subst 8015 8017 7931 8026 8036
refl 8011
law 8038
subst 8014 8010 7931 8037 8039
+ 8007 1
+ 51 1615
= 8041 8042
spec 2507 6525 2508
spec 8043 1573 8044
subst 8009 8011 7932 8040 8045
+ 1 3023
= 7928 8047
= 1607 1
+ 6525 51
spec 8021 51 8022
+ 369 51
= 1 8052
= 8052 1
+ 6525 0
s 8055
+ 369 0
s 8057
= 8058 208
add0 6525
law 8060
refl 8056
law 8062
subst 8059 8055 6525 8061 8063
addS 6525 0
law 8065
subst 8054 8056 7924 8064 8066
refl 8050
law 8068
subst 8053 8050 7924 8067 8069
subst 8049 8050 8005 8051 8070
refl 7925
law 8072
subst 8048 7924 8005 8071 8073
subst 7929 8006 7932 8046 8074
subst 7929 7932 7011 8004 8075
mp 7926 7927 8076
intro 8077
gen 8078
mp 1614 7923 8079
intro 8080
mp 201 2152 3280
intro 8082
dne 8083
intro 8084
gen 8085
gen 8086
mp 1606 8081 8087
intro 8088
+ 1589 0
= 8090 0
spec 1592 0 2152
= 8090 1
= 8090 4241
mul0 0
law 8095
refl 8090
law 8097
subst 8094 1589 0 8096 8098
subst 8093 4238 0 4240 8099
mp 8091 8092 8100
intro 8101
mp 1594 2152 8102
= 2544 1595
spec 1597 0 2152
= 2544 1
= 1 1595
refl 1595
law 8108
subst 8107 1595 51 2520 8109
subst 8106 51 1595 8110 2548
mp 8104 8105 8111
intro 8112
mp 1599 8103 8113
intro 8114
mp 1602 8089 8115
intro 8116
spec 3418 1 2152
subst 980 5 1573 2152 2232
subst 3283 1573 5 8119 6206
mp 1579 8118 8120
intro 8121
mp 3420 2152 8122
intro 8123
gen 8124
mp 1576 2152 8125
intro 8126
dne 8127
intro 8128
mp 1583 2152 8129
spec 2891 1 2152
subst 3361 1578 5 2152 3363
subst 1253 1578 1573 6206 8132
mp 1574 8131 8133
intro 8134
mp 2893 2152 8135
intro 8136
gen 8137
mp 1581 2152 8138
intro 8139
dne 8140
intro 8141
mp 1584 8130 8142
intro 8143
gen 8144
mp 1588 8117 8145
intro 8146
= 7 874
imp 8148 89
all 8149
imp 8150 89
+ 879 5
= 542 8152
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
imp 8151 8157
imp 8158 89
imp 846 891
imp 891 846
imp 8161 89
imp 8160 8162
imp 8163 89
imp 8159 8164
imp 5273 8165
= 25 394
imp 8167 89
all 8168
imp 8169 89
imp 850 132
imp 132 850
imp 8172 89
imp 8171 8173
imp 8174 89
imp 558 8175
imp 8170 8176
all 8177
* 7764 542
s 8179
= 7 8180
imp 8181 89
all 8182
imp 8183 89
* 1 8180
+ 8185 5
= 549 8186
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
imp 8184 8191
imp 8192 89
= 128 183
imp 8194 89
all 8195
imp 8196 89
imp 850 8197
imp 8197 850
imp 8199 89
imp 8198 8200
imp 8201 89
imp 8193 8202
imp 541 8203
all 8204
imp 8178 8205
all 8206
* 51 394
s 8208
= 7 8209
imp 8210 89
all 8211
imp 8212 89
* 1 8209
+ 8214 5
= 542 8215
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
imp 8213 8220
imp 8221 89
= 25 0
imp 8223 89
all 8224
imp 8225 89
imp 846 8226
imp 8226 846
imp 8228 89
imp 8227 8229
imp 8230 89
imp 8222 8231
imp 4451 8232
all 8233
ind 8178
= 70 51
imp 8236 89
all 8237
imp 8238 89
spec 974 5 2152
mp 986 8240 2152
= 748 8209
imp 8242 89
all 8243
imp 8244 89
+ 8214 51
= 542 8246
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
imp 8245 8251
imp 8252 89
* 51 542
s 8254
= 184 8255
imp 8256 89
all 8257
imp 8258 89
* 1 8255
+ 8260 17
= 549 8261
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
imp 8259 8266
imp 8267 89
= 7 8255
imp 8269 89
all 8270
imp 8271 89
+ 8260 5
= 549 8273
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
imp 8272 8278
imp 8279 89
imp 8280 119
imp 8268 8281
* 51 549
s 8283
= 184 8284
imp 8285 89
all 8286
imp 8287 89
* 1 8284
+ 8289 17
= 720 8290
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 8288 8295
imp 8296 89
= 7 8284
imp 8298 89
all 8299
imp 8300 89
+ 8289 5
= 720 8302
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
imp 8301 8307
imp 8308 89
imp 8309 119
imp 8297 8310
all 8311
= 7 897
imp 8313 89
all 8314
imp 8315 89
+ 903 5
= 902 8317
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
imp 8316 8322
imp 8323 89
imp 8324 119
imp 911 8325
all 8326
all 8327
= 4378 492
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
imp 490 8333
imp 8334 89
= 4378 647
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 646 8340
imp 8341 89
imp 8342 119
imp 8335 8343
all 8344
all 8345
all 8346
spec 660 394 2152
spec 8347 142 8348
spec 8328 0 8349
spec 8312 1 8350
spec 8282 51 8351
mp 8222 8352 2152
mp 8253 8353 2152
subst 850 1 51 8354 2152
mp 8239 8241 8355
intro 8356
dne 8357
intro 8358
mp 8227 2152 8359
= 25 51
imp 8361 89
all 8362
imp 8363 89
imp 136 966
imp 1443 8365
spec 6411 5 6412
spec 8366 51 8367
intro 6455
intro 8369
mp 985 2152 8370
intro 8371
dne 8372
mp 979 8368 8373
= 2 51
imp 8375 89
all 8376
imp 8377 89
= 128 0
imp 8379 89
all 8380
imp 8381 89
imp 112 136
imp 8382 8383
spec 5214 0 5215
spec 8384 51 8385
mp 8226 8386 2152
spec 112 51 2152
mp 8378 8387 8388
mp 8364 8374 8389
mp 6407 6408 8390
intro 8391
dne 8392
intro 8393
mp 8228 8360 8394
intro 8395
intro 8396
intro 8397
gen 8398
mp 8234 8235 8399
= 7 1525
imp 8401 89
all 8402
imp 8403 89
+ 1530 5
= 720 8405
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
imp 8404 8410
imp 8411 89
imp 8412 89
all 8413
* 183 720
s 8415
= 7 8416
imp 8417 89
all 8418
imp 8419 89
* 1 8416
+ 8421 5
= 902 8422
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
imp 8420 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
= 4378 348
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
imp 337 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
all 8442
spec 365 542 2152
spec 8443 394 8444
spec 8432 5 8445
= 1147 17
imp 8447 89
all 8448
imp 8449 89
= 143 313
imp 8451 89
all 8452
imp 8453 89
imp 8450 8454
imp 8454 8450
imp 8456 89
imp 8455 8457
imp 8458 89
= 5 3114
imp 765 8460
imp 769 119
imp 8462 89
imp 8461 8463
imp 8464 89
imp 4148 147
imp 147 4148
imp 8467 89
imp 8466 8468
imp 8469 89
= 748 142
imp 8471 89
all 8472
imp 8473 89
imp 758 2794
imp 398 8475
all 8476
imp 8477 89
imp 8474 8478
imp 8479 89
imp 298 393
imp 393 298
imp 8482 89
imp 8481 8483
imp 8484 89
* 5 313
= 17 8486
imp 1480 8487
imp 1484 37
imp 8489 89
imp 8488 8490
imp 8491 89
imp 446 1492
imp 1492 446
imp 8494 89
imp 8493 8495
imp 8496 89
imp 8492 8497
imp 8485 8498
imp 972 8499
imp 446 2341
imp 2341 446
imp 8502 89
imp 8501 8503
imp 8504 89
= 748 593
imp 8506 89
all 8507
imp 8508 89
= 59 2261
imp 8510 89
all 8511
imp 8512 89
= 1 593
imp 758 8514
imp 8513 8515
all 8516
imp 8517 89
imp 8509 8518
imp 8519 89
* 17 591
= 5 8521
imp 8520 8522
imp 8520 89
imp 8524 1291
imp 8525 89
imp 8523 8526
imp 8527 89
= 8 593
imp 8529 89
all 8530
imp 8531 89
imp 298 8532
imp 8532 298
imp 8534 89
imp 8533 8535
imp 8536 89
imp 8528 8537
imp 8505 8538
imp 972 8539
all 8540
= 8 542
imp 8542 89
all 8543
imp 8544 89
imp 446 8545
imp 8545 446
imp 8547 89
imp 8546 8548
imp 8549 89
= 748 2261
imp 8551 89
all 8552
imp 8553 89
= 59 7693
imp 8555 89
all 8556
imp 8557 89
= 1 2261
imp 758 8559
imp 8558 8560
all 8561
imp 8562 89
imp 8554 8563
imp 8564 89
* 17 593
= 5 8566
imp 8565 8567
imp 8565 89
imp 8569 1291
imp 8570 89
imp 8568 8571
imp 8572 89
= 8 2261
imp 8574 89
all 8575
imp 8576 89
imp 298 8577
imp 8577 298
imp 8579 89
imp 8578 8580
imp 8581 89
imp 8573 8582
imp 8550 8583
imp 972 8584
all 8585
all 8586
spec 1503 17 2152
spec 8587 1 8588
spec 8541 5 8589
spec 8500 127 8590
mp 8480 8591 2152
= 128 542
imp 8593 89
all 8594
imp 8595 89
= 143 549
imp 8597 89
all 8598
imp 8599 89
* 591 720
s 8601
= 7 8602
imp 8603 89
all 8604
imp 8605 89
* 1 8602
+ 8607 5
= 902 8608
imp 8609 89
all 8610
imp 8611 89
imp 8612 89
imp 8606 8613
imp 8614 89
= 5274 142
imp 8616 89
all 8617
imp 8618 89
imp 5323 8619
imp 8619 5323
imp 8621 89
imp 8620 8622
imp 8623 89
imp 8615 8624
imp 8600 8625
spec 8626 1 2152
= 143 591
imp 8628 89
all 8629
imp 8630 89
imp 2280 665
imp 8631 8632
= 5274 17
imp 8634 89
all 8635
imp 8636 89
imp 123 5278
imp 8637 8638
all 8639
spec 140 17 2152
spec 8640 183 8641
spec 8633 394 8642
spec 117 17 2152
mp 5205 8643 8644
mp 1523 8645 2152
mp 8596 8627 8646
mp 8412 8647 2152
mp 8470 8592 8648
= 184 1540
imp 8650 89
all 8651
imp 8652 89
+ 1545 17
= 720 8654
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
imp 8653 8659
imp 8660 89
= 592 549
imp 8662 89
all 8663
imp 8664 89
= 184 8602
imp 8666 89
all 8667
imp 8668 89
+ 8607 17
= 902 8670
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
imp 8669 8675
imp 8676 89
* 7801 720
s 8678
= 7 8679
imp 8680 89
all 8681
imp 8682 89
* 1 8679
+ 8684 5
= 902 8685
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
imp 8683 8690
imp 8691 89
= 1 8486
imp 1480 8693
imp 1484 770
imp 8695 89
imp 8694 8696
imp 8697 89
imp 8692 8698
imp 8677 8699
imp 8665 8700
= 2250 720
imp 8702 89
all 8703
imp 8704 89
* 593 902
s 8706
= 184 8707
imp 8708 89
all 8709
imp 8710 89
* 1 8707
+ 8712 17
= 4378 8713
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
imp 8711 8718
imp 8719 89
s 593
* 8721 902
s 8722
= 7 8723
imp 8724 89
all 8725
imp 8726 89
* 1 8723
+ 8728 5
= 4378 8729
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
imp 8727 8734
imp 8735 89
* 5 591
= 1 8737
imp 8520 8738
imp 8524 770
imp 8740 89
imp 8739 8741
imp 8742 89
imp 8736 8743
imp 8720 8744
imp 8705 8745
all 8746
* 313 4378
s 8748
= 184 8749
imp 8750 89
all 8751
imp 8752 89
v n11
* 1 8749
+ 8755 17
= 8754 8756
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
imp 8753 8761
imp 8762 89
* 814 4378
s 8764
= 7 8765
imp 8766 89
all 8767
imp 8768 89
* 1 8765
+ 8770 5
= 8754 8771
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 8769 8776
imp 8777 89
imp 8778 774
imp 8763 8779
imp 4357 8780
all 8781
all 8782
spec 8783 17 2152
spec 8747 1 8784
spec 8701 5 8785
mp 1523 8786 2152
mp 8412 8787 2152
mp 8661 8788 2152
mp 8465 8649 8789
mp 8459 2152 8790
intro 8791
gen 8792
mp 8414 8446 8793
intro 8794
dne 8795
intro 8796
intro 8797
gen 8798
intro 8799
gen 8800
mp 8207 8400 8801
spec 8178 17 8802
spec 8166 5 8803
mp 5269 8804 5318
mp 499 8805 2152
intro 8806
intro 8807
intro 8808
intro 8809
gen 8810
gen 8811
gen 8812
gen 8813
gen 8814
mp 1572 8147 8815
intro 8816
imp 5278 123
imp 8170 8818
spec 140 1 2152
spec 139 127 8820
spec 8819 313 8821
mp 1461 2152 2152
intro 8823
intro 8824
mp 1464 2152 8825
intro 8826
dne 8827
mp 1485 2152 2152
intro 8829
intro 8830
mp 1487 2152 8831
intro 8832
dne 8833
mp 1484 8834 2152
subst 846 5 17 8835 2152
mp 446 8828 8836
mp 393 8822 8837
spec 117 127 2152
mp 8631 8838 8839
intro 8840
mp 1493 2152 8841
imp 759 89
subst 980 5 17 8835 2232
mp 1464 2152 2352
intro 8845
dne 8846
= 7 591
imp 8848 89
all 8849
imp 8850 89
spec 281 127 2607
spec 224 313 2613
mp 1492 8853 2152
mp 8843 8854 2152
mp 8851 8852 8855
mp 393 8847 8856
subst 846 17 5 8844 8857
mp 298 2152 8858
intro 8859
subst 972 1 313 2152 2152
mp 1480 2152 8861
intro 8862
dne 8863
mp 298 2152 8864
intro 8865
mp 8843 8860 8866
intro 8867
dne 8868
intro 8869
mp 1494 8842 8870
intro 8871
mp 1497 2152 8872
intro 8873
spec 125 1 2152
spec 124 313 8875
imp 756 759
imp 759 756
imp 8878 89
imp 8877 8879
spec 994 1 2152
spec 993 313 8881
mp 972 8882 2152
mp 1480 8883 2152
mp 8877 2152 2152
intro 8885
intro 8886
mp 8880 8884 8887
intro 8888
dne 8889
* 127 591
= 59 8891
imp 8892 89
all 8893
imp 8894 89
imp 1766 756
imp 8895 8896
imp 8896 8895
imp 8898 89
imp 8897 8899
= 70 1145
imp 8901 89
all 8902
imp 8903 89
imp 3449 89
imp 8905 846
imp 8904 8906
imp 8906 8904
imp 8908 89
imp 8907 8909
imp 8910 89
imp 986 8911
spec 1459 1 2152
spec 1458 17 8913
spec 8912 313 8914
mp 972 8915 2152
mp 8897 2152 2152
intro 8917
intro 8918
mp 8900 8916 8919
intro 8920
dne 8921
mp 1483 2152 2152
intro 8923
intro 8924
mp 1487 2152 8925
intro 8926
dne 8927
mp 1480 8928 2152
subst 846 5 1481 8929 2152
mp 8895 8922 8930
mp 1766 8931 2152
mp 756 8890 8932
mp 759 8876 8933
mp 1492 2152 8934
intro 8935
mp 446 8828 2152
mp 393 8822 8937
mp 8631 8938 8839
mp 1492 2152 8939
intro 8940
mp 1766 8936 8941
intro 8942
dne 8943
intro 8944
mp 1493 2152 8945
subst 980 5 1481 8929 2232
imp 3449 8904
spec 279 1 2152
spec 278 17 8949
spec 8948 313 8950
mp 446 8951 8857
subst 846 1481 5 8947 8952
mp 298 2152 8953
intro 8954
* 142 593
= 59 8956
imp 8957 89
all 8958
imp 8959 89
subst 770 1 313 2152 2241
* 593 1
= 8962 5
imp 8963 89
all 8964
imp 8965 89
* 591 127
= 8967 1
+ 17 1378
= 1 8891
= 8891 1
* 17 7610
* 127 7612
= 8973 1
* 17 51
+ 8975 1378
* 127 51
* 127 142
+ 8977 8978
+ 1 8978
= 8979 8980
spec 53 17 2152
refl 8976
law 8983
subst 8981 8975 17 8982 8984
* 127 246
+ 8977 268
= 8986 8987
* 142 8
+ 1145 1147
= 8989 8990
all 8991
spec 74 17 2152
spec 8992 51 8993
spec 8988 127 8994
subst 8974 8976 8969 8985 8995
= 8891 268
refl 1481
law 8998
subst 8997 313 7610 7654 8999
subst 8971 8972 8969 8996 9000
subst 8970 1481 8969 9001 8999
* 7610 17
* 7612 127
= 9004 1
+ 3069 378
+ 780 1237
= 9007 1
+ 17 378
+ 127 1237
= 9010 128
spec 7471 17 7472
refl 9009
law 9013
subst 9011 378 1378 9012 9014
+ 1 1237
= 9007 9016
spec 56 17 2152
refl 9006
law 9019
subst 9017 3069 17 9018 9020
subst 9008 9009 8969 9015 9021
spec 7632 17 7633
subst 9005 9006 8969 9022 9023
* 1 127
= 8967 9025
refl 7051
law 9027
subst 9026 313 7610 7654 9028
subst 8968 9003 8969 9024 9029
subst 8968 8969 1481 9002 9030
= 7051 7051
= 601 8967
imp 9033 89
spec 9034 17 2152
mp 9032 9035 9028
intro 9036
subst 8966 7051 1481 9031 9037
subst 8960 313 1 8961 9038
subst 846 1481 5 8947 9039
mp 298 2152 9040
intro 9041
mp 8843 8955 9042
intro 9043
dne 9044
intro 9045
mp 1494 8946 9046
intro 9047
mp 1497 2152 9048
intro 9049
mp 1484 8874 9050
intro 9051
dne 9052
intro 9053
intro 9054
intro 9055
gen 9056
gen 9057
gen 9058
gen 9059
mp 1504 8817 9060
intro 9061
imp 276 850
imp 850 276
imp 9064 89
imp 9063 9065
imp 527 1412
all 9067
imp 398 757
imp 298 9069
all 9070
= 59 161
imp 9072 89
all 9073
imp 9074 89
imp 9075 298
imp 298 9075
imp 9077 89
imp 9076 9078
imp 9079 89
imp 9071 9080
all 9081
spec 1438 5 2152
spec 9082 1 9083
spec 1436 17 9084
mp 8477 2152 2152
intro 9086
intro 9087
mp 8479 2152 9088
intro 9089
dne 9090
spec 8476 1 9091
mp 527 9092 2152
mp 758 9093 2152
subst 527 1 127 9094 2152
mp 1172 2152 9095
intro 9096
dne 9097
intro 9098
intro 9099
gen 9100
mp 9068 9085 9101
mp 9063 2152 2152
intro 9103
intro 9104
mp 9066 9102 9105
intro 9106
dne 9107
mp 276 9108 2152
intro 9109
intro 9110
mp 1452 2152 9111
= 1147 69
imp 9113 89
all 9114
imp 9115 89
imp 8450 9116
= 1114 17
imp 9118 89
all 9119
imp 9120 89
= 1114 69
imp 9122 89
all 9123
imp 9124 89
imp 9121 9125
all 9126
spec 279 17 2152
spec 9127 1 9128
spec 9117 5 9129
mp 1450 2152 2152
mp 850 9130 9131
subst 4148 64 59 6694 9132
mp 276 2152 9133
intro 9134
= 1147 163
imp 9136 89
all 9137
imp 9138 89
imp 1172 9139
spec 9127 5 9128
spec 9140 1 9141
mp 272 9142 2152
mp 276 2152 9143
intro 9144
mp 1450 9135 9145
intro 9146
dne 9147
intro 9148
mp 1453 9112 9149
intro 9150
intro 9151
gen 9152
gen 9153
gen 9154
mp 1460 9062 9155
intro 9156
imp 1382 298
imp 298 1382
imp 9159 89
imp 9158 9160
= 59 8978
imp 9162 89
all 9163
imp 9164 89
imp 9165 446
imp 446 9165
imp 9167 89
imp 9166 9168
imp 9169 89
imp 9071 9170
imp 9075 527
imp 527 9075
imp 9173 89
imp 9172 9174
imp 9175 89
imp 1414 9176
all 9177
spec 1426 5 2152
spec 9178 17 9179
spec 9171 1 9180
mp 1430 9181 2152
mp 9158 2152 2152
intro 9183
intro 9184
mp 9161 9182 9185
intro 9186
dne 9187
= 268 9025
spec 66 17 2152
spec 9189 5 9190
subst 846 69 6686 9191 2152
mp 1382 9188 9192
intro 9193
mp 1431 2152 9194
= 1 378
refl 69
law 9197
subst 9196 69 6686 9191 9198
= 70 163
imp 9200 89
all 9201
imp 9202 89
imp 2029 9203
spec 278 5 8949
spec 9204 17 9205
mp 298 9206 2152
subst 846 6686 69 9199 9207
intro 9208
mp 1432 9195 9209
intro 9210
intro 9211
gen 9212
gen 9213
gen 9214
mp 1439 9157 9215
intro 9216
= 59 163
imp 9218 89
all 9219
imp 9220 89
imp 446 960
imp 298 9222
all 9223
imp 9224 89
imp 1399 9225
imp 9226 89
imp 9227 89
imp 97 9228
imp 9229 89
= 55 127
imp 9231 89
all 9232
imp 9233 89
imp 527 960
imp 446 9235
all 9236
imp 9237 89
imp 9234 9238
imp 9239 89
imp 9240 89
imp 1399 9241
imp 9242 89
= 59 1237
imp 9244 89
all 9245
imp 9246 89
* 142 51
= 59 9248
imp 9249 89
all 9250
imp 9251 89
imp 9247 9252
imp 9075 9253
imp 9243 9254
= 55 142
imp 9256 89
all 9257
imp 9258 89
imp 398 960
imp 527 9260
all 9261
imp 9262 89
imp 9259 9263
imp 9264 89
imp 9265 89
imp 9234 9266
imp 9267 89
= 59 8975
imp 9269 89
all 9270
imp 9271 89
imp 1377 9272
imp 1382 9273
imp 9268 9274
all 9275
imp 1358 527
imp 398 9277
all 9278
imp 9279 89
imp 1350 9280
imp 9281 89
imp 9282 89
imp 1354 9283
imp 9284 89
imp 1372 1382
imp 1377 9286
imp 9285 9287
all 9288
all 9289
spec 1389 1 2152
spec 1388 5 9291
spec 9290 51 9292
spec 9276 17 9293
spec 9255 1 9294
spec 1410 1 2152
spec 1409 5 9296
mp 1414 9297 2152
mp 9230 9295 9298
= 3198 70
spec 9219 17 2152
= 1 163
spec 9189 1 9190
refl 70
law 9304
subst 9302 70 3198 9303 9305
mp 9300 9301 9306
intro 9307
mp 9221 9299 9308
mp 1418 9309 2152
subst 846 8975 17 8982 9310
intro 9311
mp 1419 2152 9312
spec 8948 5 8950
mp 446 9314 2152
intro 9315
mp 1420 9313 9316
intro 9317
intro 9318
gen 9319
gen 9320
gen 9321
mp 1427 9217 9322
intro 9323
spec 97 5 2152
mp 1399 2152 9325
spec 97 1 2152
mp 97 2152 9327
spec 1391 1 2152
spec 988 51 9329
spec 9067 1 2152
mp 446 9331 2152
mp 298 9332 2152
mp 757 9330 9333
intro 9334
intro 9335
gen 9336
mp 1402 9328 9337
intro 9338
mp 1405 9326 9339
intro 9340
intro 9341
gen 9342
gen 9343
mp 1411 9324 9344
intro 9345
spec 92 5 2152
subst 850 5 1 2152 9347
intro 9348
gen 9349
gen 9350
mp 1392 9346 9351
intro 9352
* 127 542
= 59 9354
imp 9355 89
all 9356
imp 9357 89
* 127 394
= 59 9359
imp 9360 89
all 9361
imp 9362 89
* 142 549
= 59 9364
imp 9365 89
all 9366
imp 9367 89
* 142 542
= 59 9369
imp 9370 89
all 9371
imp 9372 89
imp 9373 298
imp 9368 9374
all 9375
imp 9376 89
imp 9363 9377
imp 9378 89
imp 9379 89
imp 9358 9380
imp 9381 89
imp 9382 89
all 9383
* 394 720
= 59 9385
imp 9386 89
all 9387
imp 9388 89
imp 9389 1064
all 9390
imp 9391 89
imp 298 9392
imp 9393 89
imp 9394 89
imp 9368 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
* 5 142
spec 1330 9401 2152
spec 9400 7459 9402
= 70 8978
imp 9404 89
all 9405
imp 9406 89
= 268 9359
imp 9408 89
all 9409
imp 9410 89
= 268 9354
imp 9412 89
all 9413
imp 9414 89
mp 9379 2152 2152
intro 9416
intro 9417
mp 9381 2152 9418
intro 9419
dne 9420
mp 9376 2152 2152
intro 9422
intro 9423
mp 9378 9421 9424
intro 9425
dne 9426
spec 9375 17 9427
= 1368 1368
spec 9413 394 2152
refl 1368
law 9431
mp 9429 9430 9432
intro 9433
mp 9415 9428 9434
= 1373 1373
spec 9409 142 2152
refl 1373
law 9438
mp 9436 9437 9439
intro 9440
mp 9411 9435 9441
* 142 394
= 268 9443
imp 9444 89
all 9445
imp 9446 89
= 70 9443
imp 9448 89
all 9449
imp 9450 89
imp 850 4148
imp 1172 9452
imp 846 5323
imp 9121 9454
all 9455
spec 854 17 2152
spec 9456 5 9457
spec 9453 8978 9458
= 268 9369
imp 9460 89
all 9461
imp 9462 89
= 268 9364
imp 9464 89
all 9465
imp 9466 89
* 394 549
= 59 9468
imp 9469 89
all 9470
imp 9471 89
imp 9472 446
imp 9389 9473
= 70 9369
imp 9475 89
all 9476
imp 9477 89
all 9474
imp 9479 89
imp 9478 9480
= 70 9364
imp 9482 89
all 9483
imp 9484 89
imp 9481 89
imp 9486 89
imp 9485 9487
mp 9486 2152 2152
intro 9489
intro 9490
mp 9488 2152 9491
intro 9492
dne 9493
mp 9479 2152 2152
intro 9495
intro 9496
mp 9481 9494 9497
intro 9498
dne 9499
spec 9474 17 9500
mp 9467 9501 2152
mp 9463 9502 2152
mp 272 9459 9503
* 394 542
= 59 9505
imp 9506 89
all 9507
imp 9508 89
* 4289 1
= 9510 1112
imp 9511 89
all 9512
imp 9513 89
imp 846 9514
* 5585 1
= 9516 1970
imp 9517 89
all 9518
imp 9519 89
imp 846 9520
all 9521
spec 1339 127 2152
spec 9522 1 9523
spec 9515 142 9524
= 59 549
imp 9526 89
all 9527
imp 9528 89
= 59 720
imp 9530 89
all 9531
imp 9532 89
imp 9529 1358
imp 9533 9534
= 1114 542
imp 9536 89
all 9537
imp 9538 89
all 9535
imp 9540 89
imp 9539 9541
= 1114 549
imp 9543 89
all 9544
imp 9545 89
imp 9542 89
imp 9547 89
imp 9546 9548
mp 9547 2152 2152
intro 9550
intro 9551
mp 9549 2152 9552
intro 9553
dne 9554
mp 9540 2152 2152
intro 9556
intro 9557
mp 9542 9555 9558
intro 9559
dne 9560
spec 9535 1 9561
* 1145 1
= 9563 9364
imp 9564 89
all 9565
imp 9566 89
imp 1290 89
imp 9514 846
imp 4538 9569
imp 4016 89
imp 9520 846
imp 9571 9572
all 9573
spec 1345 127 2152
spec 9574 1 9575
spec 9570 542 9576
mp 9568 9577 2152
= 1 1145
refl 268
law 9580
subst 9579 268 5 2152 9581
mp 9485 2152 2152
intro 9583
intro 9584
mp 9488 2152 9585
intro 9586
dne 9587
subst 9389 5 268 9582 9588
mp 9567 9578 9589
mp 9529 9562 9590
= 9563 9369
imp 9592 89
all 9593
imp 9594 89
spec 9570 394 9576
mp 9568 9596 2152
mp 9478 2152 2152
intro 9598
intro 9599
mp 9481 9494 9600
intro 9601
dne 9602
subst 9472 5 268 9582 9603
mp 9595 9597 9604
mp 1358 9591 9605
mp 398 9525 9606
subst 9509 268 5 2152 9607
mp 9451 9504 9608
mp 9447 2152 9609
intro 9610
gen 9611
mp 849 9442 9612
intro 9613
dne 9614
mp 9407 2152 9615
intro 9616
gen 9617
mp 9384 9403 9618
intro 9619
dne 9620
mp 1382 2152 9621
intro 9622
= 1 1378
= 9025 0
spec 49 17 2152
subst 9625 0 5 2233 9626
refl 6686
law 9628
subst 9624 6686 0 9627 9629
spec 102 1 2152
subst 846 0 6686 9630 9631
mp 1382 2152 9632
intro 9633
mp 1713 9623 9634
intro 9635
dne 9636
intro 9637
intro 9638
intro 9639
gen 9640
gen 9641
gen 9642
gen 9643
gen 9644
mp 1390 9353 9645
intro 9646
spec 270 1 2152
= 142 208
imp 9649 89
all 9650
spec 213 127 2152
mp 9568 9652 2152
= 163 17
* 163 208
= 9655 235
* 161 208
* 127 208
= 9657 9658
= 161 127
imp 9659 9660
* 7391 208
= 9662 236
= 7391 5
imp 9663 9664
all 9665
spec 244 163 2152
spec 9666 17 9667
spec 9661 1 9668
* 161 1
= 9670 268
* 161 394
= 9672 1
* 1237 5
* 394 142
* 9675 17
= 9676 1
= 1114 5601
spec 66 142 2152
spec 9678 17 9679
subst 9677 161 1373 9680 2152
* 5 8978
= 1 9676
* 8978 5
* 9443 17
= 9685 1
* 127 9401
* 142 1368
= 9688 1
* 7459 142
* 1373 1
* 17 1147
= 9691 9692
* 163 1
* 127 59
= 9694 9695
all 9696
spec 86 5 2152
spec 9697 127 9698
spec 9693 142 9699
* 163 142
= 9672 5601
refl 9701
law 9703
subst 9702 163 7459 7473 9704
= 1 9672
* 142 70
= 9670 9707
* 1112 1
* 394 59
= 9709 9710
all 9711
spec 86 127 2152
spec 9712 5 9713
spec 9708 142 9714
subst 9706 9701 9687 9715 9704
subst 9689 9701 9690 9705 9716
subst 9689 9690 9682 9700 9717
* 127 1145
* 142 4289
= 9720 1147
spec 9678 5 9679
refl 9719
law 9723
subst 9721 1145 9401 9722 9724
* 9443 1
* 142 1114
= 9726 9727
spec 9712 142 9713
spec 9728 5 9729
subst 9686 9719 9687 9725 9730
subst 9686 9687 9682 9718 9731
= 9676 3198
spec 9678 127 9679
refl 9674
law 9735
subst 9733 1237 8978 9734 9736
subst 9677 9684 9682 9732 9737
subst 9683 9674 9682 9738 9736
subst 9673 9690 9682 9700 9705
subst 9673 9682 9674 9739 9740
subst 9673 9674 1373 9681 9741
subst 9671 142 208 2152 9742
mp 9656 9669 9743
mp 9654 2152 9744
intro 9745
gen 9746
mp 9651 9653 9747
intro 9748
dne 9749
mp 843 9648 9750
intro 9751
mp 272 2152 9752
intro 9753
gen 9754
mp 1335 2152 9755
intro 9756
dne 9757
intro 9758
intro 9759
gen 9760
gen 9761
gen 9762
mp 1346 9647 9763
intro 9764
* 1237 1
= 9766 161
imp 9767 89
all 9768
imp 9769 89
spec 9768 1 2152
= 9674 1
* 127 70
* 142 163
= 9774 1147
refl 9773
law 9776
subst 9775 70 5 2152 9777
* 1 1378
= 1 9774
= 9774 1
* 127 3198
* 142 7459
= 9783 1
* 1 378
* 5 1237
= 9786 59
refl 9785
law 9788
subst 9787 378 1378 9012 9789
* 9025 17
* 9401 1
* 5 1147
= 9792 9793
spec 86 1 2152
spec 85 127 9795
spec 9794 17 9796
* 268 17
* 1145 127
= 9799 9025
spec 7471 1 7472
refl 9798
law 9802
subst 9800 268 9025 9801 9803
= 1 9799
* 142 59
= 9563 9806
spec 9712 1 9713
spec 9807 17 9808
subst 9805 9798 9782 9809 9803
subst 9784 9798 9791 9804 9810
subst 9784 9791 9785 9797 9811
subst 9784 9785 9779 9790 9812
subst 9775 70 3198 9303 9777
subst 9781 9782 9779 9813 9814
subst 9780 9773 9779 9815 9777
* 1378 1
= 9684 1
* 17 9025
= 9687 1
* 3198 127
* 7459 1
* 5 268
= 9822 9823
spec 85 17 9795
spec 9824 127 9825
* 70 127
= 9701 7470
refl 9827
law 9829
subst 9828 70 3198 9303 9830
= 1 9701
all 9807
spec 86 17 2152
spec 9833 1 9834
spec 9696 127 9835
subst 9832 9827 9819 9836 9830
subst 9820 9827 9821 9831 9837
subst 9820 9821 9779 9826 9838
* 17 268
= 9719 268
refl 9840
law 9842
subst 9841 268 9025 9801 9843
* 8978 1
* 127 1147
= 9845 9846
spec 9833 127 9834
spec 9847 1 9848
subst 9818 9840 9819 9844 9849
subst 9818 9819 9779 9839 9850
= 9674 64
refl 1332
law 9853
subst 9852 378 1378 9012 9854
subst 9772 9817 9779 9851 9855
subst 9772 9779 9773 9816 9856
subst 9772 9773 163 9778 9857
mp 1333 9771 9858
intro 9859
mp 9770 2152 9860
intro 9861
gen 9862
mp 845 2152 9863
intro 9864
dne 9865
intro 9866
gen 9867
gen 9868
gen 9869
mp 1340 9765 9870
intro 9871
imp 398 1064
all 9873
imp 9874 89
imp 298 9875
imp 9876 89
imp 9877 89
imp 527 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
imp 5269 9883
imp 891 1325
all 9885
spec 1328 5 2152
spec 9886 5 9887
spec 9884 1 9888
mp 6797 9889 6843
gen 9890
gen 9891
mp 1331 9872 9892
intro 9893
= 25 313
imp 9895 89
all 9896
imp 9897 89
imp 9898 1325
all 9899
all 9900
imp 1328 9901
all 9902
imp 8226 1325
all 9904
all 9905
ind 1328
imp 446 1001
all 9908
imp 9909 89
imp 92 9910
imp 9911 89
imp 9912 89
imp 298 9913
imp 9914 89
spec 1323 1 2152
imp 6714 89
all 9917
imp 9918 89
imp 446 446
imp 298 9920
all 9921
imp 9922 89
imp 9919 9923
imp 9924 89
imp 9925 89
imp 846 9926
imp 9927 89
spec 999 5 2152
mp 8226 9929 2152
subst 980 5 0 9930 2232
spec 1009 1 2152
subst 9928 0 5 9931 9932
mp 9915 9916 9933
intro 9934
intro 9935
gen 9936
gen 9937
mp 9906 9907 9938
imp 1025 770
= 1028 17
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
imp 453 9945
imp 9946 89
imp 523 9947
imp 9948 89
imp 9940 9949
imp 9950 89
imp 9951 89
all 9952
spec 1061 5 3478
imp 1316 89
all 9955
imp 9956 89
imp 1198 89
all 9958
imp 8170 1325
= 25 542
imp 9961 89
all 9962
imp 9963 89
imp 9964 1325
all 9965
spec 9966 1 2152
spec 9960 17 9967
= 128 591
imp 9969 89
all 9970
imp 9971 89
spec 5118 313 5124
mp 9948 2152 2152
intro 9974
intro 9975
mp 9950 2152 9976
intro 9977
dne 9978
mp 523 9979 4504
mp 453 2152 2152
intro 9981
intro 9982
mp 9946 9980 9983
intro 9984
dne 9985
mp 453 9973 9986
mp 9972 9987 2152
mp 8851 8852 9988
mp 393 9968 9989
imp 1358 1182
all 9991
imp 9992 89
imp 527 9993
imp 9994 89
imp 9995 89
imp 398 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
spec 9999 1 2152
= 17 127
imp 1938 10003
+ 1114 127
= 10005 142
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
imp 798 10010
imp 10011 89
imp 1944 10012
imp 10013 89
imp 10004 10014
imp 10015 89
imp 1358 298
imp 527 10017
all 10018
imp 10019 89
imp 398 10020
imp 10021 89
imp 10022 89
imp 446 10023
imp 10024 89
imp 10025 9998
imp 10016 10026
imp 4016 4435
= 4023 394
imp 10029 89
all 10030
imp 10031 89
imp 10032 89
imp 713 10033
imp 10034 89
imp 4022 10035
imp 10036 89
imp 10028 10037
imp 10038 89
imp 9529 298
imp 446 10040
all 10041
imp 10042 89
imp 1358 10043
imp 10044 89
imp 10045 89
imp 298 10046
imp 10047 89
imp 9529 10017
all 10049
imp 10050 89
imp 398 10051
imp 10052 89
imp 10053 89
imp 1358 10054
imp 10055 89
imp 10048 10056
imp 10039 10057
all 10058
imp 4072 1291
= 4082 127
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
imp 4081 10065
imp 10066 89
imp 4077 10067
imp 10068 89
imp 10060 10069
imp 10070 89
imp 9533 298
imp 446 10072
all 10073
imp 10074 89
imp 9529 10075
imp 10076 89
imp 10077 89
imp 298 10078
imp 10079 89
imp 9533 1073
all 10081
imp 10082 89
imp 446 10083
imp 10084 89
imp 10085 89
imp 9529 10086
imp 10087 89
imp 10080 10088
imp 10071 10089
all 10090
all 10091
spec 1321 127 2152
spec 10092 17 10093
spec 10059 5 10094
spec 10027 1 10095
mp 1308 10096 2152
mp 1198 10097 2152
mp 1316 10002 10098
intro 10099
mp 10001 2152 10100
intro 10101
gen 10102
mp 9959 9990 10103
intro 10104
dne 10105
mp 9957 2152 10106
intro 10107
gen 10108
mp 9953 9954 10109
intro 10110
dne 10111
mp 1325 2152 10112
intro 10113
subst 9928 0 5 2233 9932
mp 9915 9916 10115
intro 10116
mp 1325 2152 10117
intro 10118
mp 1713 10114 10119
intro 10120
dne 10121
intro 10122
gen 10123
gen 10124
intro 10125
gen 10126
mp 9903 9939 10127
mp 1329 9894 10128
intro 10129
imp 398 10017
all 10131
imp 10132 89
imp 398 10133
imp 10134 89
imp 10135 89
imp 527 10136
imp 10137 89
imp 10138 9998
imp 1358 1064
all 10140
imp 10141 89
imp 298 10142
imp 10143 89
imp 10144 89
imp 398 10145
imp 10146 89
imp 446 10017
all 10148
imp 10149 89
imp 398 10150
imp 10151 89
imp 10152 89
imp 298 10153
imp 10154 89
imp 10147 10155
all 10156
spec 1084 17 2152
spec 10157 127 10158
spec 10139 1 10159
= 1123 5090
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
= 3684 4574
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 10025 10138
imp 10174 10175
= 4686 4734
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
imp 398 10040
all 10184
imp 10185 89
imp 1358 10186
imp 10187 89
imp 10188 89
imp 527 10189
imp 10190 89
imp 10191 10048
imp 10183 10192
all 10193
+ 142 4111
= 10195 4600
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
imp 527 10072
all 10203
imp 10204 89
imp 9529 10205
imp 10206 89
imp 10207 89
imp 446 10208
imp 10209 89
imp 10210 10080
imp 10202 10211
all 10212
all 10213
spec 1203 127 2152
spec 10214 5 10215
spec 10194 17 10216
spec 10176 1 10217
imp 1938 1026
= 1958 142
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
imp 1246 10224
imp 10225 89
imp 1944 10226
imp 10227 89
imp 10219 10228
imp 10229 89
= 4718 4574
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
imp 10230 10237
spec 3883 127 3884
spec 10238 5 10239
mp 1308 10240 2152
mp 10167 10218 10241
mp 1198 10242 2152
mp 1190 10160 10243
intro 10244
intro 10245
gen 10246
gen 10247
gen 10248
gen 10249
mp 1322 10130 10250
intro 10251
+ 163 1
= 10253 142
imp 10254 89
imp 1209 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 523 10260
imp 10261 89
imp 3893 10262
imp 10263 89
imp 10264 89
all 10265
imp 2835 89
imp 453 10267
imp 10268 89
imp 10269 89
all 10270
imp 10271 89
imp 255 10272
imp 10273 89
imp 1227 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
spec 1235 17 2152
spec 10279 5 10280
= 1146 3853
imp 10282 89
all 10283
imp 10284 89
imp 10285 89
all 10286
imp 10287 89
spec 10286 1 2152
+ 127 4235
= 5013 10290
spec 1280 0 2152
= 1100 1
+ 163 17
= 10294 1
* 127 0
+ 142 10296
= 1 10297
= 10297 1
= 10297 143
mul0 17
law 10301
refl 10290
law 10303
subst 10300 4235 0 10302 10304
subst 10299 4961 127 4963 10305
subst 10298 10290 127 10306 10304
= 162 394
imp 10308 89
imp 1246 10309
imp 10310 89
imp 10311 89
all 10312
imp 10313 89
imp 389 10314
imp 10315 89
imp 4204 10316
imp 10317 89
imp 1290 2794
= 3913 394
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
imp 1209 10324
imp 10325 89
imp 389 10326
imp 10327 89
imp 10319 10328
imp 10329 89
imp 10330 10254
imp 10318 10331
imp 1938 1045
= 6823 542
imp 10334 89
imp 4039 10335
imp 10336 89
imp 10337 89
all 10338
imp 10339 89
imp 1944 10340
imp 10341 89
imp 10333 10342
imp 10343 89
imp 1938 2822
= 1958 542
imp 10346 89
all 10347
imp 10348 89
imp 10349 89
imp 1246 10350
imp 10351 89
imp 1944 10352
imp 10353 89
imp 10345 10354
imp 10355 89
imp 10356 1248
imp 10344 10357
all 10358
= 1210 549
imp 10360 89
imp 1209 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 523 10366
imp 10367 89
imp 1205 10368
imp 10369 89
= 1 542
imp 1025 10371
= 1028 549
imp 10373 89
all 10374
imp 10375 89
imp 10376 89
imp 453 10377
imp 10378 89
imp 523 10379
imp 10380 89
imp 10372 10381
imp 10382 89
= 1011 542
imp 10383 10384
imp 10370 10385
all 10386
all 10387
spec 1276 127 2152
spec 10388 17 10389
spec 10359 1 10390
spec 10332 5 10391
mp 10264 10392 2152
mp 2005 10393 2152
subst 10295 127 10290 10307 10394
+ 3198 5
= 1 10294
= 10294 42
refl 1047
law 10399
subst 10398 70 3198 9303 10400
subst 10397 1047 10396 10401 10400
+ 5 3198
spec 2314 3198 2315
= 1100 25
refl 5013
law 10406
subst 10405 70 3198 9303 10407
subst 10293 10403 10396 10404 10408
subst 10293 10396 1047 10402 10409
subst 10293 1047 10290 10395 10410
mp 10291 10292 10411
intro 10412
mp 1282 10289 10413
intro 10414
mp 10288 2152 10415
intro 10416
gen 10417
mp 10266 10281 10418
intro 10419
dne 10420
intro 10421
gen 10422
gen 10423
gen 10424
mp 1289 10252 10425
intro 10426
imp 1290 1025
= 6767 394
imp 10429 89
imp 1246 10430
imp 10431 89
imp 10432 89
all 10433
imp 10434 89
imp 389 10435
imp 10436 89
imp 10428 10437
imp 10438 89
imp 10330 1214
imp 10439 10440
imp 389 10441
imp 10356 1251
imp 10344 10443
imp 1944 10444
all 10445
imp 10384 89
imp 453 10447
imp 10448 89
imp 10383 10449
imp 10370 10450
imp 523 10451
all 10452
all 10453
spec 1270 127 2152
spec 10454 17 10455
spec 10446 5 10456
spec 10442 1 10457
mp 523 10458 4504
mp 1221 10459 2152
mp 1039 10460 2152
mp 1012 2152 2152
intro 10462
intro 10463
mp 1014 10461 10464
intro 10465
dne 10466
mp 1012 2152 10467
intro 10468
= 475 1
spec 3 1 2152
= 475 13
= 378 3198
subst 10473 17 0 2152 9198
subst 6847 1921 0 4965 10474
refl 1011
law 10476
subst 10472 69 0 10475 10477
subst 10470 2 1 10471 10478
subst 10470 1 127 4515 10479
mp 1012 2152 10480
intro 10481
mp 1341 10469 10482
intro 10483
dne 10484
intro 10485
intro 10486
gen 10487
gen 10488
gen 10489
gen 10490
mp 1277 10427 10491
intro 10492
mp 1218 2152 2152
intro 10494
intro 10495
mp 1220 2152 10496
intro 10497
dne 10498
mp 523 10499 2152
= 475 142
imp 10501 89
imp 1296 10502
imp 10503 89
+ 9675 1
= 10505 542
imp 10506 89
imp 4039 10507
imp 10508 89
imp 1291 89
imp 2310 10510
+ 1237 5
= 10512 394
imp 10513 89
imp 541 10514
imp 10515 89
+ 9675 17
= 10517 542
imp 10518 89
imp 1523 10519
imp 10520 89
imp 4299 4349
imp 10521 10522
* 542 394
+ 10524 127
= 10525 549
imp 10526 89
imp 8665 10527
imp 10528 89
= 394 5
imp 10530 5397
imp 10531 89
imp 4320 10532
imp 10529 10533
all 10534
* 549 542
+ 10536 17
= 10537 720
imp 10538 89
imp 4331 10539
imp 10540 89
= 542 5
imp 10542 1254
imp 10543 89
imp 4346 10544
imp 10541 10545
all 10546
all 10547
spec 4377 127 4394
spec 10548 5 10549
spec 10535 1 10550
spec 10523 17 10551
mp 10516 10552 2152
mp 4273 10553 2152
mp 1291 2152 2152
intro 10555
intro 10556
mp 10511 10554 10557
intro 10558
dne 10559
subst 10509 5 17 10560 2152
intro 10561
mp 4273 10562 4410
mp 1242 2152 10563
intro 10564
gen 10565
mp 4266 2152 10566
intro 10567
dne 10568
intro 10569
mp 4267 10570 4424
intro 10571
mp 1296 10572 4432
intro 10573
mp 389 4445 2152
mp 4270 10574 10575
intro 10576
mp 1211 2152 2152
intro 10578
intro 10579
mp 1213 2152 10580
intro 10581
dne 10582
mp 1211 10577 10583
intro 10584
mp 1209 2152 2152
intro 10586
intro 10587
mp 1213 2152 10588
intro 10589
dne 10590
mp 1209 10585 10591
intro 10592
mp 1214 10593 2152
mp 10504 2152 10594
intro 10595
gen 10596
mp 1216 10500 10597
intro 10598
dne 10599
intro 10600
intro 10601
intro 10602
gen 10603
gen 10604
gen 10605
gen 10606
mp 1271 10493 10607
intro 10608
= 394 208
imp 10610 89
all 10611
spec 367 142 2152
spec 3781 142 3782
mp 3775 10614 3792
intro 4408
intro 10616
mp 1241 2152 10617
intro 10618
dne 10619
mp 798 10615 10620
mp 1944 10613 10621
= 142 17
imp 1252 89
imp 10623 10624
imp 10625 89
* 208 142
+ 10627 127
= 10628 542
imp 10629 89
imp 6052 10630
imp 10631 89
* 208 17
+ 10633 5
= 10634 542
imp 10635 89
imp 188 10636
imp 10637 89
= 128 394
imp 10639 89
all 10640
imp 10641 89
= 5299 5
imp 10643 89
all 10644
imp 10645 89
imp 8545 4321
imp 10646 10647
spec 229 142 2152
spec 10648 17 10649
* 6 127
+ 10651 17
= 10652 549
+ 58 142
= 10654 549
imp 10655 393
imp 10653 10656
imp 6634 10657
= 592 313
imp 10659 89
all 10660
imp 10661 89
* 183 5
+ 10663 127
= 10664 720
* 183 1
+ 10666 394
= 10667 720
imp 10668 219
imp 10665 10669
imp 10662 10670
all 10671
= 2250 591
imp 10673 89
all 10674
imp 10675 89
+ 7424 142
= 10677 902
= 617 902
imp 10679 219
imp 10678 10680
imp 10676 10681
all 10682
all 10683
= 599 4378
= 602 4378
imp 10686 219
imp 10685 10687
imp 597 10688
all 10689
all 10690
all 10691
= 599 8754
= 602 8754
imp 10694 219
imp 10693 10695
imp 597 10696
all 10697
all 10698
all 10699
all 10700
spec 611 542 2152
spec 10701 1 10702
spec 10692 5 10703
spec 10684 127 10704
spec 10672 17 10705
spec 10658 142 10706
mp 188 10707 2152
mp 10635 10708 2152
mp 10629 10709 2152
mp 6822 10650 10710
= 2250 183
imp 10712 89
all 10713
imp 10714 89
* 6 394
+ 10716 142
= 10717 549
+ 58 17
= 10719 549
imp 10720 8545
imp 10718 10721
imp 10715 10722
= 2262 313
imp 10724 89
all 10725
imp 10726 89
+ 10663 394
= 10728 720
+ 10666 127
= 10730 720
imp 10731 219
imp 10729 10732
imp 10727 10733
all 10734
= 7694 591
imp 10736 89
all 10737
imp 10738 89
+ 7424 542
= 10740 902
imp 10741 10680
imp 10739 10742
all 10743
all 10744
spec 10692 127 10703
spec 10745 5 10746
spec 10735 142 10747
spec 10723 17 10748
mp 6052 10749 2152
mp 10629 10750 2152
mp 10635 10751 2152
mp 10642 10711 10752
mp 10623 2152 10753
+ 10627 5
= 10628 10755
= 5628 42
imp 10757 10623
= 5686 13
imp 10759 10530
all 10760
spec 46 127 2152
spec 10761 5 10762
spec 10758 10627 10763
= 10717 1
= 549 1
= 10652 10719
refl 142
law 10768
subst 2822 142 17 10753 10769
refl 10634
law 10771
subst 10767 17 142 10770 10772
= 1 10652
subst 10774 10634 542 2152 10772
subst 10766 10634 10755 10773 10775
subst 10765 542 10755 10776 2152
mp 10756 10764 10777
mp 1252 10754 10778
intro 10779
intro 10780
mp 10635 2152 2152
intro 10782
intro 10783
mp 10637 2152 10784
intro 10785
dne 10786
mp 10635 10781 10787
intro 10788
mp 188 2152 2152
intro 10790
intro 10791
mp 10637 2152 10792
intro 10793
dne 10794
mp 188 10789 10795
intro 10796
+ 9025 17
= 10798 549
imp 10799 89
imp 3251 10800
imp 10801 89
subst 10802 394 208 2152 2152
mp 10638 10797 10803
intro 10804
mp 10629 2152 2152
intro 10806
intro 10807
mp 10631 2152 10808
intro 10809
dne 10810
mp 10629 10805 10811
intro 10812
mp 6052 2152 2152
intro 10814
intro 10815
mp 10631 2152 10816
intro 10817
dne 10818
mp 6052 10813 10819
intro 10820
+ 5601 142
= 10822 549
imp 10823 89
imp 2258 10824
imp 10825 89
subst 10826 394 208 2152 2152
mp 10632 10821 10827
mp 10626 2152 10828
intro 10829
gen 10830
mp 10612 10622 10831
intro 10832
dne 10833
intro 10834
intro 10835
gen 10836
gen 10837
gen 10838
gen 10839
gen 10840
gen 10841
mp 1264 10609 10842
intro 10843
= 1011 142
imp 10845 89
imp 453 10846
imp 10847 89
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
all 10852
imp 10853 89
imp 259 10854
spec 1023 5 2152
spec 10855 1 10856
mp 259 10857 5828
imp 10266 89
imp 1251 89
all 10860
imp 10861 89
imp 389 10862
imp 10863 89
imp 3912 10864
imp 10865 89
imp 10866 89
all 10867
imp 10868 89
spec 10867 5 2152
imp 1214 10439
imp 1251 10344
all 10872
imp 10449 10370
all 10874
all 10875
spec 1225 127 2152
spec 10876 17 10877
spec 10873 5 10878
spec 10871 1 10879
mp 1015 10880 2152
mp 1221 10870 10881
intro 10882
mp 10869 2152 10883
intro 10884
gen 10885
mp 1017 2152 10886
intro 10887
dne 10888
mp 10859 2152 10889
intro 10890
gen 10891
mp 1020 10858 10892
intro 10893
dne 10894
mp 1234 2152 10895
intro 10896
imp 206 4177
+ 4231 1
= 10899 17
imp 10900 89
imp 409 10901
imp 10902 89
imp 10903 89
all 10904
imp 10905 89
imp 259 10906
imp 10907 89
imp 10898 10908
imp 10909 89
spec 1232 0 2152
mp 10898 2152 4228
spec 2227 1 2228
mp 259 10913 2152
mp 2225 10914 5404
intro 10915
dne 10916
intro 10917
mp 10907 10912 10918
intro 10919
mp 10910 10911 10920
intro 10921
mp 1234 2152 10922
intro 10923
mp 207 10897 10924
intro 10925
dne 10926
gen 10927
gen 10928
mp 1236 10844 10929
intro 10930
= 246 183
imp 10932 89
all 10933
imp 10934 89
imp 201 259
imp 10935 10936
spec 2370 208 2371
spec 10937 17 10938
spec 3788 1 3789
mp 112 10940 5823
mp 250 10939 10941
mp 1014 2152 9983
intro 10943
dne 10944
mp 453 10942 10945
mp 523 2405 10946
mp 2404 10947 2409
intro 10948
dne 10949
intro 10950
mp 1205 2152 10951
spec 1215 1 2152
mp 1015 10953 2152
intro 10954
intro 10955
mp 1218 10952 10956
intro 10957
intro 10958
gen 10959
gen 10960
gen 10961
gen 10962
mp 1226 10931 10963
intro 10964
spec 1110 1 2152
spec 1109 5 10966
= 2039 3533
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
+ 142 70
= 3532 10975
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
all 10980
imp 10981 89
= 3813 3621
imp 10983 89
all 10984
imp 10985 89
imp 10986 89
all 10987
imp 10988 89
= 3658 1911
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
all 10994
imp 10995 89
= 3813 1911
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
all 11001
imp 11002 89
imp 10996 11003
imp 10989 11004
= 3832 1157
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
imp 1155 3839
imp 11012 11013
all 11014
spec 1143 1 2152
spec 1142 5 11016
spec 11015 17 11017
spec 11005 0 11018
imp 10996 3628
spec 1167 1 2152
spec 1166 17 11021
spec 11020 5 11022
= 70 394
imp 11024 89
all 11025
imp 11026 89
imp 4573 10996
imp 11027 11028
= 268 542
imp 11030 89
all 11031
imp 11032 89
imp 4733 1155
imp 11033 11034
all 11035
spec 1177 1 2152
spec 1176 127 11037
spec 11036 17 11038
spec 11029 5 11039
mp 1187 2152 2152
intro 11041
intro 11042
mp 1189 2152 11043
intro 11044
dne 11045
mp 527 2152 2152
intro 11047
intro 11048
mp 1186 11046 11049
intro 11050
dne 11051
mp 527 11040 11052
mp 1122 11053 2152
mp 2047 11023 11054
mp 10982 11019 11055
spec 1180 1 2152
spec 1179 17 11057
mp 446 2152 2152
intro 11059
intro 11060
mp 1189 2152 11061
intro 11062
dne 11063
mp 446 11058 11064
mp 10974 11056 11065
mp 3540 10967 11066
mp 298 2152 11067
mp 527 2152 11052
imp 1358 446
imp 398 11070
all 11071
imp 11072 89
imp 11027 11073
imp 11074 89
imp 11075 89
imp 3449 11076
mp 11075 2152 2152
intro 11078
intro 11079
mp 11077 2152 11080
intro 11081
dne 11082
mp 11072 2152 2152
intro 11084
intro 11085
mp 11074 11083 11086
intro 11087
dne 11088
spec 11071 1 11089
+ 394 69
= 11091 3533
imp 11092 89
all 11093
imp 11094 89
imp 11095 89
all 11096
imp 11097 89
spec 1109 127 10966
= 11091 10975
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
+ 542 163
= 11107 3621
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
all 11112
imp 11113 89
= 11107 1911
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
imp 10996 11121
imp 11114 11122
+ 549 1145
= 11124 1157
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
all 11129
imp 11130 89
= 11124 1148
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
imp 1155 11138
imp 11131 11139
all 11140
spec 1142 127 11016
spec 11141 17 11142
spec 11123 0 11143
= 2039 4869
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
all 11149
imp 11150 89
spec 11020 127 11022
= 70 542
imp 11153 89
all 11154
imp 11155 89
imp 4693 10996
imp 11156 11157
= 268 549
imp 11159 89
all 11160
imp 11161 89
imp 4559 1155
imp 11162 11163
all 11164
spec 1176 142 11037
spec 11165 17 11166
spec 11158 127 11167
mp 398 11168 2152
imp 4597 4672
spec 4752 127 4753
spec 11170 17 11171
mp 1980 11172 2152
mp 10174 11169 11173
mp 11151 11152 11174
mp 11106 11144 11175
mp 446 11058 2152
mp 10974 11176 11177
mp 11098 11099 11178
mp 527 11090 11179
mp 398 11180 2152
intro 11181
intro 11182
gen 11183
mp 1192 11069 11184
intro 11185
mp 1195 11068 11186
intro 11187
intro 11188
intro 11189
gen 11190
gen 11191
gen 11192
gen 11193
mp 1204 10965 11194
intro 11195
= 1146 3821
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
+ 17 10296
= 11204 1101
imp 11205 89
all 11206
imp 11207 89
spec 11201 0 2152
= 5012 3533
spec 11206 1 2152
= 11204 1
= 163 1
+ 0 163
= 1 11214
= 11214 1
+ 0 3198
spec 3 3198 2152
= 11214 2
refl 3533
law 11220
subst 11219 70 3198 9303 11221
subst 11216 11217 3198 11218 11222
subst 11215 3533 3198 11223 11221
subst 11213 3198 3533 11224 9303
subst 9302 70 5 2152 9305
subst 1253 70 3533 11225 11226
= 11204 25
refl 5012
law 11229
subst 11228 4235 0 10302 11230
subst 11212 2321 5 2327 11231
subst 11212 5 3533 11227 11232
mp 11210 11211 11233
intro 11234
mp 11208 11209 11235
intro 11236
mp 11203 2152 11237
intro 11238
gen 11239
mp 845 2152 11240
intro 11241
dne 11242
intro 11243
gen 11244
gen 11245
mp 1181 11196 11246
intro 11247
= 4686 4055
imp 11249 89
all 11250
imp 11251 89
imp 11252 89
all 11253
imp 11254 89
+ 542 4111
+ 394 4113
= 11256 11257
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
* 549 378
+ 394 11265
= 11266 4055
imp 11267 89
all 11268
imp 11269 89
spec 11262 69 2152
* 542 69
+ 142 11272
* 542 70
+ 127 11274
= 11273 11275
spec 11268 70 2152
= 11266 1
* 5585 5
+ 142 11279
* 5758 17
+ 394 11281
= 11282 1
+ 127 9516
* 5758 5
+ 142 11285
= 11286 1
* 1 5677
+ 11288 127
* 549 163
+ 142 11290
= 1 11291
= 11291 1
+ 127 11288
spec 5629 11288 5630
= 11291 143
= 11290 1
* 542 3198
* 549 7459
= 11299 1
* 1 5585
* 5 5758
= 11302 59
* 1 549
= 4054 11304
spec 66 542 2152
spec 11305 17 11306
refl 11301
law 11308
subst 11303 5585 5677 11307 11309
* 5646 17
* 5 549
* 11312 1
* 5 4054
= 11313 11314
spec 85 542 9795
spec 11315 17 11316
* 1972 17
* 4052 127
= 11319 9025
spec 11305 1 11306
refl 11318
law 11322
subst 11320 1972 5646 11321 11323
= 1 11319
* 4052 1
* 549 59
= 11326 11327
* 4111 1
* 720 59
= 11329 11330
all 11331
spec 86 542 2152
spec 11332 1 11333
spec 11328 17 11334
subst 11325 11318 11298 11335 11323
subst 11300 11318 11311 11324 11336
subst 11300 11311 11301 11317 11337
subst 11300 11301 11288 11310 11338
= 11290 4054
refl 11274
law 11341
subst 11340 70 3198 9303 11342
subst 11297 11298 11288 11339 11343
refl 11275
law 11345
subst 11296 11274 11288 11344 11346
subst 11293 11294 11289 11295 11347
subst 11292 11275 11289 11348 11346
= 11286 143
= 11285 1
* 5677 1
* 127 549
* 11353 5
= 11354 1
* 17 5646
* 127 11312
= 11357 1
* 3198 542
spec 9824 542 9825
* 70 542
* 163 549
= 11362 11304
refl 11361
law 11364
subst 11363 70 3198 9303 11365
= 1 11362
spec 9696 542 9835
subst 11367 11361 11356 11368 11365
subst 11358 11361 11359 11366 11369
subst 11358 11359 11288 11360 11370
* 17 1972
* 127 4052
= 11373 268
refl 11372
law 11375
subst 11374 1972 5646 11321 11376
* 11353 1
* 127 4054
= 11378 11379
spec 9833 542 9834
spec 11380 1 11381
subst 11355 11372 11356 11377 11382
subst 11355 11356 11288 11371 11383
= 11285 64
refl 9516
law 11386
subst 11385 5585 5677 11307 11387
subst 11351 11352 11288 11384 11388
refl 11284
law 11390
subst 11350 9516 11288 11389 11391
subst 11287 11294 11289 11295 11392
subst 11287 11289 11275 11349 11393
+ 142 64
= 3684 11395
= 1 5758
refl 5585
law 11398
subst 11397 5585 394 2152 11399
subst 11396 394 5585 11400 5659
subst 5656 11284 11275 11394 11401
subst 5684 1115 11275 11402 2152
+ 394 3198
= 11282 11404
refl 11280
law 11406
subst 11405 5585 394 2152 11407
subst 11283 1113 11275 11403 11408
* 5 5677
+ 11410 142
= 1 11282
+ 142 11410
spec 5687 11410 5688
= 11282 5274
= 11281 1
* 5677 5
* 11353 17
= 11418 1
* 17 5607
* 17 549
* 127 11421
= 11422 1
* 6686 542
= 9817 9840
spec 9697 17 9698
spec 11425 542 11426
* 69 542
* 378 549
= 11429 11304
refl 11428
law 11431
subst 11430 69 6686 9191 11432
= 1 11429
= 1332 9773
spec 9833 5 9834
spec 11435 542 11436
subst 11434 11428 11420 11437 11432
subst 11423 11428 11424 11433 11438
subst 11423 11424 11410 11427 11439
* 17 1970
* 549 17
* 127 11442
= 11443 268
spec 11305 5 11306
refl 11441
law 11446
subst 11444 1970 5607 11445 11447
spec 11380 5 11381
subst 11419 11441 11420 11448 11449
subst 11419 11420 11410 11440 11450
= 11281 3198
refl 11279
law 11453
subst 11452 5585 5677 11307 11454
subst 11416 11417 11410 11451 11455
subst 11415 11279 11410 11456 11407
subst 11283 11413 11411 11414 11457
subst 11412 11280 11411 11458 11407
= 11266 5274
= 11265 1
* 542 6686
* 549 1378
= 11463 1
* 5 5585
* 17 5758
= 11466 70
refl 11465
law 11468
subst 11467 5585 5677 11307 11469
* 5607 17
* 11421 1
* 17 4054
= 11472 11473
spec 9697 542 9698
spec 11474 17 11475
* 1970 17
* 11442 127
= 11478 9025
refl 11477
law 11480
subst 11479 1970 5607 11445 11481
= 1 11478
* 11442 1
* 549 70
= 11484 11485
spec 11332 5 11333
spec 11486 17 11487
subst 11483 11477 11462 11488 11481
subst 11464 11477 11471 11482 11489
subst 11464 11471 11465 11476 11490
subst 11464 11465 11410 11470 11491
= 11265 4054
refl 11272
law 11494
subst 11493 69 6686 9191 11495
subst 11461 11462 11410 11492 11496
refl 11273
law 11498
subst 11460 11272 11410 11497 11499
subst 11278 11413 11411 11414 11500
subst 11278 11411 11280 11459 11501
subst 11278 11280 11275 11409 11502
mp 11276 11277 11503
intro 11504
mp 11270 11271 11505
intro 11506
mp 11264 2152 11507
intro 11508
gen 11509
mp 1118 2152 11510
intro 11511
dne 11512
mp 11255 2152 11513
intro 11514
gen 11515
mp 1121 2152 11516
intro 11517
dne 11518
mp 3692 2152 11519
intro 11520
gen 11521
mp 1171 2152 11522
intro 11523
dne 11524
intro 11525
intro 11526
gen 11527
gen 11528
gen 11529
gen 11530
mp 1178 11248 11531
intro 11532
spec 10172 1 2152
= 1148 1146
spec 10162 5 2152
+ 142 4289
= 1 11537
refl 1146
law 11539
subst 11538 1146 1148 2152 11540
mp 11535 11536 11541
intro 11542
mp 10164 11534 11543
intro 11544
mp 10174 2152 11545
intro 11546
gen 11547
mp 1151 2152 11548
intro 11549
dne 11550
mp 10167 2152 11551
intro 11552
gen 11553
mp 1154 2152 11554
intro 11555
dne 11556
intro 11557
gen 11558
gen 11559
gen 11560
mp 1168 11533 11561
intro 11562
= 4696 11257
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
all 11568
imp 11569 89
+ 720 4618
+ 542 4620
= 11571 11572
imp 11573 89
all 11574
imp 11575 89
imp 11576 89
all 11577
imp 11578 89
* 720 148
+ 549 11580
= 11581 11257
imp 11582 89
all 11583
imp 11584 89
spec 11577 150 2152
* 549 150
+ 542 11587
* 549 25
+ 142 11589
= 11588 11590
spec 11583 25 2152
= 11581 1
+ 5759 4052
* 720 142
+ 549 11595
* 720 17
+ 11596 11597
= 11598 1
+ 394 11442
+ 11600 4052
+ 542 4358
+ 11602 11597
= 11603 1
+ 4686 11442
+ 542 11597
+ 11606 4358
= 11607 1
+ 4055 11442
+ 4112 4358
= 11610 1
+ 11421 142
+ 11304 11612
* 720 150
+ 394 11614
= 1 11615
= 11615 1
+ 11304 11421
+ 142 11618
* 5 720
* 127 720
+ 11620 11621
+ 394 11622
= 11623 1
+ 142 11421
+ 11304 11625
+ 394 11621
+ 11620 11627
+ 11620 1
= 11628 11629
spec 5687 11421 5688
refl 11626
law 11632
subst 11630 11625 11612 11631 11633
+ 394 11629
+ 11620 5274
= 11635 11636
+ 542 8
+ 5 5299
= 11638 11639
all 11640
spec 34 142 2152
spec 11641 11304 11642
spec 11637 11421 11643
subst 11624 11626 11613 11634 11644
= 11615 5274
= 11614 1
* 549 42
* 720 1891
= 11649 1
+ 4054 11442
+ 4111 4358
= 11652 1
+ 11304 11442
+ 11620 4358
= 11655 11629
* 1 720
= 4113 11657
spec 66 549 2152
spec 11658 17 11659
refl 11654
law 11661
subst 11656 11442 11421 11660 11662
+ 1 4358
= 11652 11664
spec 11658 1 11659
refl 11651
law 11667
subst 11665 4054 11304 11666 11668
subst 11653 11654 11618 11663 11669
* 720 8
+ 4111 4113
= 11671 11672
* 902 8
+ 4618 4620
= 11674 11675
all 11676
spec 74 549 2152
spec 11677 1 11678
spec 11673 17 11679
subst 11650 11651 11618 11670 11680
= 11614 4113
refl 11589
law 11683
subst 11682 25 42 5072 11684
subst 11647 11648 11618 11681 11685
refl 11590
law 11687
subst 11646 11589 11618 11686 11688
subst 11617 11619 11613 11645 11689
subst 11616 11590 11613 11690 11688
+ 11304 142
+ 11692 11421
+ 11620 394
+ 11694 11621
= 11695 1
+ 11694 1
= 11697 11636
* 17 902
+ 11699 5
+ 11700 1
+ 11699 8
= 11701 11702
all 11703
spec 23 11304 2152
spec 11704 142 11705
spec 11698 11421 11706
subst 11696 11626 11613 11634 11707
+ 11692 11442
+ 11694 4358
= 11710 11697
refl 11709
law 11712
subst 11711 11442 11421 11660 11713
= 11610 11664
= 4112 1
+ 142 11304
spec 5687 11304 5688
= 4112 5274
refl 4055
law 11720
subst 11719 4054 11304 11666 11721
subst 11716 11717 11692 11718 11722
refl 11609
law 11724
subst 11715 4055 11692 11723 11725
subst 11611 11709 11693 11714 11726
subst 11611 11693 11613 11708 11727
subst 11611 11613 11590 11691 11728
= 11607 11664
refl 11605
law 11731
subst 11730 4686 4055 2152 11732
subst 11608 11609 11590 11729 11733
+ 11421 394
+ 11312 11735
= 1 11607
+ 11312 394
+ 11738 11421
* 17 720
+ 11740 542
+ 11741 11621
= 11742 1
+ 394 11421
+ 11312 11744
+ 542 11621
+ 11740 11746
+ 11740 1
= 11747 11748
+ 1 542
= 5299 11750
spec 15 394 2152
spec 11751 11421 11752
refl 11745
law 11754
subst 11749 11744 11735 11753 11755
+ 11741 1
+ 11740 5299
= 11757 11758
* 127 902
+ 11760 5
+ 11761 1
+ 11760 8
= 11762 11763
all 11764
spec 23 11312 2152
spec 11765 394 11766
spec 11759 11421 11767
subst 11743 11745 11736 11756 11768
+ 11738 11442
+ 11741 4358
= 11771 11757
refl 11770
law 11773
subst 11772 11442 11421 11660 11774
= 11606 1
+ 394 11312
spec 11751 11312 11752
= 11606 5299
spec 11658 5 11659
refl 4686
law 11781
subst 11779 4052 11312 11780 11782
subst 11776 11777 11738 11778 11783
subst 11730 4686 11738 11784 11732
subst 11608 11770 11739 11775 11785
subst 11608 11739 11736 11769 11786
subst 11737 11605 11736 11787 11732
+ 11735 11312
+ 11621 542
+ 11790 11740
= 11791 1
+ 11421 11738
+ 11621 11748
+ 11621 1
+ 11740 11795
= 11794 11796
* 142 902
+ 11798 8
+ 11798 1
+ 5 11800
= 11799 11801
all 11802
spec 34 11421 2152
spec 11803 11312 11804
spec 11797 394 11805
+ 11421 11777
+ 542 11740
+ 11621 11808
= 11809 11795
refl 11807
law 11811
subst 11810 11777 11738 11778 11812
+ 11790 1
+ 11621 5299
= 11814 11815
+ 11798 5
+ 11817 1
= 11818 11799
all 11819
spec 23 11421 2152
spec 11820 394 11821
spec 11816 11312 11822
subst 11792 11807 11793 11813 11823
subst 11792 11793 11736 11806 11824
+ 11735 4052
+ 11790 11597
= 11827 11814
refl 11826
law 11829
subst 11828 4052 11312 11780 11830
+ 1 11597
= 11603 11832
= 11602 1
= 11602 5299
refl 11600
law 11836
subst 11835 11442 11421 11660 11837
subst 11834 11744 11735 11753 11838
refl 11601
law 11840
subst 11833 11600 11735 11839 11841
subst 11604 11826 11789 11831 11842
subst 11604 11789 11736 11825 11843
subst 11604 11736 11605 11788 11844
subst 11604 11605 11590 11734 11845
= 11598 11832
refl 11594
law 11848
subst 11847 5759 11600 2152 11849
subst 11599 11601 11590 11846 11850
+ 11353 542
+ 11312 11852
= 1 11598
+ 11852 11312
* 142 720
+ 11856 549
+ 11857 11740
= 11858 1
+ 11312 542
+ 11353 11860
+ 11856 11748
+ 11856 1
+ 11740 11863
= 11862 11864
* 394 902
+ 11866 8
+ 11866 1
+ 5 11868
= 11867 11869
all 11870
spec 34 11353 2152
spec 11871 11312 11872
spec 11865 542 11873
+ 542 11312
+ 11353 11875
+ 549 11740
+ 11856 11877
= 11878 11863
+ 549 1
+ 1 549
= 11880 11881
spec 15 542 2152
spec 11882 11312 11883
refl 11876
law 11885
subst 11879 11875 11860 11884 11886
+ 11857 1
+ 11856 11880
= 11888 11889
+ 11866 5
+ 11891 1
= 11892 11867
all 11893
spec 23 11353 2152
spec 11894 542 11895
spec 11890 11312 11896
subst 11859 11876 11861 11887 11897
subst 11859 11861 11853 11874 11898
+ 11852 4052
+ 11857 11597
= 11901 11888
refl 11900
law 11903
subst 11902 4052 11312 11780 11904
= 11596 1
+ 542 11353
spec 11882 11353 11883
= 11596 11880
spec 11658 127 11659
refl 5759
law 11911
subst 11909 5758 11353 11910 11912
subst 11906 11907 11852 11908 11913
subst 11847 5759 11852 11914 11849
subst 11599 11900 11855 11905 11915
subst 11599 11855 11853 11899 11916
subst 11854 11594 11853 11917 11849
+ 11312 11353
+ 542 11919
+ 11740 11856
+ 549 11921
= 11922 1
+ 11312 11907
+ 549 11856
+ 11740 11925
= 11926 11748
refl 11924
law 11928
subst 11927 11907 11852 11908 11929
+ 549 11748
+ 11740 11880
= 11931 11932
+ 720 8
+ 720 1
+ 5 11935
= 11934 11936
all 11937
spec 34 542 2152
spec 11938 11312 11939
spec 11933 11353 11940
subst 11923 11924 11853 11930 11941
= 11581 11880
= 11580 1
* 549 1891
* 720 1843
= 11946 1
+ 4052 5758
+ 11597 11595
= 11949 1
+ 11312 5758
+ 11740 11595
= 11952 11748
refl 11951
law 11954
subst 11953 5758 11353 11910 11955
+ 1 11595
= 11949 11957
refl 11948
law 11959
subst 11958 4052 11312 11780 11960
subst 11950 11951 11919 11956 11961
* 720 25
+ 11597 4113
= 11963 11964
spec 11677 5 11678
spec 11965 127 11966
subst 11947 11948 11919 11962 11967
= 11580 4113
spec 5629 5 5630
refl 11587
law 11971
subst 11969 150 1891 11970 11972
subst 11944 11945 11919 11968 11973
refl 11588
law 11975
subst 11943 11587 11919 11974 11976
subst 11593 11920 11853 11942 11977
subst 11593 11853 11594 11918 11978
subst 11593 11594 11590 11851 11979
mp 11591 11592 11980
intro 11981
mp 11585 11586 11982
intro 11983
mp 11579 2152 11984
intro 11985
gen 11986
mp 11251 2152 11987
intro 11988
dne 11989
mp 11570 2152 11990
intro 11991
gen 11992
mp 11254 2152 11993
intro 11994
dne 11995
mp 4915 2152 11996
intro 11997
gen 11998
mp 1118 2152 11999
intro 12000
dne 12001
mp 4908 2152 12002
intro 12003
gen 12004
mp 1121 2152 12005
intro 12006
dne 12007
intro 12008
intro 12009
gen 12010
gen 12011
gen 12012
gen 12013
mp 1144 11563 12014
intro 12015
+ 127 161
= 1147 12017
imp 12018 89
all 12019
imp 12020 89
= 1147 161
imp 12022 89
all 12023
imp 12024 89
= 1114 5279
imp 12026 89
all 12027
imp 12028 89
= 1114 142
imp 12030 89
all 12031
imp 12032 89
imp 12029 12033
imp 5323 12034
= 1972 18
imp 12036 89
all 12037
imp 12038 89
= 1972 17
imp 12040 89
all 12041
imp 12042 89
imp 12039 12043
imp 5364 12044
all 12045
spec 1098 127 2152
spec 12046 17 12047
spec 12035 163 12048
= 163 163
spec 12023 5 2152
refl 163
law 12052
mp 12050 12051 12053
intro 12054
mp 12025 12049 12055
= 268 1100
spec 12019 1 2152
= 1145 1
= 1 12017
refl 1100
law 12061
subst 12060 1100 1101 2152 12062
+ 0 1145
= 1 12064
= 12064 1
+ 0 9025
spec 3 9025 2152
= 12064 2
refl 1101
law 12070
subst 12069 268 9025 9801 12071
subst 12066 12067 9025 12068 12072
subst 12065 1101 9025 12073 12071
subst 12059 9025 1101 12074 9801
subst 12059 1101 1100 12063 12075
mp 12057 12058 12076
intro 12077
mp 12021 12056 12078
mp 1172 2152 12079
intro 12080
gen 12081
mp 1104 2152 12082
intro 12083
dne 12084
mp 272 2152 12085
intro 12086
gen 12087
mp 1107 2152 12088
intro 12089
dne 12090
intro 12091
gen 12092
gen 12093
mp 1111 12016 12094
intro 12095
= 268 5119
imp 12097 89
all 12098
imp 12099 89
= 1147 18
imp 12101 89
all 12102
imp 12103 89
imp 12104 4148
imp 8450 12105
= 1114 18
imp 12107 89
all 12108
imp 12109 89
imp 12110 5323
imp 9121 12111
all 12112
spec 1093 17 2152
spec 12113 1 12114
spec 12106 5 12115
mp 850 12116 2152
spec 2314 1 2315
subst 4148 8 13 12118 2152
mp 12100 12117 12119
intro 12120
intro 12121
gen 12122
gen 12123
gen 12124
mp 1099 12096 12125
intro 12126
= 1147 1864
imp 12128 89
all 12129
= 1114 127
imp 12131 89
all 12132
imp 12133 89
+ 5491 1
= 12135 142
imp 12136 89
all 12137
imp 12138 89
spec 102 142 2152
subst 5364 0 17 2409 12140
intro 12141
spec 999 17 2152
+ 0 142
= 5221 12144
imp 12145 89
all 12146
imp 12147 89
+ 0 5
= 5637 12149
imp 12150 89
all 12151
imp 12152 89
= 143 0
imp 12154 89
all 12155
imp 12156 89
imp 12153 12157
+ 505 1
= 12159 18
imp 12160 89
all 12161
imp 12162 89
imp 12163 8637
all 12164
spec 181 17 2152
spec 12165 0 12166
spec 12158 127 12167
= 12135 12144
imp 12169 89
all 12170
imp 12171 89
= 5221 5491
imp 12173 89
all 12174
imp 12175 89
+ 394 142
= 5235 12177
imp 12178 89
all 12179
imp 12180 89
+ 12177 1
= 12182 5
imp 12183 89
all 12184
imp 12185 89
imp 12186 5247
imp 12181 12187
+ 0 127
spec 5262 1864 5263
spec 12188 12189 12190
= 1845 1864
= 5220 1
imp 12193 5247
spec 125 1845 2152
spec 12194 1864 12195
= 1 5491
spec 5629 17 5630
refl 1864
law 12199
subst 12197 1864 1845 12198 12200
mp 12192 12196 12201
mp 12176 12191 12202
= 143 12144
imp 12204 89
all 12205
imp 12206 89
= 12182 394
imp 12208 89
all 12209
imp 12210 89
imp 5278 12186
imp 12211 12212
+ 542 394
+ 12214 1
= 12215 17
imp 12216 89
all 12217
imp 12218 89
= 12215 5
imp 12220 89
all 12221
imp 12222 89
imp 123 12223
imp 12219 12224
all 12225
spec 140 1864 2152
spec 12226 127 12227
spec 12213 12189 12228
mp 12139 12229 2152
= 127 12189
imp 4300 5278
spec 125 127 2152
spec 12232 12189 12233
= 1 12144
spec 3 127 2152
refl 12189
law 12237
subst 12235 12189 127 12236 12238
mp 12231 12234 12239
mp 12207 12230 12240
mp 12172 12203 12241
mp 12148 12168 12242
mp 8382 12143 12243
mp 1025 12142 12244
intro 12245
= 4295 142
imp 12247 89
all 12248
imp 12249 89
= 12135 1112
imp 12251 89
all 12252
imp 12253 89
= 12182 5585
imp 12255 89
all 12256
imp 12257 89
= 6915 5
imp 12259 89
all 12260
imp 12261 89
imp 12262 12186
imp 12258 12263
spec 12226 1147 12227
spec 12264 127 12265
= 1864 1147
= 5491 1
imp 12268 12186
spec 125 1864 2152
spec 12269 1147 12270
= 1 1112
refl 1147
law 12273
subst 12272 1147 1864 2152 12274
mp 12267 12271 12275
mp 12254 12266 12276
= 6823 142
imp 12278 89
all 12279
imp 12280 89
= 4295 4289
imp 12282 89
all 12283
imp 12284 89
= 6915 4310
imp 12286 89
all 12287
imp 12288 89
+ 4310 1
= 12290 5
imp 12291 89
all 12292
imp 12293 89
imp 12294 12262
imp 12289 12295
+ 5758 1
= 12297 17
imp 12298 89
all 12299
imp 12300 89
= 12297 5
imp 12302 89
all 12303
imp 12304 89
imp 123 12305
imp 12301 12306
all 12307
spec 140 1147 2152
spec 12308 1145 12309
spec 12296 127 12310
= 5299 542
imp 12312 89
all 12313
imp 12314 89
= 6915 1970
imp 12316 89
all 12317
imp 12318 89
imp 123 12319
imp 12315 12320
= 11880 549
imp 12322 89
all 12323
imp 12324 89
+ 11442 1
= 12326 4052
imp 12327 89
all 12328
imp 12329 89
imp 123 12330
imp 12325 12331
all 12332
= 11935 127
imp 12334 89
all 12335
imp 12336 89
+ 11597 1
= 12338 163
imp 12339 89
all 12340
imp 12341 89
imp 123 12342
imp 12337 12343
all 12344
all 12345
spec 172 142 2152
spec 12346 142 12347
spec 12333 1 12348
spec 12321 5 12349
spec 107 142 2152
mp 5289 12350 12351
imp 302 294
spec 221 5 2152
spec 12353 1 12354
mp 215 12355 2152
mp 219 12352 12356
mp 12285 12311 12357
= 1145 127
= 4289 1
imp 12360 12294
spec 125 1145 2152
spec 12361 127 12362
mp 12359 12363 2152
mp 12281 12358 12364
mp 12250 12277 12365
mp 12139 12246 12366
mp 12134 2152 12367
intro 12368
= 1972 142
imp 12370 89
all 12371
imp 12372 89
spec 12371 1 2152
= 5090 5491
+ 1 1970
= 12376 5628
= 1970 142
imp 12377 12378
+ 1 11442
= 12380 13
= 11442 5
imp 12381 12382
all 12383
spec 46 1114 2152
spec 12384 127 12385
spec 12379 142 12386
= 1971 1
+ 4289 1114
+ 4310 1970
= 12390 1
* 394 25
* 542 150
= 12393 1
= 12393 1972
refl 12392
law 12396
subst 12395 25 5 2152 12397
subst 12394 1112 5491 2152 12398
= 1 12393
* 542 128
+ 4310 1972
= 12401 12402
* 549 8
+ 4052 4054
= 12404 12405
all 12406
spec 74 394 2152
spec 12407 17 12408
spec 12403 1 12409
subst 12400 12392 12389 12410 12397
subst 12391 12392 5491 12399 12411
= 1971 12376
= 1 4310
refl 4289
law 12415
subst 12414 4289 142 2152 12416
refl 5090
law 12418
subst 12413 142 4289 12417 12419
subst 12388 12389 5491 12412 12420
mp 12375 12387 12421
mp 12131 12374 12422
intro 12423
mp 12373 2152 12424
intro 12425
gen 12426
mp 122 2152 12427
intro 12428
dne 12429
mp 12134 2152 12430
intro 12431
mp 215 12369 12432
intro 12433
dne 12434
mp 12134 2152 12435
intro 12436
gen 12437
mp 12130 2152 12438
intro 12439
dne 12440
mp 8450 2152 12441
intro 12442
gen 12443
mp 271 2152 12444
intro 12445
dne 12446
intro 12447
intro 12448
gen 12449
gen 12450
gen 12451
mp 1094 12127 12452
intro 12453
mp 1069 2152 2152
intro 12455
intro 12456
mp 1071 2152 12457
intro 12458
dne 12459
mp 1068 12460 2429
intro 12461
dne 12462
mp 298 2152 12463
mp 1071 2152 11061
intro 12465
dne 12466
mp 446 2152 12467
imp 527 446
imp 398 12469
all 12470
imp 12471 89
imp 2029 12472
imp 12473 89
imp 12474 89
imp 3449 12475
mp 12474 2152 2152
intro 12477
intro 12478
mp 12476 2152 12479
intro 12480
dne 12481
mp 12471 2152 2152
intro 12483
intro 12484
mp 12473 12482 12485
intro 12486
dne 12487
spec 12470 1 12488
mp 527 12489 2152
mp 446 12490 2152
intro 12491
intro 12492
gen 12493
mp 1075 12468 12494
intro 12495
mp 1078 12464 12496
intro 12497
intro 12498
gen 12499
gen 12500
gen 12501
mp 1085 12454 12502
intro 12503
imp 1039 89
all 12505
imp 12506 89
imp 10330 89
all 12508
imp 12509 89
spec 12508 1 2152
imp 1214 10330
imp 1251 10356
all 12513
imp 10449 10383
all 12515
all 12516
spec 1043 127 2152
spec 12517 17 12518
spec 12514 5 12519
spec 12512 1 12520
mp 1015 12521 2152
mp 1039 12511 12522
intro 12523
mp 12510 2152 12524
intro 12525
gen 12526
mp 1017 2152 12527
intro 12528
dne 12529
mp 12507 2152 12530
intro 12531
gen 12532
mp 1020 10858 12533
intro 12534
dne 12535
mp 1061 2152 12536
intro 12537
= 5 5
imp 206 12539
+ 59 17
= 12541 17
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
imp 201 12546
imp 12547 89
imp 259 12548
imp 12549 89
imp 12540 12550
imp 12551 89
spec 1059 5 2152
intro 2232
mp 12540 2152 12554
mp 12549 12555 10918
intro 12556
mp 12552 12553 12557
intro 12558
mp 1061 2152 12559
intro 12560
mp 207 12538 12561
intro 12562
dne 12563
gen 12564
gen 12565
mp 1063 12504 12566
intro 12567
mp 1027 2152 10951
mp 453 2152 10945
spec 1030 5 2152
mp 1014 2152 10464
intro 12572
dne 12573
mp 1012 12571 12574
intro 12575
mp 1032 12570 12576
intro 12577
intro 12578
mp 1036 12569 12579
intro 12580
intro 12581
gen 12582
gen 12583
gen 12584
gen 12585
mp 1044 12568 12586
intro 12587
imp 10260 89
all 12589
imp 12590 89
imp 10272 89
all 12592
imp 12593 89
subst 980 5 208 2152 2232
+ 10666 5
= 12596 142
imp 12597 89
all 12598
imp 12599 89
imp 12600 89
imp 5846 12601
imp 12602 89
imp 12603 89
all 12604
spec 330 1 2152
spec 329 17 12606
+ 7424 1
= 12608 394
imp 12609 89
imp 8851 12610
imp 12611 89
imp 12612 89
all 12613
imp 12614 89
imp 12615 89
all 12616
imp 12617 89
= 7 593
imp 12619 89
all 12620
imp 12621 89
+ 598 1
= 12623 542
imp 12624 89
imp 12622 12625
imp 12626 89
imp 12627 89
all 12628
imp 12629 89
imp 12630 89
all 12631
imp 12632 89
spec 12631 1 2152
imp 616 12598
imp 12635 89
spec 12613 5 2152
mp 616 2152 2152
mp 12597 12638 2152
intro 12639
mp 12636 12637 12640
intro 12641
mp 12615 12634 12642
intro 12643
mp 12633 2152 12644
intro 12645
gen 12646
mp 12599 2152 12647
intro 12648
dne 12649
intro 12650
mp 12600 2152 2152
intro 12652
intro 12653
mp 12602 2152 12654
intro 12655
dne 12656
mp 12600 12651 12657
intro 12658
mp 5846 2152 2152
intro 12660
intro 12661
mp 12602 2152 12662
intro 12663
dne 12664
mp 5846 12659 12665
intro 12666
mp 12603 12667 2152
mp 12618 2152 12668
intro 12669
gen 12670
mp 12605 12607 12671
intro 12672
dne 12673
subst 12594 208 5 12595 12674
mp 12591 2152 12675
intro 12676
gen 12677
mp 211 2170 12678
intro 12679
dne 12680
intro 12681
gen 12682
gen 12683
mp 1024 12588 12684
intro 12685
mp 102 2152 9631
mp 92 2152 5974
intro 2152
intro 12689
gen 12690
mp 1003 12688 12691
intro 12692
mp 1006 12687 12693
intro 12694
gen 12695
mp 1010 12686 12696
intro 12697
spec 228 0 2601
mp 998 12699 2152
mp 112 12700 5823
intro 12701
gen 12702
mp 1000 12698 12703
intro 12704
mp 979 7732 8373
mp 7731 12706 7734
intro 12707
mp 1658 7749 12708
intro 12709
mp 987 2152 12710
mp 988 12711 9349
intro 12712
intro 12713
intro 12714
gen 12715
gen 12716
mp 995 12705 12717
intro 12718
mp 966 2180 2640
mp 2176 12720 2242
intro 12721
spec 961 1 2152
mp 960 12723 2152
mp 757 12722 12724
intro 12725
intro 12726
gen 12727
mp 975 12719 12728
intro 12729
spec 955 1 2152
spec 954 51 12731
mp 960 12732 2152
mp 97 12733 9327
intro 12734
gen 12735
mp 962 12730 12736
intro 12737
imp 207 136
imp 850 12739
spec 945 5 2152
spec 12740 1 12741
mp 846 12742 2152
mp 207 12743 2152
mp 123 5035 12744
mp 1713 2365 2152
mp 219 12745 12746
mp 119 2152 12747
intro 12748
subst 119 0 5 2233 2152
intro 12750
= 48 17
imp 12752 89
all 12753
imp 12754 89
spec 951 5 2152
subst 446 1 0 2152 2152
mp 12755 12756 12757
mp 1045 12751 12758
subst 770 1 5 12759 2241
mp 119 2152 12760
intro 12761
mp 207 12749 12762
intro 12763
dne 12764
mp 119 2152 12765
intro 12766
subst 1253 0 1 5404 2152
intro 12768
mp 206 12769 7169
mp 119 2152 12770
intro 12771
mp 1713 12767 12772
intro 12773
dne 12774
intro 12775
intro 12776
gen 12777
gen 12778
mp 956 12738 12779
intro 12780
= 1 1921
refl 48
law 12783
subst 12782 48 5 2152 12784
subst 1253 48 0 4954 12785
mp 1045 2152 12786
intro 12787
gen 12788
mp 949 2152 12789
intro 12790
dne 12791
intro 12792
gen 12793
mp 952 12781 12794
intro 12795
= 10253 17
imp 12797 89
all 12798
imp 12799 89
= 128 163
imp 12801 89
all 12802
imp 12803 89
= 143 161
imp 12805 89
all 12806
imp 12807 89
= 162 5
imp 12809 89
all 12810
imp 12811 89
imp 12812 665
imp 12808 12813
spec 8640 70 8641
spec 12814 5 12815
= 143 1145
imp 12817 89
all 12818
imp 12819 89
imp 259 12820
spec 289 17 2152
spec 12821 1 12822
mp 259 12823 5828
mp 12804 12816 12824
imp 11213 12812
spec 125 70 2152
spec 12826 5 12827
mp 843 12828 2152
mp 12800 12825 12829
intro 12830
= 163 268
subst 12832 1 0 2152 9305
subst 11213 4235 0 10302 12833
subst 1253 70 0 12834 11226
mp 1045 2152 12835
intro 12836
mp 207 12831 12837
mp 132 2152 12838
intro 12839
gen 12840
mp 845 2152 12841
intro 12842
dne 12843
intro 12844
intro 12845
gen 12846
gen 12847
mp 946 12796 12848
intro 12849
* 593 542
s 12851
= 7 12852
imp 12853 89
all 12854
imp 12855 89
* 1 12852
+ 12857 5
= 549 12858
imp 12859 89
all 12860
imp 12861 89
imp 12862 89
imp 12856 12863
imp 12864 89
imp 10642 846
imp 12865 12866
imp 5289 12867
imp 5211 850
imp 729 12869
imp 9964 12870
all 12871
* 7764 549
s 12873
= 7 12874
imp 12875 89
all 12876
imp 12877 89
* 1 12874
+ 12879 5
= 720 12880
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
imp 12878 12885
imp 12886 89
= 143 183
imp 12888 89
all 12889
imp 12890 89
imp 12891 850
imp 12887 12892
imp 713 12893
all 12894
imp 12872 12895
all 12896
imp 8382 846
imp 8280 12898
imp 4794 12899
all 12900
ind 12872
* 51 720
s 12903
= 184 12904
imp 12905 89
all 12906
imp 12907 89
* 1 12904
+ 12909 17
= 902 12910
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
imp 12908 12915
imp 12916 89
= 7 12904
imp 12918 89
all 12919
imp 12920 89
+ 12909 5
= 902 12922
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
imp 12921 12927
imp 12928 89
imp 12929 119
imp 12917 12930
all 12931
* 313 902
s 12933
= 184 12934
imp 12935 89
all 12936
imp 12937 89
* 1 12934
+ 12939 17
= 4378 12940
imp 12941 89
all 12942
imp 12943 89
imp 12944 89
imp 12938 12945
imp 12946 89
= 7 12934
imp 12948 89
all 12949
imp 12950 89
+ 12939 5
= 4378 12952
imp 12953 89
all 12954
imp 12955 89
imp 12956 89
imp 12951 12957
imp 12958 89
imp 12959 119
imp 12947 12960
all 12961
all 12962
= 8754 492
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
imp 490 12968
imp 12969 89
= 8754 647
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
imp 646 12975
imp 12976 89
imp 12977 119
imp 12970 12978
all 12979
all 12980
all 12981
spec 660 542 2152
spec 12982 394 12983
spec 12963 0 12984
spec 12932 1 12985
spec 8311 5 12986
mp 8280 12987 2152
mp 8268 12988 2152
subst 770 1 5 12989 2241
subst 850 5 1 12990 9347
intro 12991
* 6 549
s 12993
= 695 12994
imp 12995 89
all 12996
imp 12997 89
* 1 12994
+ 12999 127
= 720 13000
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
imp 12998 13005
imp 13006 89
subst 13007 17 0 2152 2152
mp 8268 12992 13008
intro 13009
spec 6042 0 6043
mp 8382 13011 2152
mp 3787 13012 3791
mp 1025 13010 13013
intro 13014
intro 13015
intro 13016
gen 13017
mp 12901 12902 13018
= 127 6
imp 13020 89
imp 8324 89
all 13022
* 183 902
s 13024
= 7 13025
imp 13026 89
all 13027
imp 13028 89
* 1 13025
+ 13030 5
= 4378 13031
imp 13032 89
all 13033
imp 13034 89
imp 13035 89
imp 13029 13036
imp 13037 89
imp 13038 89
all 13039
imp 13040 89
= 8754 348
imp 13042 89
all 13043
imp 13044 89
imp 13045 89
imp 337 13046
imp 13047 89
imp 13048 89
all 13049
imp 13050 89
all 13051
spec 365 549 2152
spec 13052 542 13053
spec 13041 5 13054
imp 846 5364
imp 12043 13056
all 13057
spec 854 127 2152
spec 13058 1 13059
spec 9455 5 13060
= 128 549
imp 13062 89
all 13063
imp 13064 89
= 143 720
imp 13066 89
all 13067
imp 13068 89
* 591 902
s 13070
= 7 13071
imp 13072 89
all 13073
imp 13074 89
* 1 13071
+ 13076 5
= 4378 13077
imp 13078 89
all 13079
imp 13080 89
imp 13081 89
imp 13075 13082
imp 13083 89
= 5299 142
imp 13085 89
all 13086
imp 13087 89
imp 13088 5323
imp 13084 13089
imp 13069 13090
spec 13091 1 2152
spec 8633 542 8642
mp 5205 13093 8644
mp 895 13094 2152
mp 13065 13092 13095
mp 8324 13096 2152
= 2250 313
imp 13098 89
all 13099
imp 13100 89
= 2262 6
imp 13102 89
all 13103
imp 13104 89
imp 13105 10646
spec 282 142 2152
spec 13106 17 13107
= 142 183
imp 13109 89
= 5274 313
imp 13111 89
all 13112
imp 13113 89
imp 4322 2270
imp 10646 13115
spec 225 142 2152
spec 13116 183 13117
mp 13114 13118 2152
mp 13110 13119 2152
mp 13101 13108 13120
mp 6822 13097 13121
mp 4148 13061 13122
imp 8698 846
imp 8743 846
all 13125
spec 858 17 2152
spec 13126 1 13127
spec 13124 5 13128
= 184 913
imp 13130 89
all 13131
imp 13132 89
+ 918 17
= 902 13134
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
imp 13133 13139
imp 13140 89
= 592 720
imp 13142 89
all 13143
imp 13144 89
= 184 13071
imp 13146 89
all 13147
imp 13148 89
+ 13076 17
= 4378 13150
imp 13151 89
all 13152
imp 13153 89
imp 13154 89
imp 13149 13155
imp 13156 89
* 7801 902
s 13158
= 7 13159
imp 13160 89
all 13161
imp 13162 89
* 1 13159
+ 13164 5
= 4378 13165
imp 13166 89
all 13167
imp 13168 89
imp 13169 89
imp 13163 13170
imp 13171 89
imp 13172 8698
imp 13157 13173
imp 13145 13174
= 2250 902
imp 13176 89
all 13177
imp 13178 89
* 593 4378
s 13180
= 184 13181
imp 13182 89
all 13183
imp 13184 89
* 1 13181
+ 13186 17
= 8754 13187
imp 13188 89
all 13189
imp 13190 89
imp 13191 89
imp 13185 13192
imp 13193 89
* 8721 4378
s 13195
= 7 13196
imp 13197 89
all 13198
imp 13199 89
* 1 13196
+ 13201 5
= 8754 13202
imp 13203 89
all 13204
imp 13205 89
imp 13206 89
imp 13200 13207
imp 13208 89
imp 13209 8743
imp 13194 13210
imp 13179 13211
all 13212
= 695 4378
imp 13214 89
all 13215
imp 13216 89
* 313 8754
s 13218
= 184 13219
imp 13220 89
all 13221
imp 13222 89
v n12
* 1 13219
+ 13225 17
= 13224 13226
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
imp 13223 13231
imp 13232 89
* 814 8754
s 13234
= 7 13235
imp 13236 89
all 13237
imp 13238 89
* 1 13235
+ 13240 5
= 13224 13241
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
imp 13239 13246
imp 13247 89
imp 13248 774
imp 13233 13249
imp 13217 13250
all 13251
all 13252
spec 13253 17 2152
spec 13213 1 13254
spec 13175 5 13255
mp 895 13256 2152
mp 8324 13257 2152
mp 13141 13258 2152
mp 8465 13129 13259
mp 298 13123 13260
mp 8450 2152 13261
intro 13262
gen 13263
mp 13023 13055 13264
intro 13265
dne 13266
mp 850 2152 13267
intro 13268
= 695 12874
imp 13270 89
all 13271
imp 13272 89
+ 12879 127
= 720 13274
imp 13275 89
all 13276
imp 13277 89
imp 13278 89
imp 13273 13279
imp 13280 89
imp 926 119
imp 13141 13282
= 184 13159
imp 13284 89
all 13285
imp 13286 89
+ 13164 17
= 4378 13288
imp 13289 89
all 13290
imp 13291 89
imp 13292 89
imp 13287 13293
imp 13294 89
imp 13172 119
imp 13295 13296
all 13297
= 7 8749
imp 13299 89
all 13300
imp 13301 89
+ 8755 5
= 8754 13303
imp 13304 89
all 13305
imp 13306 89
imp 13307 89
imp 13302 13308
imp 13309 89
imp 13310 119
imp 8763 13311
all 13312
all 13313
= 13224 492
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
imp 490 13319
imp 13320 89
= 13224 647
imp 13322 89
all 13323
imp 13324 89
imp 13325 89
imp 646 13326
imp 13327 89
imp 13328 119
imp 13321 13329
all 13330
all 13331
all 13332
spec 660 549 2152
spec 13333 542 13334
spec 13314 6 13335
spec 13298 1 13336
spec 13283 17 13337
mp 12887 13338 2152
mp 13281 13339 2152
subst 770 1 17 13340 2241
spec 92 17 2152
subst 4148 17 1 13341 13342
intro 13343
* 6 720
s 13345
= 592 13346
imp 13347 89
all 13348
imp 13349 89
* 1 13346
+ 13351 142
= 902 13352
imp 13353 89
all 13354
imp 13355 89
imp 13356 89
imp 13350 13357
imp 13358 89
subst 13359 127 6 2152 2152
mp 13281 13344 13360
mp 850 2152 13361
intro 13362
mp 13021 13269 13363
intro 13364
dne 13365
intro 13366
intro 13367
intro 13368
gen 13369
intro 13370
gen 13371
mp 12897 13019 13372
spec 12872 127 13373
spec 12868 17 13374
spec 107 127 2152
mp 5273 13375 13376
mp 887 13377 2152
mp 891 13378 2152
intro 13379
intro 13380
intro 13381
intro 13382
gen 13383
gen 13384
gen 13385
gen 13386
gen 13387
gen 13388
mp 942 12850 13389
intro 13390
mp 769 6036 2152
subst 770 1 5 13392 2241
subst 850 5 1 13393 9347
mp 846 2152 13394
intro 13395
mp 768 2152 2152
intro 13397
intro 13398
mp 773 2152 13399
intro 13400
dne 13401
mp 765 13402 2152
subst 770 1 766 13403 2241
= 766 766
= 70 1481
imp 13406 89
spec 13407 183 2152
refl 766
law 13409
mp 13405 13408 13410
intro 13411
subst 850 766 1 13404 13412
mp 846 2152 13413
intro 13414
mp 769 13396 13415
intro 13416
dne 13417
intro 13418
gen 13419
gen 13420
gen 13421
mp 859 13391 13422
intro 13423
= 9806 17
spec 12132 59 2152
* 394 69
= 13427 1
* 4289 5
= 13429 1
= 13429 64
refl 9563
law 13432
subst 13431 1145 127 2152 13433
subst 13430 268 17 2152 13434
= 1 13429
* 394 70
= 9510 13437
* 1970 1
* 542 59
= 13439 13440
all 13441
spec 86 142 2152
spec 13442 5 13443
spec 13438 1 13444
subst 13436 9563 9806 13445 13433
subst 13428 9563 17 13435 13446
mp 13425 13426 13447
intro 13448
mp 12134 2152 13449
intro 13450
gen 13451
mp 271 2152 13452
intro 13453
dne 13454
mp 8450 2152 13455
intro 13456
gen 13457
mp 271 2152 13458
intro 13459
dne 13460
intro 13461
intro 13462
gen 13463
gen 13464
gen 13465
mp 855 13424 13466
intro 13467
imp 654 259
imp 5269 13469
imp 872 259
imp 891 13471
all 13472
* 7764 394
s 13474
= 7 13475
imp 13476 89
all 13477
imp 13478 89
* 1 13475
+ 13480 5
= 542 13481
imp 13482 89
all 13483
imp 13484 89
imp 13485 89
imp 13479 13486
imp 13487 89
imp 13488 259
imp 1296 13489
all 13490
imp 13473 13491
all 13492
= 7 1506
imp 13494 89
all 13495
imp 13496 89
+ 1511 5
= 394 13498
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
imp 13497 13503
imp 13504 89
imp 13505 259
imp 3787 13506
all 13507
ind 13473
= 184 8209
imp 13510 89
all 13511
imp 13512 89
+ 8214 17
= 542 13514
imp 13515 89
all 13516
imp 13517 89
imp 13518 89
imp 13513 13519
imp 13520 89
imp 8222 119
imp 13521 13522
all 8282
imp 8412 119
imp 1538 13525
all 13526
all 13527
= 902 492
imp 13529 89
all 13530
imp 13531 89
imp 13532 89
imp 490 13533
imp 13534 89
= 902 647
imp 13536 89
all 13537
imp 13538 89
imp 13539 89
imp 646 13540
imp 13541 89
imp 13542 119
imp 13535 13543
all 13544
all 13545
all 13546
spec 660 142 2152
spec 13547 127 13548
spec 13528 0 13549
spec 13524 1 13550
spec 13523 51 13551
mp 13505 13552 2152
mp 1519 13553 2152
subst 770 1 51 13554 2241
subst 259 51 1 13555 3486
intro 13556
intro 13557
gen 13558
mp 13508 13509 13559
= 7 800
imp 13561 89
all 13562
imp 13563 89
+ 805 5
= 549 13565
imp 13566 89
all 13567
imp 13568 89
imp 13569 89
imp 13564 13570
imp 13571 89
imp 13572 89
all 13573
imp 729 89
all 13575
imp 13576 89
= 902 348
imp 13578 89
all 13579
imp 13580 89
imp 13581 89
imp 337 13582
imp 13583 89
imp 13584 89
all 13585
imp 13586 89
all 13587
spec 365 394 2152
spec 13588 142 13589
spec 13577 5 13590
imp 8698 259
imp 255 13592
imp 8743 259
imp 255 13594
all 13595
spec 778 17 2152
spec 13596 1 13597
spec 13593 5 13598
= 143 542
imp 13600 89
all 13601
imp 13602 89
* 591 549
s 13604
= 7 13605
imp 13606 89
all 13607
imp 13608 89
* 1 13605
+ 13610 5
= 720 13611
imp 13612 89
all 13613
imp 13614 89
imp 13615 89
imp 13609 13616
imp 13617 89
imp 13618 259
imp 13603 13619
spec 13620 1 2152
spec 8633 142 8642
mp 5205 13622 8644
mp 798 13623 2152
mp 10642 13621 13624
mp 13572 13625 2152
mp 259 13599 13626
= 184 816
imp 13628 89
all 13629
imp 13630 89
+ 821 17
= 549 13632
imp 13633 89
all 13634
imp 13635 89
imp 13636 89
imp 13631 13637
imp 13638 89
= 592 542
imp 13640 89
all 13641
imp 13642 89
= 184 13605
imp 13644 89
all 13645
imp 13646 89
+ 13610 17
= 720 13648
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
imp 13647 13653
imp 13654 89
* 7801 549
s 13656
= 7 13657
imp 13658 89
all 13659
imp 13660 89
* 1 13657
+ 13662 5
= 720 13663
imp 13664 89
all 13665
imp 13666 89
imp 13667 89
imp 13661 13668
imp 13669 89
imp 13670 8698
imp 13655 13671
imp 13643 13672
= 2250 549
imp 13674 89
all 13675
imp 13676 89
* 593 720
s 13678
= 184 13679
imp 13680 89
all 13681
imp 13682 89
* 1 13679
+ 13684 17
= 902 13685
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
imp 13683 13690
imp 13691 89
* 8721 720
s 13693
= 7 13694
imp 13695 89
all 13696
imp 13697 89
* 1 13694
+ 13699 5
= 902 13700
imp 13701 89
all 13702
imp 13703 89
imp 13704 89
imp 13698 13705
imp 13706 89
imp 13707 8743
imp 13692 13708
imp 13677 13709
all 13710
* 814 902
s 13712
= 7 13713
imp 13714 89
all 13715
imp 13716 89
* 1 13713
+ 13718 5
= 4378 13719
imp 13720 89
all 13721
imp 13722 89
imp 13723 89
imp 13717 13724
imp 13725 89
imp 13726 774
imp 12947 13727
imp 4331 13728
all 13729
all 13730
spec 13731 17 2152
spec 13711 1 13732
spec 13673 5 13733
mp 798 13734 2152
mp 13572 13735 2152
mp 13639 13736 2152
mp 8465 13627 13737
mp 255 2152 13738
intro 13739
gen 13740
mp 13574 13591 13741
intro 13742
dne 13743
intro 13744
intro 13745
gen 13746
intro 13747
gen 13748
mp 13493 13560 13749
spec 13473 5 13750
spec 13470 1 13751
mp 6797 13752 6843
mp 355 13753 2152
intro 13754
intro 13755
intro 13756
gen 13757
gen 13758
gen 13759
gen 13760
mp 842 13468 13761
intro 13762
subst 259 5 1 13393 2152
mp 259 2152 13764
intro 13765
= 246 163
imp 13767 89
all 13768
imp 13769 89
imp 259 13770
imp 523 13771
spec 266 5 2152
spec 13772 183 13773
mp 255 13774 2152
spec 250 17 2152
mp 3775 13775 13776
subst 259 766 1 13404 13777
mp 259 2152 13778
intro 13779
mp 769 13766 13780
intro 13781
dne 13782
intro 13783
intro 13784
gen 13785
gen 13786
gen 13787
mp 779 13763 13788
intro 13789
imp 259 8482
all 13791
= 5291 5
imp 13793 89
all 13794
imp 13795 89
imp 13796 89
imp 13792 13797
imp 13798 89
imp 13799 89
imp 259 13800
imp 13801 89
imp 13802 89
all 13803
+ 542 127
+ 13805 1
= 13806 5
imp 13807 89
all 13808
imp 13809 89
imp 13810 89
imp 301 13811
imp 13812 89
imp 13813 89
imp 259 13814
imp 13815 89
imp 13816 89
all 13817
imp 13818 89
spec 311 128 2152
spec 13819 5 13820
* 593 5
s 13822
= 592 13823
imp 13824 89
all 13825
imp 13826 89
* 1 13823
+ 13828 142
= 17 13829
imp 13830 89
all 13831
imp 13832 89
imp 13833 89
imp 13827 13834
imp 13835 89
imp 8429 355
imp 4081 13837
all 13838
all 13839
imp 13840 89
imp 13836 13841
imp 13842 89
imp 13843 89
all 13844
imp 13845 89
imp 13846 89
all 13847
imp 13848 89
imp 729 680
imp 713 13850
all 13851
all 13852
imp 13853 89
all 13854
imp 2341 298
imp 259 13856
all 13857
imp 8429 680
imp 4081 13859
all 13860
all 13861
imp 13862 89
all 13863
imp 13864 89
imp 10646 13865
imp 13858 13866
imp 259 13867
= 11880 5
imp 13869 89
all 13870
imp 13871 89
imp 13038 680
imp 541 13873
all 13874
all 13875
imp 13876 89
all 13877
imp 13878 89
imp 13872 13879
imp 301 13880
imp 259 13881
all 13882
= 11935 5
imp 13884 89
all 13885
imp 13886 89
= 8754 551
imp 13888 89
all 13889
imp 13890 89
imp 13891 89
imp 548 13892
imp 13893 89
imp 13894 680
imp 541 13895
all 13896
all 13897
imp 13898 89
all 13899
imp 13900 89
imp 13887 13901
imp 301 13902
imp 259 13903
all 13904
all 13905
spec 693 142 2152
spec 13906 127 13907
spec 13883 17 13908
spec 13868 1 13909
mp 259 13910 2152
mp 13792 13911 2152
= 5274 5290
imp 13913 89
all 13914
imp 13915 89
= 5299 13805
imp 13917 89
all 13918
imp 13919 89
imp 13810 10646
imp 13920 13921
= 11880 17
imp 13923 89
all 13924
imp 13925 89
imp 123 13872
imp 13926 13927
all 13928
spec 140 142 2152
spec 13929 5279 13930
spec 13922 1 13931
= 5279 5279
spec 13914 5 2152
refl 5279
law 13935
mp 13933 13934 13936
intro 13937
mp 13916 13932 13938
mp 13796 13939 2152
mp 5278 13912 13940
* 2261 5
s 13942
= 2250 13943
imp 13944 89
all 13945
imp 13946 89
* 1 13943
+ 13948 394
= 17 13949
imp 13950 89
all 13951
imp 13952 89
imp 13953 89
imp 13947 13954
imp 13955 89
= 184 720
imp 13957 89
all 13958
imp 13959 89
imp 13038 355
imp 13960 13961
all 13962
all 13963
imp 13964 89
imp 13956 13965
imp 13966 89
imp 13967 89
all 13968
imp 13969 89
imp 13970 89
all 13971
imp 13972 89
s 7394
= 592 13974
imp 13975 89
all 13976
imp 13977 89
* 1 13974
+ 13979 142
= 5 13980
imp 13981 89
all 13982
imp 13983 89
imp 13984 89
imp 13978 13985
imp 13986 89
= 142 865
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
imp 863 13992
imp 13993 89
= 127 865
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
imp 863 13999
imp 14000 89
imp 13994 14001
imp 4081 14002
all 14003
all 14004
imp 14005 89
imp 13987 14006
imp 14007 89
imp 14008 89
all 14009
imp 259 8502
all 14011
imp 8545 527
imp 259 14013
all 14014
* 2261 142
s 14016
= 184 14017
imp 14018 89
all 14019
imp 14020 89
* 1 14017
+ 14022 17
= 5 14023
imp 14024 89
all 14025
imp 14026 89
imp 14027 89
imp 14021 14028
imp 14029 89
= 394 551
imp 14031 89
all 14032
imp 14033 89
imp 14034 89
imp 548 14035
imp 14036 89
imp 14037 565
imp 13960 14038
all 14039
all 14040
imp 14041 89
imp 14030 14042
imp 14043 89
imp 14044 89
all 14045
imp 14046 89
imp 294 14047
imp 14015 14048
imp 523 14049
imp 294 398
imp 259 14051
all 14052
= 184 414
imp 14054 89
all 14055
imp 14056 89
* 1 414
+ 14058 17
= 5 14059
imp 14060 89
all 14061
imp 14062 89
imp 14063 89
imp 14057 14064
imp 14065 89
= 542 722
imp 14067 89
all 14068
imp 14069 89
imp 14070 89
imp 719 14071
imp 14072 89
= 127 722
imp 14074 89
all 14075
imp 14076 89
imp 14077 89
imp 719 14078
imp 14079 89
imp 14073 14080
imp 541 14081
all 14082
all 14083
imp 14084 89
imp 14066 14085
imp 14086 89
imp 14087 89
all 14088
imp 14089 89
imp 393 14090
imp 14053 14091
imp 389 14092
all 14093
spec 581 1 2152
spec 580 5 14095
spec 14094 127 14096
spec 14050 17 14097
mp 255 14098 2152
mp 14012 14099 2152
= 13806 17
imp 14101 89
all 14102
imp 14103 89
= 128 13805
imp 14105 89
all 14106
imp 14107 89
+ 549 142
= 143 14109
imp 14110 89
all 14111
imp 14112 89
+ 14109 1
= 14114 5
imp 14115 89
all 14116
imp 14117 89
imp 14118 665
imp 14113 14119
spec 8640 5290 8641
spec 14120 5 14121
= 5169 5290
spec 14106 394 2152
spec 5070 394 5071
mp 14123 14124 14125
intro 14126
mp 14108 14122 14127
mp 14104 14128 2152
mp 132 14100 14129
* 7693 5
s 14131
= 2262 14132
imp 14133 89
all 14134
imp 14135 89
* 1 14132
+ 14137 542
= 17 14138
imp 14139 89
all 14140
imp 14141 89
imp 14142 89
imp 14136 14143
imp 14144 89
= 184 902
imp 14146 89
all 14147
imp 14148 89
* 183 4378
s 14150
= 7 14151
imp 14152 89
all 14153
imp 14154 89
* 1 14151
+ 14156 5
= 8754 14157
imp 14158 89
all 14159
imp 14160 89
imp 14161 89
imp 14155 14162
imp 14163 89
imp 14164 355
imp 14149 14165
all 14166
all 14167
imp 14168 89
imp 14145 14169
imp 14170 89
imp 14171 89
all 14172
imp 14173 89
imp 14174 89
all 14175
imp 14176 89
spec 14175 1 2152
imp 8429 14001
imp 4081 14179
all 14180
all 14181
imp 14182 89
imp 13987 14183
imp 14184 89
spec 13968 17 2152
mp 13987 2152 2152
= 394 13565
imp 14188 89
all 14189
imp 14190 89
imp 14191 89
imp 13564 14192
imp 14193 89
= 142 13565
imp 14195 89
all 14196
imp 14197 89
imp 14198 89
imp 13564 14199
imp 14200 89
imp 14194 14201
imp 4331 14202
= 394 722
imp 14204 89
all 14205
imp 14206 89
imp 14207 89
imp 719 14208
imp 14209 89
imp 14073 14210
imp 14149 14211
all 14212
spec 14213 5 2152
spec 14203 1 14214
mp 4081 14215 2152
imp 12959 14194
imp 4331 14217
imp 14164 14073
imp 14149 14219
all 14220
spec 14221 5 2152
spec 14218 1 14222
mp 4081 14223 2152
mp 8429 14224 2152
mp 13994 14216 14225
intro 14226
intro 14227
gen 14228
gen 14229
mp 14182 14187 14230
intro 14231
mp 14185 14186 14232
intro 14233
mp 13970 14178 14234
intro 14235
intro 14236
mp 14005 2152 2152
intro 14238
intro 14239
mp 14007 2152 14240
intro 14241
dne 14242
mp 14005 14237 14243
intro 14244
intro 14187
intro 14246
mp 14007 2152 14247
intro 14248
dne 14249
mp 13987 14245 14250
intro 14251
mp 14008 14252 2152
mp 14177 2152 14253
intro 14254
gen 14255
mp 14010 14130 14256
intro 14257
dne 14258
mp 13973 2152 14259
intro 14260
gen 14261
mp 13855 13941 14262
intro 14263
dne 14264
intro 14265
mp 13796 2152 2152
intro 14267
intro 14268
mp 13798 2152 14269
intro 14270
dne 14271
mp 13796 14266 14272
intro 14273
mp 13792 2152 2152
intro 14275
intro 14276
mp 13798 2152 14277
intro 14278
dne 14279
mp 13792 14274 14280
intro 14281
mp 13799 2152 2152
intro 14283
intro 14284
mp 13801 2152 14285
intro 14286
dne 14287
mp 13799 14282 14288
intro 14289
mp 259 2152 2152
intro 14291
intro 14292
mp 13801 2152 14293
intro 14294
dne 14295
mp 259 14290 14296
intro 14297
mp 13802 14298 2152
mp 13849 2152 14299
intro 14300
gen 14301
mp 13804 13821 14302
intro 14303
dne 14304
gen 14305
gen 14306
gen 14307
gen 14308
mp 746 13790 14309
intro 14310
imp 729 14001
imp 1296 14312
all 14313
all 14314
imp 14315 89
all 14316
imp 14317 89
imp 294 14318
all 14319
spec 14319 5 2152
mp 6797 14321 6843
intro 14322
= 184 591
imp 14324 89
all 14325
imp 14326 89
imp 14327 14312
all 14328
all 14329
imp 14330 89
all 14331
imp 14332 89
imp 453 14333
imp 14319 14334
all 14335
= 2 17
imp 14337 89
all 14338
imp 14339 89
imp 5868 681
all 14341
all 14342
imp 14343 89
all 14344
imp 14345 89
imp 14340 14346
ind 14319
= 0 348
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
imp 337 14353
imp 14354 89
imp 872 14355
imp 5868 14356
all 14357
all 14358
spec 14344 0 2152
= 695 0
imp 14361 89
all 14362
imp 14363 89
imp 112 3251
imp 14364 14365
spec 5063 0 5064
spec 14366 5 14367
mp 5868 14368 2152
spec 112 5 2152
mp 14340 14369 14370
mp 5146 5147 14371
intro 14372
dne 14373
intro 14374
intro 14375
gen 14376
gen 14377
mp 14359 14360 14378
intro 14379
intro 14380
mp 14347 14348 14381
mp 294 2152 2152
= 184 593
imp 14384 89
all 14385
imp 14386 89
imp 8429 565
imp 14387 14388
all 14389
all 14390
imp 14391 89
all 14392
imp 14393 89
= 184 2261
imp 14395 89
all 14396
imp 14397 89
imp 13038 14080
imp 14398 14399
all 14400
all 14401
imp 14402 89
all 14403
imp 14404 89
= 184 874
imp 14406 89
all 14407
imp 14408 89
+ 879 17
= 5 14410
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
imp 14409 14415
imp 14416 89
imp 14210 14080
imp 713 14418
all 14419
all 14420
imp 14421 89
imp 14417 14422
imp 14423 89
imp 14424 89
all 14425
imp 2341 1358
imp 259 14427
all 14428
= 184 12852
imp 14430 89
all 14431
imp 14432 89
+ 12857 17
= 5 14434
imp 14435 89
all 14436
imp 14437 89
imp 14438 89
imp 14433 14439
imp 14440 89
= 542 8422
imp 14442 89
all 14443
imp 14444 89
imp 14445 89
imp 8420 14446
imp 14447 89
= 127 8422
imp 14449 89
all 14450
imp 14451 89
imp 14452 89
imp 8420 14453
imp 14454 89
imp 14448 14455
imp 4081 14456
all 14457
all 14458
imp 14459 89
imp 14441 14460
imp 14461 89
imp 14462 89
all 14463
imp 14464 89
imp 2341 14465
imp 14429 14466
imp 1944 14467
imp 294 9529
imp 259 14469
all 14470
= 5 1531
imp 14472 89
all 14473
imp 14474 89
imp 14475 89
imp 1529 14476
imp 14477 89
= 549 13031
imp 14479 89
all 14480
imp 14481 89
imp 14482 89
imp 13029 14483
imp 14484 89
= 127 13031
imp 14486 89
all 14487
imp 14488 89
imp 14489 89
imp 13029 14490
imp 14491 89
imp 14485 14492
imp 541 14493
all 14494
all 14495
imp 14496 89
imp 14478 14497
imp 14498 89
imp 14499 89
all 14500
imp 14501 89
imp 8545 14502
imp 14471 14503
imp 4022 14504
all 14505
= 720 551
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
imp 548 14511
imp 14512 89
imp 14513 565
imp 541 14514
all 14515
all 14516
imp 14517 89
imp 537 14518
imp 14519 89
imp 14520 89
all 14521
imp 14522 89
imp 294 14523
imp 530 14524
imp 523 14525
all 14526
all 14527
spec 581 5 2152
spec 14528 127 14529
spec 14506 17 14530
spec 14468 1 14531
mp 389 14532 2152
= 8 549
imp 14534 89
all 14535
imp 14536 89
imp 14537 1358
imp 259 14538
spec 14539 1 2152
mp 259 14540 2152
spec 8819 394 8821
mp 393 14542 2152
mp 13603 14543 2152
mp 8545 14541 14544
intro 14545
intro 14546
gen 14547
mp 401 14533 14548
= 11880 142
imp 14550 89
all 14551
imp 14552 89
= 25 720
imp 14554 89
all 14555
imp 14556 89
imp 13887 123
imp 14557 14558
spec 139 542 8820
spec 14559 127 14560
= 8 720
imp 14562 89
all 14563
imp 14564 89
imp 13618 14565
= 8 902
imp 14567 89
all 14568
imp 14569 89
imp 8429 14570
all 14571
= 8 4378
imp 14573 89
all 14574
imp 14575 89
imp 8439 14576
all 14577
all 14578
spec 586 542 2152
spec 14579 394 14580
spec 14572 17 14581
spec 14566 1 14582
mp 13572 14583 2152
mp 14537 14561 14584
mp 14553 14585 2152
mp 393 14549 14586
= 184 7693
imp 14588 89
all 14589
imp 14590 89
imp 14164 14455
imp 14591 14592
all 14593
all 14594
imp 14595 89
all 14596
imp 14597 89
spec 14596 1 2152
imp 3974 89
= 542 8317
imp 14601 89
all 14602
imp 14603 89
imp 14604 89
imp 8316 14605
imp 14606 89
= 142 8317
imp 14608 89
all 14609
imp 14610 89
imp 14611 89
imp 8316 14612
imp 14613 89
imp 14607 14614
imp 895 14615
= 394 13031
imp 14617 89
all 14618
imp 14619 89
imp 14620 89
imp 13029 14621
imp 14622 89
imp 14485 14623
imp 13960 14624
all 14625
spec 14626 5 2152
spec 14616 1 14627
mp 713 14628 2152
imp 13310 14607
imp 895 14630
* 183 8754
s 14632
= 7 14633
imp 14634 89
all 14635
imp 14636 89
* 1 14633
+ 14638 5
= 13224 14639
imp 14640 89
all 14641
imp 14642 89
imp 14643 89
imp 14637 14644
imp 14645 89
imp 14646 14485
imp 13960 14647
all 14648
spec 14649 5 2152
spec 14631 1 14650
mp 713 14651 2152
mp 13038 14652 2152
mp 14210 14629 14653
intro 14654
imp 1254 3251
imp 136 14656
spec 225 5 2152
spec 14657 394 14658
spec 6014 394 6015
mp 14398 14660 2152
mp 9964 14659 14661
mp 14600 14662 2152
mp 713 14655 14663
mp 14080 2152 14664
intro 14665
= 184 13346
imp 14667 89
all 14668
imp 14669 89
+ 13351 17
= 142 14671
imp 14672 89
all 14673
imp 14674 89
imp 14675 89
imp 14670 14676
imp 14677 89
subst 980 5 394 2152 2232
* 2261 902
s 14680
= 7 14681
imp 14682 89
all 14683
imp 14684 89
* 1 14681
+ 14686 5
= 4378 14687
imp 14688 89
all 14689
imp 14690 89
imp 14691 89
imp 14685 14692
imp 14693 89
* 7693 720
s 14695
= 7 14696
imp 14697 89
all 14698
imp 14699 89
* 1 14696
+ 14701 5
= 142 14702
imp 14703 89
all 14704
imp 14705 89
imp 14706 89
imp 14700 14707
imp 14708 89
= 592 14681
imp 14710 89
all 14711
imp 14712 89
+ 14686 142
= 4378 14714
imp 14715 89
all 14716
imp 14717 89
imp 14718 89
imp 14713 14719
imp 14720 89
* 7693 4378
s 14722
= 2250 14723
imp 14724 89
all 14725
imp 14726 89
* 1 14723
+ 14728 394
= 8754 14729
imp 14730 89
all 14731
imp 14732 89
imp 14733 89
imp 14727 14734
imp 14735 89
= 7 14723
imp 14737 89
all 14738
imp 14739 89
+ 14728 5
= 8754 14741
imp 14742 89
all 14743
imp 14744 89
imp 14745 89
imp 14740 14746
imp 14747 89
imp 14748 4300
imp 14736 14749
s 720
* 14751 8754
s 14752
= 184 14753
imp 14754 89
all 14755
imp 14756 89
* 1 14753
+ 14758 17
= 13224 14759
imp 14760 89
all 14761
imp 14762 89
imp 14763 89
imp 14757 14764
imp 14765 89
= 7 14753
imp 14767 89
all 14768
imp 14769 89
+ 14758 5
= 13224 14771
imp 14772 89
all 14773
imp 14774 89
imp 14775 89
imp 14770 14776
imp 14777 89
imp 14778 119
imp 14766 14779
all 14780
* 313 13224
s 14782
= 184 14783
imp 14784 89
all 14785
imp 14786 89
v n13
* 1 14783
+ 14789 17
= 14788 14790
imp 14791 89
all 14792
imp 14793 89
imp 14794 89
imp 14787 14795
imp 14796 89
= 7 14783
imp 14798 89
all 14799
imp 14800 89
+ 14789 5
= 14788 14802
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
imp 14801 14807
imp 14808 89
imp 14809 119
imp 14797 14810
all 14811
all 14812
v n14
= 14814 492
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
imp 490 14819
imp 14820 89
= 14814 647
imp 14822 89
all 14823
imp 14824 89
imp 14825 89
imp 646 14826
imp 14827 89
imp 14828 119
imp 14821 14829
all 14830
all 14831
all 14832
spec 660 902 2152
spec 14833 720 14834
spec 14813 394 14835
spec 14781 127 14836
spec 14750 1 14837
mp 14721 14838 2152
mp 14694 14839 2152
subst 14709 127 1 14840 2152
intro 14841
* 6 4378
s 14843
= 184 14844
imp 14845 89
all 14846
imp 14847 89
* 1 14844
+ 14849 17
= 8754 14850
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
imp 14848 14855
imp 14856 89
refl 394
law 14858
subst 10371 394 5 14679 14859
subst 14857 5 394 14860 2152
mp 14694 14842 14861
subst 14678 394 5 14679 14862
mp 14080 2152 14863
intro 14864
mp 14600 14666 14865
intro 14866
dne 14867
intro 14868
intro 14869
gen 14870
gen 14871
mp 14402 14599 14872
intro 14873
intro 14874
mp 14421 2152 2152
intro 14876
intro 14877
mp 14423 2152 14878
intro 14879
dne 14880
mp 14421 14875 14881
intro 14882
mp 14417 2152 2152
intro 14884
intro 14885
mp 14423 2152 14886
intro 14887
dne 14888
mp 14417 14883 14889
intro 14890
mp 14424 14891 2152
mp 14598 2152 14892
intro 14893
gen 14894
mp 14426 14587 14895
intro 14896
dne 14897
mp 14405 2152 14898
intro 14899
gen 14900
mp 13574 13591 14901
intro 14902
dne 14903
mp 14394 2152 14904
intro 14905
gen 14906
mp 14317 14383 14907
intro 14908
dne 14909
intro 14910
imp 201 123
imp 5201 14912
spec 139 208 8820
spec 14913 17 14914
spec 117 1 2152
mp 117 14915 14916
mp 453 14917 2152
mp 294 14911 14918
intro 14919
intro 14920
gen 14921
mp 14336 14382 14922
mp 14320 14323 14923
intro 14924
intro 14925
intro 14926
gen 14927
gen 14928
gen 14929
gen 14930
mp 694 14311 14931
intro 14932
+ 500 5
= 14934 394
imp 14935 89
all 14936
imp 14937 89
imp 14938 89
imp 646 14939
imp 14940 89
+ 500 17
= 14942 394
imp 14943 89
all 14944
imp 14945 89
imp 14946 89
imp 490 14947
imp 14948 89
* 874 1
+ 14950 127
= 14951 542
imp 14952 89
all 14953
imp 14954 89
imp 14955 89
imp 878 14956
imp 14957 89
+ 14950 5
= 14959 542
imp 14960 89
all 14961
imp 14962 89
imp 14963 89
imp 8151 14964
imp 14965 89
imp 14966 1253
imp 14958 14967
* 12852 1
+ 14969 17
= 14970 549
imp 14971 89
all 14972
imp 14973 89
imp 14974 89
imp 14433 14975
imp 14976 89
+ 14969 5
= 14978 549
imp 14979 89
all 14980
imp 14981 89
imp 14982 89
imp 12856 14983
imp 14984 89
imp 14985 119
imp 14977 14986
all 14987
= 617 720
imp 14989 89
all 14990
imp 14991 89
imp 14992 89
imp 616 14993
imp 14994 89
= 319 720
imp 14996 89
all 14997
imp 14998 89
imp 14999 89
imp 317 15000
imp 15001 89
imp 15002 119
imp 14995 15003
all 15004
all 15005
spec 636 142 2152
spec 15006 332 15007
spec 14988 5 15008
spec 14968 1 15009
imp 8159 14966
* 544 1
+ 15012 5
= 15013 549
imp 15014 89
all 15015
imp 15016 89
imp 15017 89
imp 548 15018
imp 15019 89
imp 558 15020
all 15021
= 720 348
imp 15023 89
all 15024
imp 15025 89
imp 15026 89
imp 337 15027
imp 15028 89
= 339 720
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
imp 337 15034
imp 15035 89
imp 15029 15036
all 15037
all 15038
spec 641 142 2152
spec 15039 127 15040
spec 15022 17 15041
spec 15011 5 15042
mp 499 15043 2152
mp 14949 15010 15044
spec 15011 1 15042
mp 654 15046 2152
mp 14941 15045 15047
intro 15048
intro 15049
gen 15050
gen 15051
gen 15052
gen 15053
gen 15054
mp 661 14933 15055
intro 15056
mp 337 2152 2152
intro 15058
intro 15059
mp 354 2152 15060
intro 15061
dne 15062
mp 337 2152 15063
mp 352 2152 2152
intro 15065
intro 15066
mp 354 2152 15067
intro 15068
dne 15069
spec 14944 1 2152
* 458 5
+ 15072 17
= 15073 1
subst 2822 142 348 2152 10769
= 15073 42
= 500 491
spec 66 333 2152
spec 15077 1 15078
refl 339
law 15080
subst 15076 338 347 15079 15081
subst 15074 348 142 15075 15082
mp 340 15071 15083
intro 15084
mp 14946 2152 15085
intro 15086
gen 15087
mp 351 15070 15088
intro 15089
dne 15090
mp 343 15064 15091
intro 15092
intro 15093
gen 15094
gen 15095
gen 15096
gen 15097
mp 642 15057 15098
intro 15099
imp 603 89
all 15101
+ 598 17
= 599 15103
= 5628 5069
= 142 127
imp 15105 15106
spec 10761 17 10762
spec 15107 598 15108
+ 6535 142
= 15110 1
= 542 1
+ 8962 127
+ 6535 127
= 15113 15114
= 695 593
imp 15116 89
all 15117
imp 15118 89
= 592 2261
imp 15120 89
all 15121
imp 15122 89
+ 13822 127
= 15124 542
+ 8962 142
= 15126 542
imp 15127 219
imp 15125 15128
imp 15123 15129
= 2250 7693
imp 15131 89
all 15132
imp 15133 89
+ 13942 142
= 15135 549
* 2261 1
+ 15137 394
= 15138 549
imp 15139 219
imp 15136 15140
imp 15134 15141
all 15142
= 2262 14751
imp 15144 89
all 15145
imp 15146 89
+ 14131 394
= 15148 720
* 7693 1
+ 15150 17
= 15151 720
imp 15152 219
imp 15149 15153
imp 15147 15154
all 15155
all 15156
s 902
= 592 15158
imp 15159 89
all 15160
imp 15161 89
* 14751 5
+ 15163 127
= 15164 902
* 14751 1
+ 15166 17
= 15167 902
imp 15168 219
imp 15165 15169
imp 15162 15170
all 15171
all 15172
all 15173
all 10692
spec 611 394 2152
spec 15175 142 15176
spec 15174 17 15177
spec 15157 127 15178
spec 15143 1 15179
spec 15130 5 15180
mp 15119 15181 2152
mp 603 15182 2152
mp 600 15183 2152
mp 123 5035 15184
= 2250 2261
imp 15186 89
all 15187
imp 15188 89
= 15110 542
= 15113 542
imp 15191 294
imp 15190 15192
imp 15189 15193
= 2262 7693
imp 15195 89
all 15196
imp 15197 89
+ 13942 394
= 15199 549
+ 15137 142
= 15201 549
imp 15202 219
imp 15200 15203
imp 15198 15204
all 15205
= 7694 14751
imp 15207 89
all 15208
imp 15209 89
+ 14131 542
= 15211 720
imp 15212 15153
imp 15210 15213
all 15214
all 15215
spec 15174 127 15177
spec 15216 17 15217
spec 15206 5 15218
spec 15194 1 15219
mp 597 15220 2152
mp 600 15221 2152
mp 603 15222 2152
mp 219 15185 15223
subst 980 5 1 15224 2232
subst 770 1 5 15225 2241
refl 15103
law 15227
subst 15115 5 1 15226 15228
= 1 15124
refl 602
law 15231
subst 15230 602 394 2152 15232
subst 15112 602 15103 15229 15233
subst 15111 394 15103 15234 2152
mp 15104 15109 15235
mp 4271 2152 15236
intro 15237
gen 15238
mp 15102 2152 15239
intro 15240
dne 15241
mp 37 2152 15242
intro 15243
gen 15244
mp 620 2152 15245
intro 15246
dne 15247
intro 15248
mp 628 2152 2152
intro 15250
intro 15251
mp 630 2152 15252
intro 15253
dne 15254
mp 628 15249 15255
intro 15256
mp 317 2152 2152
intro 15258
intro 15259
mp 630 2152 15260
intro 15261
dne 15262
mp 317 15257 15263
intro 15264
mp 631 15265 2152
intro 15266
mp 621 2152 2152
intro 15268
intro 15269
mp 623 2152 15270
intro 15271
dne 15272
mp 621 15267 15273
intro 15274
intro 12638
intro 15276
mp 623 2152 15277
intro 15278
dne 15279
mp 616 15275 15280
intro 15281
mp 624 15282 2152
intro 15283
intro 15284
gen 15285
gen 15286
gen 15287
gen 15288
mp 637 15100 15289
intro 15290
s 15110
+ 15292 1
= 15293 15110
imp 15294 89
all 15295
imp 15296 89
spec 196 599 2152
+ 15124 1
= 15299 15110
imp 15300 89
all 15301
imp 15302 89
= 15293 15124
imp 15304 89
all 15305
imp 15306 89
* 2261 127
+ 15308 394
s 15309
+ 15310 1
+ 6548 142
= 15311 15312
imp 15313 89
all 15314
imp 15315 89
+ 15312 1
= 15317 5
imp 15318 89
all 15319
imp 15320 89
= 15311 5
imp 15322 89
all 15323
imp 15324 89
imp 15321 15325
imp 15316 15326
* 7693 142
+ 15328 542
s 15329
+ 15330 1
= 15331 17
imp 15332 89
all 15333
imp 15334 89
= 15331 5
imp 15336 89
all 15337
imp 15338 89
imp 123 15339
imp 15335 15340
all 15341
s 599
spec 140 15343 2152
spec 15342 602 15344
spec 15327 599 15345
+ 6535 593
+ 15347 1
= 15348 15124
imp 15349 89
all 15350
imp 15351 89
= 15293 15347
imp 15353 89
all 15354
imp 15355 89
+ 15308 2261
= 15311 15357
imp 15358 89
all 15359
imp 15360 89
+ 15357 1
= 15362 5
imp 15363 89
all 15364
imp 15365 89
imp 15366 15325
imp 15361 15367
+ 598 591
spec 15342 15369 15344
spec 15368 602 15370
+ 6535 591
+ 15372 1
= 15373 15347
imp 15374 89
all 15375
imp 15376 89
= 15293 15372
imp 15378 89
all 15379
imp 15380 89
+ 15308 593
= 15311 15382
imp 15383 89
all 15384
imp 15385 89
+ 15382 1
= 15387 5
imp 15388 89
all 15389
imp 15390 89
imp 15391 15325
imp 15386 15392
+ 598 313
spec 15342 15394 15344
spec 15393 15369 15395
= 15343 15394
= 15292 1
imp 15398 15325
spec 125 15343 2152
spec 15399 15394 15400
= 1 15372
addS 598 127
law 15403
refl 15394
law 15405
subst 15402 15394 15343 15404 15406
mp 15397 15401 15407
mp 15381 15396 15408
= 6536 6535
imp 15410 89
all 15411
imp 15412 89
+ 15308 1
= 15414 15308
imp 15415 89
all 15416
imp 15417 89
+ 15308 5
= 15387 15419
imp 15420 89
all 15421
imp 15422 89
imp 2258 15423
imp 15418 15424
+ 15328 1
= 15426 15328
imp 15427 89
all 15428
imp 15429 89
+ 15328 17
+ 15431 1
+ 15328 5
= 15432 15433
imp 15434 89
all 15435
imp 15436 89
imp 123 15437
imp 15430 15438
all 15439
* 14751 394
+ 15441 1
= 15442 127
imp 15443 89
all 15444
imp 15445 89
+ 15441 17
+ 15447 1
= 15448 150
imp 15449 89
all 15450
imp 15451 89
imp 123 15452
imp 15446 15453
all 15454
all 15455
spec 159 598 2152
spec 15456 598 15457
spec 15440 313 15458
spec 15425 591 15459
spec 107 598 2152
mp 15413 15460 15461
mp 597 15462 2152
mp 15377 15409 15463
mp 15356 15371 15464
+ 13822 1
= 15466 15124
imp 15467 89
all 15468
imp 15469 89
= 15348 13822
imp 15471 89
all 15472
imp 15473 89
= 15362 6548
imp 15475 89
all 15476
imp 15477 89
= 6549 5
imp 15479 89
all 15480
imp 15481 89
imp 15482 15366
imp 15478 15483
+ 15328 7693
+ 15485 1
= 15486 17
imp 15487 89
all 15488
imp 15489 89
= 15486 5
imp 15491 89
all 15492
imp 15493 89
imp 123 15494
imp 15490 15495
all 15496
spec 140 15369 2152
spec 15497 601 15498
spec 15484 602 15499
* 593 183
+ 15501 1
= 15502 13822
imp 15503 89
all 15504
imp 15505 89
= 15348 15501
imp 15507 89
all 15508
imp 15509 89
* 2261 313
= 15362 15511
imp 15512 89
all 15513
imp 15514 89
+ 15511 1
= 15516 5
imp 15517 89
all 15518
imp 15519 89
imp 15520 15366
imp 15515 15521
* 591 6
spec 15497 15523 15498
spec 15522 601 15524
= 15369 15523
= 15347 1
imp 15527 15366
spec 125 15369 2152
spec 15528 15523 15529
= 1 15501
mulS 591 5
law 15532
refl 15523
law 15534
subst 15531 15523 15369 15533 15535
mp 15526 15530 15536
mp 15510 15525 15537
= 2250 593
imp 15539 89
all 15540
imp 15541 89
= 2262 2261
imp 15543 89
all 15544
imp 15545 89
= 15516 13942
imp 15547 89
all 15548
imp 15549 89
imp 3251 15550
imp 15546 15551
= 7694 7693
imp 15553 89
all 15554
imp 15555 89
= 7700 14131
imp 15557 89
all 15558
imp 15559 89
imp 123 15560
imp 15556 15561
all 15562
+ 14751 1
= 15564 127
imp 15565 89
all 15566
imp 15567 89
* 14751 17
+ 15569 1
= 15570 163
imp 15571 89
all 15572
imp 15573 89
imp 123 15574
imp 15568 15575
all 15576
all 15577
spec 172 591 2152
spec 15578 591 15579
spec 15563 6 15580
spec 15552 1 15581
spec 107 591 2152
mp 15542 15582 15583
mp 201 15584 2152
mp 15506 15538 15585
mp 15474 15500 15586
= 602 602
spec 15468 17 2152
mp 15588 15589 15232
intro 15590
mp 15470 15587 15591
mp 15352 15465 15592
mp 15307 15346 15593
= 602 599
= 15124 1
imp 15596 15321
spec 125 602 2152
spec 15597 599 15598
= 1 15110
refl 599
law 15601
subst 15600 599 394 2152 15602
subst 15596 394 599 15603 2152
mp 15595 15599 15604
mp 15303 15594 15605
mp 15297 15298 15606
intro 15607
mp 201 15608 3280
intro 15609
dne 15610
intro 15611
intro 15612
intro 15613
gen 15614
gen 15615
gen 15616
gen 15617
gen 15618
gen 15619
mp 612 15291 15620
intro 15621
mp 219 7115 12356
imp 1253 136
spec 125 5 2152
spec 15624 1 15625
subst 770 1 5 2152 2241
mp 119 15626 15627
mp 123 2152 15628
intro 15629
mp 1700 15623 15630
intro 15631
gen 15632
gen 15633
mp 590 15622 15634
intro 15635
+ 5 347
= 15637 142
spec 8168 347 2152
* 5 458
+ 17 15640
= 15641 1
spec 2314 347 2315
subst 15642 348 142 15075 15643
mp 15638 15639 15644
intro 15645
mp 8170 2152 15646
intro 15647
gen 15648
mp 351 15070 15649
intro 15650
dne 15651
intro 15652
gen 15653
gen 15654
gen 15655
gen 15656
mp 587 15636 15657
intro 15658
s 10716
* 15660 1
* 874 17
s 15662
= 15661 15663
imp 15664 89
all 15665
imp 15666 89
imp 1209 15667
all 15668
imp 15669 89
all 15670
imp 219 398
imp 259 15672
all 15673
* 6 542
s 15675
* 15676 1
* 800 17
s 15678
= 15677 15679
imp 15680 89
all 15681
imp 15682 89
imp 453 15683
all 15684
imp 15685 89
all 15686
imp 15687 89
imp 15674 15688
imp 389 15689
spec 472 17 2152
spec 15690 5 15691
mp 523 15692 2152
mp 530 15693 2152
= 5 880
imp 15695 89
all 15696
imp 15697 89
imp 15698 89
imp 878 15699
imp 15700 89
imp 729 14080
imp 713 15702
all 15703
all 15704
imp 15705 89
imp 15701 15706
imp 15707 89
imp 15708 89
all 15709
imp 15710 89
s 15072
* 457 394
+ 15713 17
* 15712 15714
+ 394 15715
= 15716 492
imp 15717 89
all 15718
imp 15719 89
imp 15720 89
imp 490 15721
imp 15722 89
* 12852 127
s 15724
* 12851 549
+ 15726 142
* 15725 15727
+ 549 15728
= 15729 551
imp 15730 89
all 15731
imp 15732 89
imp 15733 89
imp 548 15734
imp 15735 89
imp 558 15736
imp 541 15737
all 15738
all 15739
imp 15740 89
imp 15723 15741
imp 15742 89
s 338
* 332 142
+ 15745 5
* 15744 15746
+ 142 15747
spec 15709 15748 2152
= 25 457
imp 15750 89
all 15751
imp 15752 89
spec 6639 332 6640
= 143 457
imp 15755 89
all 15756
imp 15757 89
imp 5278 136
imp 10642 15759
spec 5214 127 5215
spec 15760 332 15761
mp 891 15762 2152
+ 1505 1
= 15764 457
imp 15765 89
all 15766
imp 15767 89
= 143 1505
imp 15769 89
all 15770
imp 15771 89
= 5274 8208
imp 15773 89
all 15774
imp 15775 89
+ 8208 1
= 15777 5
imp 15778 89
all 15779
imp 15780 89
imp 15781 5278
imp 15776 15782
= 5299 17
imp 15784 89
all 15785
imp 15786 89
imp 123 10646
imp 15787 15788
all 15789
spec 140 127 2152
spec 15790 780 15791
spec 15783 332 15792
= 127 780
spec 12232 780 12233
= 1 1505
spec 56 127 2152
refl 780
law 15798
subst 15796 780 127 15797 15799
mp 15794 15795 15800
mp 15772 15793 15801
= 15777 598
imp 15803 89
all 15804
imp 15805 89
imp 5278 15806
imp 3779 15807
= 246 593
imp 15809 89
all 15810
imp 15811 89
+ 3069 1
= 15813 13822
imp 15814 89
all 15815
imp 15816 89
imp 123 15817
imp 15812 15818
all 15819
= 15813 163
imp 15821 89
all 15822
imp 15823 89
imp 123 15824
imp 523 15825
all 15826
all 15827
spec 172 51 2152
spec 15828 183 15829
spec 15820 127 15830
spec 15808 127 15831
mp 3775 15832 13776
mp 5273 15833 13376
mp 15768 15802 15834
mp 15758 15763 15835
mp 15753 15754 15836
mp 490 2152 15837
* 1 15746
+ 15839 142
* 15840 333
+ 15841 5
= 15748 15842
spec 15718 15840 2152
s 500
* 15845 15714
+ 394 15846
* 1 15714
+ 15848 394
* 15849 458
+ 15850 17
= 15847 15851
s 14950
* 873 542
+ 15854 5
* 15853 15855
+ 542 15856
* 1 15855
+ 15858 542
* 15859 874
+ 15860 5
= 15857 15861
all 15862
s 14969
* 12851 17
+ 15865 5
* 15864 15866
+ 17 15867
* 1 15866
+ 15869 17
* 15870 12852
+ 15871 5
= 15868 15872
all 15873
all 15874
spec 485 332 2152
spec 15875 142 15876
spec 15863 5 15877
spec 15852 1 15878
mp 15843 15844 15879
intro 15880
mp 15720 15838 15881
intro 15882
mp 15723 2152 15883
= 15012 15728
imp 15885 89
all 15886
imp 15887 89
* 1525 1
= 15889 5
imp 15890 89
all 15891
imp 15892 89
+ 720 5
= 15894 1531
imp 15895 89
all 15896
imp 15897 89
imp 15898 89
imp 1529 15899
imp 15900 89
imp 15893 15901
imp 1538 15902
+ 15854 127
* 15663 15904
* 8602 1
= 15906 5
imp 15907 89
all 15908
imp 15909 89
+ 902 5
= 15911 8670
imp 15912 89
all 15913
imp 15914 89
imp 15915 89
imp 8669 15916
imp 15917 89
imp 15910 15918
imp 8677 15919
all 15920
* 12934 1
= 15922 5
imp 15923 89
all 15924
imp 15925 89
+ 4378 5
= 15927 12940
imp 15928 89
all 15929
imp 15930 89
imp 15931 89
imp 12938 15932
imp 15933 89
imp 15926 15934
imp 12947 15935
all 15936
all 15937
+ 8754 5
= 15939 492
imp 15940 89
all 15941
imp 15942 89
imp 15943 89
imp 490 15944
imp 15945 89
imp 504 15946
imp 12970 15947
all 15948
all 15949
all 15950
spec 518 542 2152
spec 15951 394 15952
spec 15938 5 15953
spec 15921 1 15954
spec 15903 15905 15955
mp 558 15956 2152
= 15012 15725
imp 15958 89
all 15959
imp 15960 89
* 2261 549
s 15962
* 15963 142
s 15964
= 15889 15965
imp 15966 89
all 15967
imp 15968 89
* 15965 5
= 15889 15970
imp 15971 89
all 15972
imp 15973 89
imp 15969 15974
= 15906 17
imp 15976 89
all 15977
imp 15978 89
= 15906 69
imp 15980 89
all 15981
imp 15982 89
imp 15979 15983
all 15984
spec 279 15660 2152
spec 15985 15663 15986
spec 15975 15904 15987
* 12994 1
= 15989 15965
imp 15990 89
all 15991
imp 15992 89
imp 4039 15993
spec 15994 5 2152
mp 541 15995 2152
mp 15961 15988 15996
mp 15888 15957 15997
intro 15998
intro 15999
gen 16000
gen 16001
mp 15740 15884 16002
intro 16003
mp 15743 15749 16004
intro 16005
mp 15711 2152 16006
intro 16007
gen 16008
mp 15671 15694 16009
intro 16010
dne 16011
intro 16012
intro 16013
intro 16014
gen 16015
gen 16016
gen 16017
gen 16018
mp 582 15659 16019
intro 16020
mp 490 2152 2152
intro 16022
intro 16023
mp 498 2152 16024
intro 16025
dne 16026
mp 490 2152 16027
mp 496 2152 2152
intro 16029
intro 16030
mp 498 2152 16031
intro 16032
dne 16033
= 5304 880
imp 16035 89
all 16036
imp 16037 89
= 14950 17
imp 16039 89
all 16040
+ 549 127
+ 12857 142
= 16042 16043
imp 16044 89
all 16045
imp 16046 89
* 8 874
+ 16048 127
= 5304 16049
spec 16045 8 2152
* 18 12852
+ 16052 142
= 5069 16053
* 5 874
+ 16055 127
= 1 549
refl 542
law 16058
subst 16057 542 16056 2152 16059
* 17 12852
+ 16061 142
+ 16062 1
= 16063 16053
* 12852 5
= 1 16065
refl 14950
law 16067
subst 16066 14950 17 2152 16068
subst 1026 17 14950 16069 2408
+ 16062 16065
= 16071 1
* 1 9443
* 5 9443
+ 5672 127
+ 16074 16075
+ 5 16076
+ 5601 16077
+ 16073 16078
+ 1 16079
= 1 16053
= 16053 1
+ 16074 5672
+ 5 16083
+ 5601 16084
+ 16073 16085
+ 1 16086
+ 16087 127
* 5 9505
* 17 9505
+ 16090 5677
+ 17 16091
+ 5607 16092
+ 16089 16093
+ 5 16094
+ 16095 142
= 16096 1
+ 16086 127
+ 1 16098
+ 16094 142
+ 5 16100
= 16101 8
= 16100 1
+ 16085 127
+ 16073 16104
+ 16093 142
+ 16089 16106
+ 16089 1
= 16107 16108
= 16106 1
+ 16084 127
+ 5601 16111
+ 16092 142
+ 5607 16113
= 16114 5612
= 16113 1
+ 16083 127
+ 5 16117
+ 16091 142
+ 17 16119
= 16120 25
+ 16091 1
+ 16090 5678
= 16122 16123
* 542 549
* 127 16125
+ 16126 5
+ 16127 1
+ 16126 8
= 16128 16129
all 16130
spec 23 16074 2152
spec 16131 5672 16132
spec 16124 127 16133
refl 16118
law 16135
subst 16121 16117 16076 16134 16136
+ 16092 1
+ 17 16122
= 16138 16139
spec 3143 16083 3144
spec 16140 127 16141
subst 16116 16118 16077 16137 16142
refl 16112
law 16144
subst 16115 16111 16077 16143 16145
+ 16093 1
+ 5607 16138
= 16147 16148
+ 11421 5
+ 16150 1
+ 11421 8
= 16151 16152
all 16153
spec 23 5601 2152
spec 16154 16084 16155
spec 16149 127 16156
subst 16110 16112 16078 16146 16157
refl 16105
law 16159
subst 16109 16104 16078 16158 16160
+ 16094 1
+ 16089 16147
= 16162 16163
* 17 16125
+ 16165 5
+ 16166 1
+ 16165 8
= 16167 16168
all 16169
spec 23 16073 2152
spec 16170 16085 16171
spec 16164 127 16172
subst 16103 16105 16079 16161 16173
refl 16099
law 16175
subst 16102 16098 16079 16174 16176
+ 16095 1
+ 5 16162
= 16178 16179
spec 22 16086 6155
spec 16180 127 16181
subst 16097 16099 16080 16177 16182
= 16053 5628
= 16052 1
+ 9443 394
+ 51 16186
* 13 16187
+ 9505 542
+ 51 16189
* 5119 16190
= 16191 1
+ 16073 5601
+ 1 16193
+ 16194 16084
+ 16089 5607
+ 5 16196
+ 16197 16092
= 16198 1
+ 16193 16084
+ 1 16200
+ 16196 16092
+ 5 16202
= 16203 8
+ 16196 1
+ 16089 5612
= 16205 16206
spec 16170 5601 16171
spec 16207 16084 16208
refl 16201
law 16210
subst 16204 16200 16086 16209 16211
+ 16197 1
+ 5 16205
= 16213 16214
spec 22 16193 6155
spec 16215 16084 16216
subst 16199 16201 16087 16212 16217
* 1 16187
* 5 16187
+ 16219 16220
* 5 16190
* 17 16190
+ 16222 16223
= 16224 1
+ 16194 16220
+ 16197 16223
= 16227 16213
= 16223 1
* 5 16186
+ 7949 16230
* 17 16189
+ 8975 16232
= 16233 1
+ 5 16230
+ 17 16232
= 16236 25
+ 9505 1
* 17 16238
+ 16090 70
= 16239 16240
* 127 8
+ 163 268
= 16242 16243
all 16244
spec 74 5 2152
spec 16245 9443 16246
spec 16241 394 16247
refl 16235
law 16249
subst 16237 16230 16083 16248 16250
+ 1 16232
= 16233 16252
refl 16231
law 16254
subst 16253 7949 5 6715 16255
subst 16234 16235 16084 16251 16256
* 17 246
+ 8975 70
= 16258 16259
spec 16245 51 16246
spec 16260 16186 16261
subst 16229 16231 16084 16257 16262
refl 16226
law 16264
subst 16228 16220 16084 16263 16265
+ 1 16223
= 16224 16267
= 16222 1
* 1 16186
+ 52 16270
* 5 16189
+ 7949 16272
= 16273 1
+ 1 16270
+ 5 16272
= 16276 8
* 5 16238
+ 16089 59
= 16278 16279
spec 73 9443 7960
spec 16280 394 16281
refl 16275
law 16283
subst 16277 16270 16193 16282 16284
+ 1 16272
= 16273 16286
refl 16271
law 16288
subst 16287 52 1 7953 16289
subst 16274 16275 16194 16285 16290
spec 7959 16186 7961
subst 16269 16271 16194 16291 16292
refl 16221
law 16294
subst 16268 16219 16194 16293 16295
subst 16225 16226 16195 16266 16296
* 5119 1
+ 59 70
= 16298 16299
spec 80 1 2152
spec 79 5 16301
spec 16300 16187 16302
subst 16192 16221 16195 16297 16303
subst 16192 16195 16087 16218 16304
* 13 874
* 5119 12852
= 16307 16298
= 12852 1
+ 16186 51
+ 16189 51
= 16311 1
+ 51 394
+ 9443 16313
+ 9505 246
+ 51 16238
= 16315 16316
+ 16125 8
+ 16125 1
+ 5 16319
= 16318 16320
all 16321
spec 34 9443 2152
spec 16322 51 16323
spec 16317 394 16324
+ 394 51
+ 9443 16326
+ 542 51
+ 9505 16328
= 16329 16238
spec 11751 51 11752
refl 16327
law 16332
subst 16330 16326 16313 16331 16333
+ 16189 1
+ 9505 5299
= 16335 16336
+ 16125 5
+ 16338 1
= 16339 16318
all 16340
spec 23 9443 2152
spec 16341 394 16342
spec 16337 51 16343
subst 16312 16327 16314 16334 16344
subst 16312 16314 16187 16325 16345
s 16186
= 1 16311
+ 16186 0
s 16349
+ 16189 0
s 16351
= 16352 208
add0 16186
law 16354
refl 16350
law 16356
subst 16353 16349 16186 16355 16357
addS 16186 0
law 16359
subst 16312 16350 16347 16358 16360
refl 16310
law 16362
subst 16348 16310 16347 16361 16363
= 12852 208
= 12851 1
* 7612 394
* 16313 542
= 16368 1
+ 394 9443
spec 11751 9443 11752
+ 8208 9443
+ 8254 9505
+ 1 9505
= 16373 16374
spec 56 394 2152
refl 16372
law 16377
subst 16375 8208 394 16376 16378
* 16313 1
+ 55 1114
= 16380 16381
spec 2536 142 2537
spec 16382 394 16383
subst 16369 16372 16370 16379 16384
subst 16369 16370 16186 16371 16385
= 12851 5646
= 593 1
spec 5687 51 5688
= 1 16326
= 16326 1
+ 394 0
s 16392
= 16393 208
add0 142
law 16395
refl 7643
law 16397
subst 16394 5532 142 16396 16398
addS 142 0
law 16400
subst 16391 7643 591 16399 16401
refl 7639
law 16403
subst 16390 7639 591 16402 16404
subst 16388 7639 7612 16389 16405
refl 873
law 16407
subst 16387 591 7612 16406 16408
subst 16366 16367 16186 16386 16409
refl 874
law 16411
subst 16365 873 16186 16410 16412
subst 16309 16347 16310 16364 16413
subst 16309 16310 16187 16346 16414
refl 16306
law 16416
subst 16308 874 16187 16415 16417
= 16052 12857
refl 16048
law 16420
subst 16419 8 13 12118 16421
subst 16185 16306 16188 16418 16422
subst 16185 16188 16087 16305 16423
refl 16049
law 16425
subst 16184 16048 16087 16424 16426
subst 16082 16088 16080 16183 16427
subst 16081 16049 16080 16428 16426
+ 16077 16194
+ 5677 142
+ 16090 16431
+ 17 16432
+ 16433 16197
= 16434 1
+ 5601 16076
+ 16073 16436
+ 1 16437
+ 5 16438
+ 5607 16432
+ 16089 16440
+ 5 16441
+ 17 16442
= 16443 1
+ 5 16437
+ 1 16445
+ 17 16441
+ 5 16447
= 16448 8
= 16447 1
+ 5 16436
+ 16073 16451
+ 17 16440
+ 16089 16453
= 16454 16108
+ 17 5612
+ 5607 25
= 16456 16457
spec 3046 5601 3047
spec 16458 16076 16459
refl 16452
law 16461
subst 16455 16451 16078 16460 16462
+ 17 16108
+ 16089 25
= 16464 16465
spec 3046 16073 3047
spec 16466 16436 16467
subst 16450 16452 16079 16463 16468
refl 16446
law 16470
subst 16449 16445 16079 16469 16471
spec 3046 1 3047
spec 32 16437 16473
subst 16444 16446 16080 16472 16474
+ 16076 16194
+ 5 16476
+ 16432 16197
+ 17 16478
= 16479 25
= 16478 1
+ 5601 16075
+ 16073 16482
+ 1 16483
+ 16074 16484
+ 5607 16431
+ 16089 16486
+ 5 16487
+ 16090 16488
= 16489 1
+ 16074 16483
+ 1 16491
+ 16090 16487
+ 5 16493
= 16494 8
= 16493 1
+ 16074 16482
+ 16073 16497
+ 16090 16486
+ 16089 16499
= 16500 16108
+ 16090 5612
+ 16090 1
+ 5607 16503
= 16502 16504
+ 16126 1
+ 5 16506
= 16129 16507
all 16508
spec 34 16074 2152
spec 16509 5601 16510
spec 16505 16075 16511
refl 16498
law 16513
subst 16501 16497 16436 16512 16514
+ 16090 16108
+ 16089 16503
= 16516 16517
spec 16509 16073 16510
spec 16518 16482 16519
subst 16496 16498 16437 16515 16520
refl 16492
law 16522
subst 16495 16491 16437 16521 16523
+ 16090 8
+ 5 16503
= 16525 16526
spec 16509 1 16510
spec 16527 16483 16528
subst 16490 16492 16438 16524 16529
+ 16075 16194
+ 16074 16531
+ 16431 16197
+ 16090 16533
= 16534 16503
= 16533 1
+ 16073 5610
+ 1 16537
+ 5672 16538
+ 5607 142
+ 16089 16540
+ 5 16541
+ 5677 16542
= 16543 1
+ 5672 16537
+ 1 16545
+ 5677 16541
+ 5 16547
= 16548 8
= 16547 1
+ 5672 5610
+ 16073 16551
+ 5677 16540
+ 16089 16553
= 16554 16108
+ 5677 5612
+ 5607 5678
= 16556 16557
+ 11353 8
+ 11353 1
+ 5 16560
= 16559 16561
all 16562
spec 34 5672 2152
spec 16563 5601 16564
spec 16558 127 16565
refl 16552
law 16567
subst 16555 16551 16482 16566 16568
+ 5677 16108
+ 16089 5678
= 16570 16571
spec 16563 16073 16564
spec 16572 5610 16573
subst 16550 16552 16483 16569 16574
refl 16546
law 16576
subst 16549 16545 16483 16575 16577
+ 5677 8
+ 5 5678
= 16579 16580
spec 16563 1 16564
spec 16581 16537 16582
subst 16544 16546 16484 16578 16583
+ 127 16194
+ 5672 16585
+ 142 16197
+ 5677 16587
= 16588 5678
= 16587 1
+ 127 16193
+ 1 16591
+ 142 16196
+ 5 16593
= 16594 8
= 16593 1
+ 16073 5623
+ 16089 5625
= 16598 16108
refl 16597
law 16600
subst 16599 5623 5610 5631 16601
+ 142 16108
+ 16089 143
= 16603 16604
+ 394 8
+ 5 5274
= 16606 16607
all 16608
spec 34 127 2152
spec 16609 16073 16610
spec 16605 5601 16611
subst 16596 16597 16537 16602 16612
refl 16592
law 16614
subst 16595 16591 16537 16613 16615
spec 16609 1 16610
spec 5618 16193 16617
subst 16590 16592 16538 16616 16618
refl 16586
law 16620
subst 16589 16585 16538 16619 16621
+ 16431 1
+ 5677 143
= 16623 16624
+ 11353 5
+ 16626 1
= 16627 16559
all 16628
spec 23 5672 2152
spec 16629 127 16630
spec 16625 16194 16631
subst 16536 16586 16539 16622 16632
subst 16536 16539 16484 16584 16633
refl 16532
law 16635
subst 16535 16531 16484 16634 16636
+ 16432 1
+ 16090 16623
= 16638 16639
spec 16131 16075 16132
spec 16640 16194 16641
subst 16481 16532 16485 16637 16642
subst 16481 16485 16438 16530 16643
refl 16477
law 16645
subst 16480 16476 16438 16644 16646
+ 16433 1
+ 17 16638
= 16648 16649
spec 3143 16076 3144
spec 16650 16194 16651
subst 16435 16477 16439 16647 16652
subst 16435 16439 16080 16475 16653
+ 16077 14950
+ 16433 16065
= 16656 16648
= 16065 1
* 16187 1
* 16190 5
= 16660 1
* 16186 1
+ 55 16662
* 16189 5
+ 3067 16664
= 16665 1
+ 1 16662
+ 5 16664
= 16668 8
= 16664 1
+ 9726 1114
* 9505 5
+ 16672 1970
= 16673 1
+ 16073 1114
+ 16089 1970
= 16676 16108
refl 16675
law 16678
subst 16677 1114 5601 5649 16679
= 16673 12376
= 16672 1
* 142 5601
* 394 5607
= 16684 1
* 7470 394
* 5672 1
* 5 1114
= 16687 16688
spec 85 142 9795
spec 16689 394 16690
* 1147 394
* 1112 542
= 16693 5646
spec 9678 1 9679
refl 16692
law 16696
subst 16694 1147 7470 16695 16697
= 1 16693
spec 13442 1 13443
spec 9711 394 16700
subst 16699 16692 16683 16701 16697
subst 16685 16692 16686 16698 16702
subst 16685 16686 16073 16691 16703
* 394 1970
= 16705 1114
refl 9727
law 16707
subst 16706 1114 5601 5649 16708
* 9505 1
* 394 1972
= 16710 16711
spec 13442 394 13443
spec 16712 1 16713
subst 16682 9727 16683 16709 16714
subst 16682 16683 16073 16704 16715
refl 16671
law 16717
subst 16681 9726 16073 16716 16718
subst 16674 16675 16193 16680 16719
* 16189 1
+ 16710 1972
= 16721 16722
* 16338 1
* 16125 1
+ 16725 59
= 16724 16726
all 16727
spec 80 9443 2152
spec 16728 394 16729
spec 16723 1 16730
subst 16670 16671 16193 16720 16731
refl 16667
law 16733
subst 16669 16662 16193 16732 16734
+ 1 16664
= 16665 16736
refl 16663
law 16738
subst 16737 55 1 6192 16739
subst 16666 16667 16194 16735 16740
* 16190 1
+ 55 16721
= 16742 16743
spec 2536 16186 2537
spec 16744 1 16745
subst 16661 16663 16194 16741 16746
= 16065 64
subst 16748 874 16187 16415 16068
subst 16658 16659 16194 16747 16749
refl 16655
law 16751
subst 16657 14950 16194 16750 16752
+ 1 16065
= 16071 16754
= 16062 1
= 16062 5628
= 16061 1
= 16061 70
refl 16055
law 16760
subst 16759 874 16187 16415 16761
subst 16758 16220 16084 16263 16762
refl 16056
law 16764
subst 16757 16055 16084 16763 16765
subst 16756 16111 16077 16143 16766
+ 16056 14950
refl 16768
law 16769
subst 16755 16056 16077 16767 16770
subst 16072 16655 16430 16753 16771
subst 16072 16430 16080 16654 16772
subst 16072 16080 16049 16429 16773
subst 16064 14950 17 16070 16774
subst 16054 16056 542 16060 16775
mp 16050 16051 16776
intro 16777
mp 16047 2152 16778
intro 16779
gen 16780
mp 16041 2152 16781
intro 16782
dne 16783
mp 16038 2152 16784
intro 16785
gen 16786
mp 495 16034 16787
intro 16788
dne 16789
mp 509 16028 16790
intro 16791
intro 16792
intro 16793
gen 16794
gen 16795
gen 16796
gen 16797
gen 16798
mp 519 16021 16799
intro 16800
* 696 1238
+ 127 16802
= 16803 1
* 1 7459
* 17 6729
* 1 16806
+ 5 8969
+ 16807 16808
+ 9779 16809
+ 16805 16810
+ 64 16811
* 5 1238
+ 16813 127
* 16814 591
+ 16815 17
= 1 16816
= 16816 1
+ 16807 8969
+ 9779 16819
+ 16805 16820
+ 64 16821
+ 16822 5
* 5 1373
* 127 6778
* 5 16825
+ 127 8978
+ 16826 16827
+ 9682 16828
+ 16824 16829
+ 6686 16830
+ 16831 17
= 16832 1
+ 16821 5
+ 64 16834
+ 16830 17
+ 6686 16836
+ 6686 1
= 16837 16838
= 16836 1
+ 16820 5
+ 16805 16841
+ 16829 17
+ 16824 16843
+ 16824 1
= 16844 16845
= 16843 1
+ 16819 5
+ 9779 16848
+ 16828 17
+ 9682 16850
+ 9682 1
= 16851 16852
= 16850 1
+ 8969 5
+ 16807 16855
+ 16827 17
+ 16826 16857
+ 16826 1
= 16858 16859
= 16857 1
+ 5 1378
+ 17 16862
+ 127 25
+ 17 128
= 16864 16865
spec 5619 5 5620
spec 16866 1378 16867
+ 1378 5
+ 17 16869
+ 8978 17
+ 127 16871
= 16872 128
+ 8978 1
= 16874 8980
spec 15 1378 2152
spec 16875 5 16876
refl 16870
law 16878
subst 16873 16869 16862 16877 16879
+ 16827 1
+ 127 16874
= 16881 16882
spec 5639 1378 5640
spec 16883 5 16884
subst 16861 16870 16863 16880 16885
subst 16861 16863 16808 16868 16886
refl 16856
law 16888
subst 16860 16855 16808 16887 16889
+ 16828 1
+ 16826 16881
= 16891 16892
* 142 6886
* 17 16894
+ 16895 5
+ 16896 1
+ 16895 8
= 16897 16898
all 16899
spec 23 16807 2152
spec 16900 8969 16901
spec 16893 5 16902
subst 16854 16856 16809 16890 16903
refl 16849
law 16905
subst 16853 16848 16809 16904 16906
+ 16829 1
+ 9682 16891
= 16908 16909
* 17 9443
+ 16911 5
+ 16912 1
+ 16911 8
= 16913 16914
all 16915
spec 23 9779 2152
spec 16916 16819 16917
spec 16910 5 16918
subst 16847 16849 16810 16907 16919
refl 16842
law 16921
subst 16846 16841 16810 16920 16922
+ 16830 1
+ 16824 16908
= 16924 16925
* 17 9359
+ 16927 5
+ 16928 1
+ 16927 8
= 16929 16930
all 16931
spec 23 16805 2152
spec 16932 16820 16933
spec 16926 5 16934
subst 16840 16842 16811 16923 16935
refl 16835
law 16937
subst 16839 16834 16811 16936 16938
+ 16831 1
+ 6686 16924
= 16940 16941
+ 16869 1
+ 1378 8
= 16943 16944
all 16945
spec 23 64 2152
spec 16946 16821 16947
spec 16942 5 16948
subst 16833 16835 16812 16939 16949
= 16816 42
= 16815 1
+ 9779 17
+ 64 16953
* 16954 7610
+ 9682 127
+ 6686 16956
* 16957 7612
= 16958 1
+ 64 16805
+ 16960 16820
+ 6686 16824
+ 16962 1
+ 6686 16845
= 16963 16964
spec 16946 16805 16947
spec 16965 16820 16966
* 64 7610
* 16953 7610
+ 16968 16969
* 6686 7612
* 16956 7612
+ 16971 16972
= 16973 1
+ 16960 16969
+ 16962 16972
= 16976 16963
= 16972 1
+ 9779 16807
+ 16979 8969
+ 9682 16826
+ 16981 1
+ 9682 16859
= 16982 16983
spec 16916 16807 16917
spec 16984 8969 16985
* 9779 7610
+ 16987 8972
* 9682 7612
+ 16989 8973
= 16990 1
+ 16979 8972
+ 16981 8973
= 16993 16982
refl 16992
law 16995
subst 16994 8972 8969 8996 16996
+ 1 8973
= 16990 16998
= 16989 1
* 9779 51
* 9779 127
+ 17001 17002
* 9682 51
* 9682 142
+ 17004 17005
= 17006 1
+ 9779 17002
+ 9682 17005
= 17009 16852
= 17005 1
* 1378 127
* 1 17012
* 8978 142
* 5 17014
= 17015 59
spec 9847 127 9848
refl 17013
law 17018
subst 17016 17012 16806 17017 17019
* 9682 1
* 5 9845
= 17021 17022
spec 85 1378 9795
spec 17023 127 17024
subst 17011 17013 16807 17020 17025
refl 17008
law 17027
subst 17010 17002 16807 17026 17028
+ 1 17005
= 17006 17030
spec 53 9779 2152
refl 17003
law 17033
subst 17031 17001 9779 17032 17034
subst 17007 17008 16979 17029 17035
* 9682 246
+ 17004 17021
= 17037 17038
* 16911 8
* 16911 5
* 16911 1
+ 17041 17042
= 17040 17043
all 17044
spec 74 9779 2152
spec 17045 51 17046
spec 17039 127 17047
subst 17000 17003 16979 17036 17048
refl 16988
law 17050
subst 16999 16987 16979 17049 17051
subst 16991 16992 16980 16997 17052
* 16956 1
+ 17021 268
= 17054 17055
* 16912 1
+ 17042 59
= 17057 17058
all 17059
spec 80 9779 2152
spec 17060 17 17061
spec 17056 7610 17062
subst 16978 16988 16980 17053 17063
subst 16978 16980 16820 16986 17064
refl 16975
law 17066
subst 16977 16969 16820 17065 17067
+ 1 16972
= 16973 17069
= 16971 1
* 64 51
* 64 127
+ 17072 17073
* 6686 51
* 6686 142
+ 17075 17076
= 17077 1
+ 64 17073
+ 6686 17076
= 17080 16838
* 6686 1
* 5 70
= 17082 17083
spec 85 5 9795
spec 17084 127 17085
refl 17079
law 17087
subst 17081 17073 16805 17086 17088
+ 1 17076
= 17077 17090
spec 53 64 2152
refl 17074
law 17093
subst 17091 17072 64 17092 17094
subst 17078 17079 16960 17089 17095
* 6686 246
+ 17075 17082
= 17097 17098
* 1378 8
* 1378 5
+ 17101 9817
= 17100 17102
all 17103
spec 74 64 2152
spec 17104 51 17105
spec 17099 127 17106
subst 17071 17074 16960 17096 17107
refl 16970
law 17109
subst 17070 16968 16960 17108 17110
subst 16974 16975 16961 17068 17111
* 16957 1
+ 17082 17054
= 17113 17114
* 16869 1
+ 9817 59
= 17116 17117
all 17118
spec 80 64 2152
spec 17119 16953 17120
spec 17115 7610 17121
subst 16959 16970 16961 17112 17122
subst 16959 16961 16822 16967 17123
* 16954 313
* 16957 591
= 17126 17113
refl 17125
law 17128
subst 17127 313 7610 7654 17129
* 1 591
= 16815 17131
= 16814 1
+ 64 9779
+ 17134 17
+ 6686 9682
+ 17136 1
+ 6686 16852
= 17137 17138
spec 16946 9779 16947
spec 17139 17 17140
= 16814 5069
= 16813 1
* 1 16862
* 5 25
+ 6686 59
= 17145 17146
spec 73 5 7960
spec 17147 1378 17148
= 16813 59
= 1238 1
= 1238 42
refl 475
law 17153
subst 17152 378 1378 9012 17154
subst 17151 16869 16862 16877 17155
refl 478
law 17157
subst 17150 475 16862 17156 17158
subst 17143 17144 17134 17149 17159
refl 479
law 17161
subst 17142 478 17134 17160 17162
subst 17133 17135 16954 17141 17163
refl 480
law 17165
subst 17132 479 16954 17164 17166
subst 16952 17125 16955 17130 17167
subst 16952 16955 16822 17124 17168
refl 481
law 17170
subst 16951 480 16822 17169 17171
subst 16818 16823 16812 16950 17172
subst 16817 481 16812 17173 17171
+ 16807 16862
+ 9779 17175
+ 16805 17176
+ 64 17177
+ 17 17178
+ 17 8978
+ 16826 17180
+ 9682 17181
+ 16824 17182
+ 6686 17183
+ 127 17184
= 17185 1
+ 17 17177
+ 64 17187
+ 127 17183
+ 6686 17189
= 17190 16838
= 17189 1
+ 17 17176
+ 16805 17193
+ 127 17182
+ 16824 17195
= 17196 16845
= 17195 1
+ 17 17175
+ 9779 17199
+ 127 17181
+ 9682 17201
= 17202 16852
= 17201 1
+ 16807 16863
+ 127 17180
+ 16826 17206
= 17207 16859
refl 17205
law 17209
subst 17208 16863 16808 16868 17210
+ 127 16859
+ 16826 128
= 17212 17213
spec 5619 16807 5620
spec 17214 16862 17215
subst 17204 17205 16809 17211 17216
refl 17200
law 17218
subst 17203 17199 16809 17217 17219
+ 127 16852
+ 9682 128
= 17221 17222
spec 5619 9779 5620
spec 17223 17175 17224
subst 17198 17200 16810 17220 17225
refl 17194
law 17227
subst 17197 17193 16810 17226 17228
+ 127 16845
+ 16824 128
= 17230 17231
spec 5619 16805 5620
spec 17232 17176 17233
subst 17192 17194 16811 17229 17234
refl 17188
law 17236
subst 17191 17187 16811 17235 17237
+ 127 16838
+ 6686 128
= 17239 17240
spec 5619 64 5620
spec 17241 17177 17242
subst 17186 17188 16812 17238 17243
= 16803 128
= 16802 1
+ 1 9025
+ 51 17247
* 17248 16862
+ 5 9401
+ 51 17250
* 17251 17180
= 17252 1
+ 16805 16979
+ 64 17254
+ 16862 17255
+ 16824 16981
+ 6686 17257
+ 17180 17258
= 17259 1
+ 16807 1378
+ 9779 17261
+ 16805 17262
+ 64 17263
+ 5 17264
+ 16826 8978
+ 9682 17266
+ 16824 17267
+ 6686 17268
+ 17 17269
= 17270 1
+ 5 17263
+ 64 17272
+ 17 17268
+ 6686 17274
= 17275 16838
= 17274 1
+ 5 17262
+ 16805 17278
+ 17 17267
+ 16824 17280
= 17281 16845
= 17280 1
+ 5 17261
+ 9779 17284
+ 17 17266
+ 9682 17286
= 17287 16852
+ 17 16859
+ 16826 25
= 17289 17290
spec 3046 16807 3047
spec 17291 1378 17292
refl 17285
law 17294
subst 17288 17284 17175 17293 17295
+ 17 16852
+ 9682 25
= 17297 17298
spec 3046 9779 3047
spec 17299 17261 17300
subst 17283 17285 17176 17296 17301
refl 17279
law 17303
subst 17282 17278 17176 17302 17304
+ 17 16845
+ 16824 25
= 17306 17307
spec 3046 16805 3047
spec 17308 17262 17309
subst 17277 17279 17177 17305 17310
refl 17273
law 17312
subst 17276 17272 17177 17311 17313
+ 17 16838
+ 6686 25
= 17315 17316
spec 3046 64 3047
spec 17317 17263 17318
subst 17271 17273 17178 17314 17319
+ 1378 17255
+ 5 17321
+ 8978 17258
+ 17 17323
= 17324 25
= 17323 1
+ 1378 17254
+ 64 17327
+ 8978 17257
+ 6686 17329
= 17330 16838
= 17329 1
+ 1378 16979
+ 16805 17333
+ 8978 16981
+ 16824 17335
= 17336 16845
= 17335 1
+ 1378 16807
+ 9779 17339
+ 8978 16826
+ 9682 17341
= 17342 16852
spec 16875 16807 16876
refl 17340
law 17345
subst 17343 17339 17261 17344 17346
+ 8978 16852
+ 9682 16874
= 17348 17349
+ 9443 8
+ 9443 1
+ 5 17352
= 17351 17353
all 17354
spec 34 1378 2152
spec 17355 9779 17356
spec 17350 16807 17357
subst 17338 17340 17262 17347 17358
refl 17334
law 17360
subst 17337 17333 17262 17359 17361
+ 8978 16845
+ 16824 16874
= 17363 17364
spec 17355 16805 17356
spec 17365 16979 17366
subst 17332 17334 17263 17362 17367
refl 17328
law 17369
subst 17331 17327 17263 17368 17370
+ 8978 16838
+ 6686 16874
= 17372 17373
spec 17355 64 17356
spec 17374 17254 17375
subst 17326 17328 17264 17371 17376
refl 17322
law 17378
subst 17325 17321 17264 17377 17379
+ 17180 1
+ 17 16874
= 17381 17382
spec 3143 1378 3144
spec 17383 17255 17384
subst 17260 17322 17265 17380 17385
subst 17260 17265 17178 17320 17386
* 51 16862
* 17247 16862
+ 17388 17389
* 51 17180
* 17250 17180
+ 17391 17392
= 17393 1
+ 16862 17389
+ 17180 17392
= 17396 17381
= 17392 1
+ 16805 16807
+ 17134 17399
+ 16824 16826
+ 17136 17401
= 17402 1
+ 9779 17399
+ 64 17404
+ 9682 17401
+ 6686 17406
= 17407 16838
+ 9682 16845
+ 16824 16852
= 17409 17410
+ 16911 1
+ 5 17412
= 16914 17413
all 17414
spec 34 9779 2152
spec 17415 16805 17416
spec 17411 16807 17417
refl 17405
law 17419
subst 17408 17404 17254 17418 17420
spec 17139 17399 17140
subst 17403 17405 17255 17421 17422
* 9025 16862
+ 17144 17424
* 5 17180
* 9401 17180
+ 17426 17427
= 17428 1
+ 17134 17424
+ 17136 17427
= 17431 17137
= 17427 1
* 9025 5
* 9025 1378
+ 17434 17435
* 9401 17
* 9401 8978
+ 17437 17438
= 17439 1
+ 16805 17435
+ 16824 17438
= 17442 16845
= 17438 1
* 127 1378
* 1 17445
* 142 8978
* 5 17447
= 17448 59
= 17447 1
* 378 127
* 1237 142
= 17452 7470
refl 17451
law 17454
subst 17453 378 1378 9012 17455
= 1 17452
* 142 268
= 9766 17458
spec 9712 17 9713
spec 17459 127 17460
subst 17457 17451 17445 17461 17455
subst 17450 17451 17012 17456 17462
subst 17450 17012 16806 17017 17463
refl 17446
law 17465
subst 17449 17445 16806 17464 17466
spec 9794 1378 9796
subst 17444 17446 16807 17467 17468
refl 17441
law 17470
subst 17443 17435 16807 17469 17471
+ 1 17438
= 17439 17473
= 17437 1
* 1 163
* 5 161
= 17477 59
refl 17476
law 17479
subst 17478 163 7459 7473 17480
spec 9794 5 9796
subst 17475 17476 16805 17481 17482
refl 17436
law 17484
subst 17474 17434 16805 17483 17485
subst 17440 17441 17399 17472 17486
* 9401 25
+ 17437 9792
= 17488 17489
* 1368 8
* 1368 5
* 1368 1
+ 17492 17493
= 17491 17494
all 17495
spec 74 9025 2152
spec 17496 5 17497
spec 17490 1378 17498
subst 17433 17436 17399 17487 17499
refl 17430
law 17501
subst 17432 17424 17399 17500 17502
+ 1 17427
= 17428 17504
refl 17425
law 17506
subst 17505 17144 17134 17149 17507
subst 17429 17430 17400 17503 17508
* 17250 1
+ 59 9792
= 17510 17511
spec 79 9025 16301
spec 17512 16862 17513
subst 17398 17425 17400 17509 17514
subst 17398 17400 17255 17423 17515
refl 17395
law 17517
subst 17397 17389 17255 17516 17518
+ 1 17392
= 17393 17520
= 17391 1
* 51 1378
+ 3067 17523
* 51 8978
+ 3069 17525
= 17526 1
+ 5 17523
+ 17 17525
= 17529 25
spec 56 1378 2152
refl 17528
law 17532
subst 17530 17523 1378 17531 17533
+ 1 17525
= 17526 17535
refl 17524
law 17537
subst 17536 3067 5 3075 17538
subst 17527 17528 16862 17534 17539
* 51 25
+ 3069 55
= 17541 17542
spec 3091 5 3092
spec 17543 1378 17544
subst 17522 17524 16862 17540 17545
refl 17390
law 17547
subst 17521 17388 16862 17546 17548
subst 17394 17395 17256 17519 17549
* 17251 1
+ 55 17510
= 17551 17552
spec 2536 17247 2537
spec 17553 16862 17554
subst 17253 17390 17256 17550 17555
subst 17253 17256 17178 17387 17556
* 17248 475
* 17251 1238
= 17559 17551
refl 17558
law 17561
subst 17560 475 16862 17156 17562
* 1 1238
= 16802 17564
= 696 1
+ 17247 51
+ 17250 51
= 17568 1
+ 51 9025
+ 1 17570
spec 6098 9025 6100
+ 9025 51
+ 1 17573
+ 9401 51
+ 5 17575
= 17576 8
+ 9401 1
+ 1 9401
= 17578 17579
spec 15 9025 2152
spec 17580 51 17581
refl 17574
law 17583
subst 17577 17573 17570 17582 17584
+ 17250 1
+ 5 17578
= 17586 17587
spec 22 9025 6155
spec 17588 51 17589
subst 17569 17574 17571 17585 17590
subst 17569 17571 17248 17572 17591
s 17247
= 1 17568
+ 17247 0
s 17595
+ 17250 0
s 17597
= 17598 208
add0 17247
law 17600
refl 17596
law 17602
subst 17599 17595 17247 17601 17603
addS 17247 0
law 17605
subst 17569 17596 17593 17604 17606
refl 17567
law 17608
subst 17594 17567 17593 17607 17609
= 696 208
= 598 1
* 7610 1
* 7612 5
= 17614 1
+ 55 268
+ 3067 1145
= 17617 1
+ 1 268
+ 5 1145
= 17620 8
refl 17619
law 17622
subst 17621 268 9025 9801 17623
+ 1 1145
= 17617 17625
refl 17616
law 17627
subst 17626 55 1 6192 17628
subst 17618 17619 17247 17624 17629
spec 7632 1 7633
subst 17615 17616 17247 17630 17631
= 598 64
refl 318
law 17634
subst 17633 313 7610 7654 17635
subst 17612 17613 17247 17632 17636
refl 474
law 17638
subst 17611 318 17247 17637 17639
subst 17566 17593 17567 17610 17640
subst 17566 17567 17248 17592 17641
refl 476
law 17643
subst 17565 474 17248 17642 17644
subst 17246 17558 17249 17563 17645
subst 17246 17249 17178 17557 17646
refl 477
law 17648
subst 17245 476 17178 17647 17649
subst 16804 17179 16812 17244 17650
subst 16804 16812 481 17174 17651
gen 17652
gen 17653
gen 17654
gen 17655
mp 486 16801 17656
intro 17657
imp 453 15667
all 17659
imp 17660 89
all 17661
imp 17662 89
imp 219 17663
all 17664
spec 17664 1 2152
mp 107 17666 7370
intro 17667
imp 317 15667
all 17669
imp 17670 89
all 17671
imp 17672 89
imp 409 17673
imp 17664 17674
all 17675
imp 5860 464
all 17677
imp 17678 89
all 17679
imp 17680 89
imp 112 17681
ind 17664
s 10651
* 17684 1
* 333 0
s 17686
= 17685 17687
imp 17688 89
all 17689
imp 17690 89
imp 5860 17691
all 17692
spec 17679 0 2152
mp 17693 17694 5879
intro 17695
intro 17696
mp 17682 17683 17697
spec 14913 5 14914
mp 117 17699 14916
mp 409 17700 2152
mp 219 2152 17701
* 12852 17
s 17703
= 15677 17704
imp 17705 89
all 17706
imp 17707 89
imp 8851 17708
all 17709
imp 17710 89
all 17711
imp 17712 89
* 414 5
= 17714 15853
imp 17715 89
all 17716
imp 17717 89
imp 17718 89
all 17719
* 544 5
= 17721 15864
imp 17722 89
all 17723
imp 17724 89
imp 17725 89
all 17726
imp 17727 89
imp 1209 17728
imp 5273 17729
imp 14429 17730
imp 1944 17731
imp 8545 9529
imp 259 17733
all 17734
* 715 5
s 15889
= 17736 17737
imp 17738 89
all 17739
imp 17740 89
imp 17741 89
all 17742
imp 17743 89
imp 409 17744
imp 8170 17745
imp 17735 17746
imp 4022 17747
all 17748
imp 393 9533
imp 259 17750
all 17751
* 8416 5
* 897 1
s 17754
= 17753 17755
imp 17756 89
all 17757
imp 17758 89
imp 17759 89
all 17760
imp 17761 89
imp 409 17762
imp 405 17763
imp 17752 17764
imp 4077 17765
all 17766
all 17767
spec 430 127 2152
spec 17768 17 17769
spec 17749 17 17770
spec 17732 5 17771
mp 389 17772 2152
mp 401 17773 2152
mp 5269 17774 5318
mp 1904 17775 2152
* 15963 17
s 17777
= 15989 17778
imp 17779 89
all 17780
imp 17781 89
imp 12622 17782
all 17783
imp 17784 89
all 17785
imp 17786 89
= 7 2261
imp 17788 89
all 17789
imp 17790 89
* 13346 1
* 14696 17
s 17793
= 17792 17794
imp 17795 89
all 17796
imp 17797 89
imp 17791 17798
all 17799
imp 17800 89
all 17801
imp 17802 89
* 142 17778
+ 17804 17
* 15963 17805
s 17806
= 15989 17807
imp 17808 89
all 17809
imp 17810 89
imp 12622 17811
all 17812
* 17 15853
+ 17814 1
spec 17801 17815 2152
* 8416 1
= 17817 5
imp 17818 89
all 17819
imp 17820 89
s 16065
* 15725 17822
* 127 17822
+ 17824 5
* 12852 17825
s 17826
= 1 17807
* 15963 1
s 17829
* 142 17830
+ 17831 1
* 15963 17832
s 17833
* 15965 17830
= 17834 17835
* 14696 1
s 17837
* 5 17838
+ 17839 1
* 14696 17840
s 17841
* 14696 5
s 17843
* 17844 17838
= 17842 17845
all 17846
spec 441 12852 2152
spec 17847 127 17848
spec 17836 5 17849
refl 17827
law 17851
subst 17828 17827 17823 17850 17852
imp 2794 89
* 15965 17778
= 15989 17855
imp 17856 89
all 17857
imp 17858 89
* 14696 394
s 17860
= 17817 17861
imp 17862 89
all 17863
imp 17864 89
* 17861 5
= 17817 17866
imp 17867 89
all 17868
imp 17869 89
imp 17865 17870
= 15922 17
imp 17872 89
all 17873
imp 17874 89
= 15922 69
imp 17876 89
all 17877
imp 17878 89
imp 17875 17879
all 17880
* 208 542
s 17882
spec 279 17883 2152
spec 17881 15725 17884
spec 17871 17822 17885
= 17792 17861
imp 17887 89
all 17888
imp 17889 89
imp 4039 17890
spec 17891 1 2152
spec 224 142 2613
spec 281 142 2607
mp 12622 17894 2152
mp 2341 17893 17895
mp 17854 17896 2152
mp 1246 17892 17897
mp 15993 17886 17898
mp 17859 2152 17899
intro 17900
* 14696 127
s 17902
* 17861 17903
= 17792 17904
imp 17905 89
all 17906
imp 17907 89
subst 770 1 142 2152 2241
* 2261 720
s 17910
* 17911 1
= 17912 5
imp 17913 89
all 17914
imp 17915 89
* 17822 15725
= 1 17855
* 15965 1
* 1 15965
= 17919 17920
spec 66 15725 2152
spec 17921 17822 17922
refl 17823
law 17924
subst 17918 17823 17917 17923 17925
* 593 549
s 17927
* 17928 1
= 17929 17778
imp 17930 89
all 17931
imp 17932 89
= 17912 17903
imp 17934 89
all 17935
imp 17936 89
* 17903 5
= 17912 17938
imp 17939 89
all 17940
imp 17941 89
imp 17937 17942
* 7693 902
s 17944
* 17945 1
= 17946 17
imp 17947 89
all 17948
imp 17949 89
= 17946 69
imp 17951 89
all 17952
imp 17953 89
imp 17950 17954
all 17955
* 591 542
s 17957
spec 279 17958 2152
spec 17956 17822 17959
spec 17943 15725 17960
* 17958 17
= 17962 17822
spec 17931 17 2152
mp 17963 17964 2152
intro 17965
mp 17933 17961 17966
subst 17916 17917 17823 17926 17967
subst 17908 142 1 17909 17968
mp 17859 2152 17969
intro 17970
mp 17854 17901 17971
intro 17972
dne 17973
subst 17821 17823 17827 17853 17974
intro 17975
gen 17976
mp 17813 17816 17977
intro 17978
mp 17803 2152 17979
intro 17980
gen 17981
mp 17717 2152 17982
intro 17983
dne 17984
mp 17787 2152 17985
intro 17986
gen 17987
mp 17720 17776 17988
intro 17989
dne 17990
mp 17713 2152 17991
intro 17992
gen 17993
mp 17662 17702 17994
intro 17995
dne 17996
intro 17997
intro 17998
gen 17999
mp 17676 17698 18000
mp 17665 17668 18001
intro 18002
intro 18003
gen 18004
gen 18005
mp 473 17658 18006
intro 18007
* 17 7425
+ 18009 5
* 127 18010
s 18011
= 18012 1
* 5 1730
* 1 18014
+ 3198 6686
+ 18015 18016
+ 51 18017
s 378
* 18019 7425
= 1 18020
= 18020 1
+ 51 6686
+ 51 3198
* 18023 18024
+ 51 1378
* 18026 7460
= 18027 1
+ 18015 6686
+ 18024 18029
* 5 16806
+ 18031 1378
+ 7460 18032
= 18033 1
+ 3198 18029
+ 51 18035
+ 7459 18032
+ 51 18037
= 18038 246
+ 18031 1
+ 7459 18040
+ 7459 1
+ 18031 18042
= 18041 18043
+ 1373 8
+ 5 7464
= 18045 18046
all 18047
spec 34 3198 2152
spec 18048 18015 18049
spec 18044 6686 18050
refl 18036
law 18052
subst 18039 18035 18017 18051 18053
+ 7460 1
+ 51 18042
= 18055 18056
spec 2507 3198 2508
spec 18057 18029 18058
subst 18034 18036 18018 18054 18059
* 51 18024
* 6686 18024
+ 18061 18062
* 51 7460
* 1378 7460
+ 18064 18065
= 18066 1
+ 18024 18062
+ 7460 18065
= 18069 18055
= 18065 1
+ 6686 18015
+ 1378 1
+ 1 1378
= 18073 18074
spec 15 6686 2152
spec 18075 18015 18076
* 6686 3198
+ 17075 18078
* 1378 51
* 1378 7459
+ 18080 18081
= 18082 1
+ 6686 18078
+ 1378 18081
= 18085 18073
= 18081 1
* 1 1730
* 5 18088
* 5 6729
* 17 18090
= 18091 1
* 64 1730
spec 17084 1730 17085
* 59 1730
* 69 6729
* 1 6729
= 18096 18097
refl 18095
law 18099
subst 18098 59 64 6691 18100
= 1 18096
spec 9697 1 9698
spec 84 1730 18103
subst 18102 18095 18089 18104 18100
subst 18092 18095 18093 18101 18105
subst 18092 18093 18015 18094 18106
* 17 3198
* 5 18108
* 127 7459
* 17 18110
= 18111 70
= 18110 1
* 3198 17
spec 9824 17 9825
* 70 17
* 163 127
= 18117 9025
refl 18116
law 18119
subst 18118 70 3198 9303 18120
= 1 18117
spec 9696 17 9835
subst 18122 18116 18108 18123 18120
subst 18113 18116 18114 18121 18124
subst 18113 18114 18088 18115 18125
refl 18109
law 18127
subst 18112 18108 18088 18126 18128
spec 11425 3198 11426
subst 18087 18109 18089 18129 18130
subst 18087 18089 18015 18107 18131
refl 18084
law 18133
subst 18086 18078 18015 18132 18134
+ 1 18081
= 18082 18136
spec 53 6686 2152
refl 18079
law 18139
subst 18137 17075 6686 18138 18140
subst 18083 18084 18072 18135 18141
* 1378 246
+ 18080 9817
= 18143 18144
* 8978 8
+ 9684 9845
= 18146 18147
all 18148
spec 74 6686 2152
spec 18149 51 18150
spec 18145 3198 18151
subst 18071 18079 18072 18142 18152
subst 18071 18072 18029 18077 18153
refl 18068
law 18155
subst 18070 18062 18029 18154 18156
+ 1 18065
= 18066 18158
= 18064 1
* 51 3198
+ 1595 18161
* 51 7459
+ 1595 18163
= 18164 1
+ 51 18161
+ 51 18163
= 18167 246
spec 56 3198 2152
refl 18166
law 18170
subst 18168 18161 3198 18169 18171
+ 1 18163
= 18164 18173
refl 18162
law 18175
subst 18174 1595 51 2520 18176
subst 18165 18166 18024 18172 18177
spec 3087 3198 3093
subst 18160 18162 18024 18178 18179
refl 18063
law 18181
subst 18159 18061 18024 18180 18182
subst 18067 18068 18030 18157 18183
* 18026 1
+ 55 9817
= 18185 18186
spec 2536 6686 2537
spec 18187 18024 18188
subst 18028 18063 18030 18184 18189
subst 18028 18030 18018 18060 18190
* 18023 432
* 18026 7425
= 18193 18185
= 7425 1
+ 3198 51
+ 1 7459
= 18042 18197
spec 15 3198 2152
spec 18198 51 18199
s 3198
= 1 7463
= 7463 1
+ 3198 0
s 18204
= 7484 208
add0 3198
law 18207
refl 18205
law 18209
subst 18206 18204 3198 18208 18210
addS 3198 0
law 18212
subst 18203 18205 18201 18211 18213
refl 18196
law 18215
subst 18202 18196 18201 18214 18216
= 7425 208
refl 432
law 18219
subst 18218 70 3198 9303 18220
subst 18195 18201 18196 18217 18221
subst 18195 18196 18024 18200 18222
refl 18192
law 18224
subst 18194 432 18024 18223 18225
* 1 7425
= 18020 18227
= 18019 1
+ 6686 51
spec 18075 51 18076
s 6686
+ 1378 51
= 1 18233
= 18233 1
+ 6686 0
s 18236
+ 1378 0
s 18238
= 18239 208
add0 6686
law 18241
refl 18237
law 18243
subst 18240 18236 6686 18242 18244
addS 6686 0
law 18246
subst 18235 18237 18232 18245 18247
refl 18230
law 18249
subst 18234 18230 18232 18248 18250
= 18019 208
refl 437
law 18253
subst 18252 69 6686 9191 18254
subst 18229 18232 18230 18251 18255
subst 18229 18230 18023 18231 18256
refl 438
law 18258
subst 18228 437 18023 18257 18259
subst 18022 18192 18025 18226 18260
subst 18022 18025 18018 18191 18261
subst 18021 438 18018 18262 18259
+ 18017 51
+ 7459 1378
+ 18031 18265
+ 18266 51
= 18267 1
+ 51 18016
+ 18015 18269
+ 18031 246
+ 51 18040
= 18271 18272
* 17 16825
+ 18274 8
+ 18274 1
+ 5 18276
= 18275 18277
all 18278
spec 34 18015 2152
spec 18279 51 18280
spec 18273 18016 18281
+ 18016 51
+ 18015 18283
+ 18265 51
+ 18031 18285
= 18286 18040
= 18285 1
+ 3198 18023
+ 7459 246
= 18290 18056
spec 18048 51 18049
spec 18291 6686 18292
+ 3198 18230
+ 7459 18233
= 18295 18042
refl 18294
law 18297
subst 18296 18230 18023 18231 18298
+ 18265 1
+ 7459 18073
= 18300 18301
+ 1373 5
+ 18303 1
= 18304 18045
all 18305
spec 23 3198 2152
spec 18306 6686 18307
spec 18302 51 18308
subst 18288 18294 18289 18299 18309
subst 18288 18289 18269 18293 18310
refl 18284
law 18312
subst 18287 18283 18269 18311 18313
+ 18266 1
+ 18031 18300
= 18315 18316
+ 18274 5
+ 18318 1
= 18319 18275
all 18320
spec 23 18015 2152
spec 18321 18016 18322
spec 18317 51 18323
subst 18268 18284 18270 18314 18324
subst 18268 18270 18018 18282 18325
s 18017
= 1 18267
+ 18017 0
s 18329
+ 18266 0
s 18331
= 18332 208
add0 18017
law 18334
refl 18330
law 18336
subst 18333 18329 18017 18335 18337
addS 18017 0
law 18339
subst 18268 18330 18327 18338 18340
refl 18264
law 18342
subst 18328 18264 18327 18341 18343
= 18012 208
= 18011 1
* 1 6686
+ 18347 5
+ 1 18348
* 17 18349
* 5 1378
+ 18351 17
+ 5 18352
* 127 18353
= 18354 1
* 17 18348
+ 70 18356
* 127 18352
+ 163 18358
= 18359 1
+ 3198 18356
+ 7459 18358
= 18362 18042
= 18358 1
* 17 18347
+ 18365 69
* 127 18351
+ 18367 378
= 18368 1
+ 18015 69
+ 18031 378
= 18371 18040
refl 18370
law 18373
subst 18372 69 6686 9191 18374
+ 1 378
= 18368 18376
= 18367 1
* 17 6686
* 1 18379
* 5 17445
= 18381 59
= 17445 1
* 6686 17
spec 11425 17 11426
* 69 17
= 17451 9025
refl 18386
law 18388
subst 18387 69 6686 9191 18389
= 1 17451
spec 11435 17 11436
subst 18391 18386 18379 18392 18389
subst 18383 18386 18384 18390 18393
subst 18383 18384 18014 18385 18394
refl 18380
law 18396
subst 18382 18379 18014 18395 18397
* 3198 6686
spec 9824 6686 9825
* 70 6686
* 163 1378
= 18402 9779
refl 18401
law 18404
subst 18403 70 3198 9303 18405
= 1 18402
spec 9696 6686 9835
subst 18407 18401 18365 18408 18405
subst 18378 18401 18399 18406 18409
subst 18378 18399 18380 18400 18410
subst 18378 18380 18015 18398 18411
refl 18366
law 18413
subst 18377 18365 18015 18412 18414
subst 18369 18370 18029 18375 18415
+ 18351 1
* 127 18417
+ 18367 268
= 18418 18419
spec 8992 18347 8993
spec 18420 5 18421
subst 18364 18366 18029 18416 18422
refl 18361
law 18424
subst 18363 18356 18029 18423 18425
+ 1 18358
= 18359 18427
refl 18357
law 18429
subst 18428 70 3198 9303 18430
subst 18360 18361 18035 18426 18431
spec 8992 1 8993
spec 16244 18348 18433
subst 18355 18357 18035 18432 18434
subst 18355 18035 18017 18051 18435
= 18011 268
= 18010 1
+ 18348 1
+ 18352 5
= 18440 1
+ 18347 13
+ 18351 8
+ 5 18417
= 18443 18444
* 17 8978
+ 18446 8
+ 18446 1
+ 5 18448
= 18447 18449
all 18450
spec 34 18347 2152
spec 18451 1 18452
spec 18445 5 18453
+ 18347 8
+ 18351 18
= 18456 18417
refl 18455
law 18458
subst 18457 8 13 12118 18459
+ 18352 1
+ 18351 25
= 18461 18462
+ 18446 5
+ 18464 1
= 18465 18447
all 18466
spec 23 18347 2152
spec 18467 5 18468
spec 18463 1 18469
subst 18441 18455 18442 18460 18470
subst 18441 18442 18349 18454 18471
= 18010 13
= 18009 1
* 5 18024
* 17 7460
= 18476 1
+ 5 18347
spec 2314 18347 2315
* 5 3198
+ 7949 18480
* 17 7459
+ 8975 18482
= 18483 1
+ 5 18480
+ 17 18482
= 18486 25
= 18482 1
* 64 17
spec 17084 17 17085
* 59 17
* 69 127
= 18492 9025
refl 18491
law 18494
subst 18493 59 64 6691 18495
= 1 18492
spec 84 17 18103
subst 18497 18491 18480 18498 18495
subst 18488 18491 18489 18496 18499
subst 18488 18489 18347 18490 18500
refl 18485
law 18502
subst 18487 18480 18347 18501 18503
+ 1 18482
= 18483 18505
refl 18481
law 18507
subst 18506 7949 5 6715 18508
subst 18484 18485 18478 18504 18509
spec 16260 3198 16261
subst 18477 18481 18478 18510 18511
subst 18477 18478 18348 18479 18512
= 18009 70
refl 433
law 18515
subst 18514 432 18024 18223 18516
subst 18474 18475 18348 18513 18517
refl 434
law 18519
subst 18473 433 18348 18518 18520
subst 18438 18439 18349 18472 18521
refl 435
law 18523
subst 18437 434 18349 18522 18524
subst 18346 18350 18017 18436 18525
refl 436
law 18527
subst 18345 435 18017 18526 18528
subst 18013 18327 18264 18344 18529
subst 18013 18264 18018 18326 18530
subst 18013 18018 438 18263 18531
gen 18532
gen 18533
gen 18534
mp 442 18008 18535
intro 18536
* 800 5
* 17958 1
s 18539
= 18538 18540
imp 18541 89
all 18542
imp 18543 89
imp 18544 89
all 18545
imp 18546 89
= 58 394
imp 18548 89
all 18549
spec 14428 208 2152
spec 250 1 2152
mp 250 18551 18552
spec 5118 127 5124
+ 208 5
= 18555 17
spec 451 5 2152
+ 6 17
= 18558 1
+ 51 13
+ 183 5
= 1 18561
= 18561 1
+ 3029 5
= 18564 1
+ 51 18
= 18566 246
refl 2505
law 18568
subst 18567 8 13 12118 18569
spec 3054 1 3055
subst 18565 2505 18560 18570 18571
= 18561 13
refl 7
law 18574
subst 18573 6 2312 2335 18575
subst 18563 2504 18560 18572 18576
subst 18562 7 18560 18577 18575
+ 246 5
spec 2506 5 6105
= 18558 42
refl 18555
law 18582
subst 18581 208 246 6129 18583
subst 18559 18579 18560 18580 18584
subst 18559 18560 7 18578 18585
subst 18559 7 17 2152 18586
mp 18556 18557 18587
intro 18588
mp 453 18554 18589
mp 6801 18590 2152
mp 1209 18553 18591
* 13605 5
s 17929
= 18593 18594
imp 18595 89
all 18596
imp 18597 89
imp 18598 89
all 18599
imp 18600 89
* 800 1
* 799 799
* 799 18603
s 18604
= 18602 18605
imp 18606 89
all 18607
= 246 799
imp 18609 89
all 18610
imp 18611 89
spec 376 410 2152
= 246 598
imp 18614 89
all 18615
imp 18616 89
imp 259 18617
imp 3779 18618
spec 266 183 2152
spec 18619 394 18620
mp 3775 18621 13776
mp 4022 18622 2152
mp 18612 18613 18623
* 13679 5
s 17912
= 18625 18626
imp 18627 89
all 18628
imp 18629 89
imp 18630 89
all 18631
imp 18632 89
* 591 13604
* 7060 18634
+ 18635 5
* 13605 18636
= 18637 18594
imp 18638 89
all 18639
imp 18640 89
* 313 799
* 7424 18642
+ 18643 1
spec 18631 18644 2152
* 800 18644
* 17958 18643
s 18647
= 18646 18648
spec 18639 18643 2152
= 18637 1
* 800 18643
+ 18652 18602
* 13605 18635
+ 18654 18593
= 18655 1
+ 18652 18605
* 13604 13604
* 13604 18658
s 18659
+ 18654 18660
= 18661 1
* 543 18643
s 18663
+ 18652 18664
* 1524 18635
s 18666
+ 18654 18667
= 18668 1
+ 800 543
* 18670 18643
s 18671
+ 13605 1524
* 18673 18635
s 18674
* 1 18635
s 18676
= 18675 18677
= 1 17928
= 17928 1
+ 313 183
* 18681 542
s 18682
+ 591 313
* 18684 549
s 18685
= 18686 1
+ 799 543
s 18688
= 1 18673
+ 13605 1
+ 13604 1
s 18692
= 18691 18693
spec 11 799 2152
spec 18694 543 18695
refl 18670
law 18697
subst 18690 18670 18689 18696 18698
= 18686 208
* 18684 1
+ 601 318
= 18701 18702
+ 593 5
* 18704 1
+ 8962 59
= 18705 18706
all 18707
spec 80 313 2152
spec 18708 183 18709
spec 18703 542 18710
refl 18683
law 18712
subst 18700 18682 18688 18711 18713
subst 18687 18689 18670 18699 18714
s 11304
= 17928 18716
+ 313 17
s 18718
= 1 18684
addS 313 17
law 18721
refl 18681
law 18723
subst 18720 18681 18719 18722 18724
= 593 208
+ 591 127
= 1 18727
refl 18718
law 18729
subst 18728 18718 142 2152 18730
refl 591
law 18732
subst 18726 142 18718 18731 18733
subst 16388 18719 18681 18725 18734
refl 17958
law 18736
subst 18717 591 18681 18735 18737
subst 18680 18683 18670 18715 18738
subst 18679 17958 18670 18739 18737
refl 18672
law 18741
subst 18678 18670 17958 18740 18742
+ 18652 18663
s 18744
+ 18654 18666
s 18746
= 18747 208
= 1 18674
* 18673 1
* 13605 1
* 1524 1
+ 18751 18752
= 18750 18753
+ 13679 5
* 18755 1
* 13679 1
+ 18757 59
= 18756 18758
all 18759
spec 80 800 2152
spec 18760 543 18761
spec 18754 18643 18762
refl 18671
law 18764
subst 18749 18671 18744 18763 18765
refl 18745
law 18767
subst 18748 18744 18671 18766 18768
addS 18652 18663
law 18770
subst 18669 18745 18672 18769 18771
subst 18669 18672 18648 18743 18772
+ 18654 208
= 18661 18774
= 1 18666
= 18666 1
* 183 7424
* 542 18642
* 18778 18779
* 549 18634
* 1 18781
= 18782 18659
* 313 7060
= 1 18784
= 18784 1
* 313 10663
* 591 7051
= 18788 601
refl 18787
law 18790
subst 18789 10663 542 2152 18791
+ 18351 7459
+ 6686 18793
+ 5 18794
= 1 18788
= 18788 1
+ 5 6686
* 7610 18798
* 7612 8969
= 18800 1
+ 18798 18793
+ 8969 1
+ 17 18073
= 18803 18804
spec 3143 6686 3144
spec 18805 18793 18806
* 51 18798
* 127 18798
+ 18808 18809
* 51 8969
* 142 8969
+ 18811 18812
= 18813 1
+ 18798 18809
+ 8969 18812
= 18816 18803
= 18812 1
+ 7459 18351
spec 7466 18351 7467
* 127 6686
+ 163 18821
* 142 1378
+ 161 18823
= 18824 1
+ 7459 18821
+ 1373 18823
= 18827 7464
= 18823 1
* 5 378
* 17 1237
= 18831 70
refl 18830
law 18833
subst 18832 378 1378 9012 18834
* 7459 17
spec 9693 17 9699
* 163 17
* 161 127
= 18839 9025
refl 18838
law 18841
subst 18840 163 7459 7473 18842
= 1 18839
spec 9708 17 9714
subst 18844 18838 18821 18845 18842
subst 18829 18838 18836 18843 18846
subst 18829 18836 18830 18837 18847
subst 18829 18830 18351 18835 18848
refl 18826
law 18850
subst 18828 18821 18351 18849 18851
+ 1 18823
= 18824 18853
refl 18822
law 18855
subst 18854 163 7459 7473 18856
subst 18825 18826 18819 18852 18857
* 142 25
+ 161 1147
= 18859 18860
* 394 8
+ 1112 1114
= 18862 18863
all 18864
spec 74 127 2152
spec 18865 5 18866
spec 18861 6686 18867
subst 18818 18822 18819 18858 18868
subst 18818 18819 18793 18820 18869
refl 18815
law 18871
subst 18817 18809 18793 18870 18872
+ 1 18812
= 18813 18874
= 18811 1
* 51 6686
+ 3067 18877
+ 3069 17523
= 18879 1
+ 5 18877
+ 17 17523
= 18882 25
spec 56 6686 2152
refl 18881
law 18885
subst 18883 18877 6686 18884 18886
+ 1 17523
= 18879 18888
refl 18878
law 18890
subst 18889 3067 5 3075 18891
subst 18880 18881 18798 18887 18892
spec 17543 6686 17544
subst 18876 18878 18798 18893 18894
refl 18810
law 18896
subst 18875 18808 18798 18895 18897
subst 18814 18815 18802 18873 18898
spec 7632 18798 7633
subst 18801 18810 18802 18899 18900
subst 18801 18802 18795 18807 18901
* 7610 10663
* 7612 7051
= 18904 7630
= 7051 1
* 3029 5
= 9003 1
+ 3067 69
= 9006 1
+ 5 69
= 9009 25
refl 18911
law 18913
subst 18912 69 6686 9191 18914
= 9006 18376
refl 18909
law 18917
subst 18916 3067 5 3075 18918
subst 18910 18911 18798 18915 18919
= 17613 17616
spec 2536 17 2537
spec 18921 5 18922
subst 18908 18909 18798 18920 18923
= 7051 3198
spec 5070 51 5071
= 1 7637
= 7637 1
= 7642 208
refl 2324
law 18930
subst 18929 2323 17 4952 18931
addS 17 0
law 18933
subst 18928 2324 183 18932 18934
refl 2294
law 18936
subst 18927 2294 183 18935 18937
subst 6057 2294 3029 18926 18938
refl 10663
law 18940
subst 18925 183 3029 18939 18941
subst 18906 18907 18798 18924 18942
refl 18903
law 18944
subst 18905 10663 18798 18943 18945
* 1 7051
= 18788 18947
subst 18948 313 7610 7654 18791
subst 18797 18903 18799 18946 18949
subst 18797 18799 18795 18902 18950
subst 18796 18787 18795 18951 18791
* 3029 7607
+ 17 1373
* 7610 18954
= 18955 1
+ 6686 18351
+ 7607 18957
+ 1378 18446
+ 18954 18959
= 18960 1
+ 7459 18957
+ 5 18962
+ 1373 18959
+ 17 18964
= 18965 25
= 18964 1
+ 6686 18819
+ 1373 18446
+ 1378 18969
= 18970 18073
refl 18968
law 18972
subst 18971 18819 18793 18820 18973
+ 1373 18073
+ 1378 7464
= 18975 18976
+ 9359 8
+ 9359 1
+ 5 18979
= 18978 18980
all 18981
spec 34 7459 2152
spec 18982 6686 18983
spec 18977 18351 18984
subst 18967 18968 18794 18974 18985
refl 18963
law 18987
subst 18966 18962 18794 18986 18988
+ 18954 1
+ 17 7464
= 18990 18991
spec 3143 7459 3144
spec 18992 18957 18993
subst 18961 18963 18795 18989 18994
* 51 7607
* 17 7607
+ 18996 18997
* 51 18954
* 127 18954
+ 18999 19000
= 19001 1
+ 7607 18997
+ 18954 19000
= 19004 18990
= 19000 1
+ 69 18482
* 127 1373
+ 378 19008
= 19009 1
+ 6686 18482
+ 1378 19008
= 19012 18073
= 19008 1
* 6686 127
spec 11425 127 11426
* 378 142
= 19017 7470
refl 18492
law 19019
subst 19018 69 6686 9191 19020
= 1 19017
spec 11435 127 11436
subst 19022 18492 18482 19023 19020
subst 19014 18492 19015 19021 19024
subst 19014 19015 18351 19016 19025
refl 19011
law 19027
subst 19013 18482 18351 19026 19028
+ 1 19008
= 19009 19030
refl 19007
law 19032
subst 19031 69 6686 9191 19033
subst 19010 19011 18957 19029 19034
* 127 25
+ 378 268
= 19036 19037
spec 8992 5 8993
spec 19038 7459 19039
subst 19006 19007 18957 19035 19040
refl 19003
law 19042
subst 19005 18997 18957 19041 19043
+ 1 19000
= 19001 19045
= 18999 1
+ 3067 18163
* 51 1373
+ 3069 19049
= 19050 1
+ 5 18163
+ 17 19049
= 19053 25
spec 56 7459 2152
refl 19052
law 19056
subst 19054 18163 7459 19055 19057
+ 1 19049
= 19050 19059
refl 19048
law 19061
subst 19060 3067 5 3075 19062
subst 19051 19052 7607 19058 19063
spec 17543 7459 17544
subst 19047 19048 7607 19064 19065
refl 18998
law 19067
subst 19046 18996 7607 19066 19068
subst 19002 19003 18958 19044 19069
spec 18921 7607 18922
subst 18956 18998 18958 19070 19071
subst 18956 18958 18795 18995 19072
* 3029 7424
* 7610 7060
= 19075 17613
refl 19074
law 19077
subst 19076 7424 7607 7658 19078
* 1 7060
= 18784 19080
refl 18778
law 19082
subst 19081 183 3029 18939 19083
subst 18786 19074 18953 19079 19084
subst 18786 18953 18795 19073 19085
subst 18786 18795 18787 18952 19086
subst 18786 18787 799 18792 19087
subst 18785 18778 799 19088 19083
* 13604 1
= 19090 18659
= 1 18781
= 18781 1
* 542 313
* 19094 799
* 549 591
* 19096 13604
* 1 13604
= 19097 19098
spec 11305 313 11306
refl 19095
law 19101
subst 19099 19094 799 19100 19102
= 1 19097
* 19096 1
* 549 601
= 19105 19106
spec 11332 313 11333
spec 19107 799 19108
subst 19104 19095 18779 19109 19102
subst 19093 19095 18603 19103 19110
refl 18779
law 19112
subst 19092 18779 18603 19111 19113
refl 18604
law 19115
subst 19091 18603 18779 19114 19116
subst 18783 799 18778 19089 19117
* 7060 1
* 1524 19119
* 18784 4054
= 19120 19121
* 8601 59
* 598 4113
= 19123 19124
all 19125
* 6535 59
* 13822 70
= 19127 19128
all 19129
all 19130
spec 384 183 2152
spec 19131 542 19132
spec 19126 7424 19133
spec 19122 18642 19134
subst 18777 18780 18604 19118 19135
refl 18663
law 19137
subst 18776 18663 18604 19136 19138
refl 18657
law 19140
subst 18775 18604 18663 19139 19141
subst 18662 18665 18648 18773 19142
+ 18654 1
= 18655 19144
refl 18653
law 19146
subst 19145 18602 18605 2152 19147
subst 18656 18657 18648 19143 19148
+ 18635 1
* 13605 19150
+ 18654 18751
= 19151 19152
* 13679 8
+ 18625 18757
= 19154 19155
all 19156
spec 74 800 2152
spec 19157 18643 19158
spec 19153 1 19159
subst 18651 18653 18648 19149 19160
mp 18649 18650 19161
intro 19162
mp 18641 18645 19163
intro 19164
mp 18633 2152 19165
intro 19166
gen 19167
mp 18608 18624 19168
intro 19169
dne 19170
mp 18601 2152 19171
intro 19172
gen 19173
mp 18550 18592 19174
intro 19175
dne 19176
mp 18547 2152 19177
intro 19178
gen 19179
mp 408 2152 19180
intro 19181
dne 19182
intro 19183
intro 19184
intro 19185
intro 19186
gen 19187
gen 19188
gen 19189
gen 19190
mp 431 18537 19191
intro 19192
* 1237 69
= 19194 1
* 127 83
* 127 69
* 142 19197
= 19198 1
* 127 17083
* 161 163
= 1 19201
spec 9708 70 9714
refl 380
law 19204
subst 19202 380 19200 19203 19205
= 19198 1147
= 19197 1
* 17 163
= 1 19209
= 19209 1
= 19209 70
refl 17083
law 19213
subst 19212 70 3198 9303 19214
subst 19211 18480 18347 18501 19215
subst 19210 17083 18347 19216 19214
* 17 64
= 18821 1
* 1 69
= 18830 59
refl 19220
law 19222
subst 19221 69 6686 9191 19223
* 3198 5
spec 9824 5 9825
* 70 5
= 18838 3198
refl 19227
law 19229
subst 19228 70 3198 9303 19230
= 1 18838
spec 9696 5 9835
subst 19232 19227 19218 19233 19230
subst 19219 19227 19225 19231 19234
subst 19219 19225 19220 19226 19235
subst 19219 19220 18347 19224 19236
= 19197 268
refl 83
law 19239
subst 19238 59 64 6691 19240
subst 19208 19218 18347 19237 19241
subst 19208 18347 17083 19217 19242
refl 19196
law 19244
subst 19207 83 17083 19243 19245
subst 19199 19200 380 19206 19246
spec 17459 59 17460
subst 19195 19196 380 19247 19248
gen 19249
gen 19250
gen 19251
gen 19252
mp 385 19193 19253
intro 19254
* 17 1730
s 19256
= 10666 19257
imp 19258 89
all 19259
imp 19260 89
s 59
* 6 19262
= 19263 371
spec 19259 19262 2152
s 64
* 208 19266
* 1 6525
s 19268
= 19267 19269
* 6 5
s 19271
* 7832 19272
= 19273 1
+ 6525 19268
+ 6525 19275
+ 6525 19276
+ 1 19277
+ 1 19278
+ 1 19279
+ 51 19280
+ 51 19281
* 208 7011
s 19283
* 6 1609
s 19285
= 1 19286
= 19286 1
+ 19281 51
+ 369 370
+ 369 19290
+ 369 19291
+ 5 19292
+ 5 19293
+ 5 19294
+ 51 19295
+ 19296 51
= 19297 1
+ 19280 51
+ 51 19299
+ 19295 51
+ 51 19301
= 19302 246
= 19301 1
+ 51 19279
+ 1 19305
spec 6098 19279 6100
+ 19279 51
+ 1 19308
+ 19294 51
+ 5 19310
= 19311 8
= 19310 1
+ 51 19278
+ 1 19314
spec 6098 19278 6100
+ 19278 51
+ 1 19317
+ 19293 51
+ 5 19319
= 19320 8
= 19319 1
+ 51 19277
+ 1 19323
spec 6098 19277 6100
+ 19277 51
+ 1 19326
+ 19292 51
+ 5 19328
= 19329 8
= 19328 1
+ 51 19276
+ 6525 19332
+ 369 246
= 19334 8042
spec 8033 51 8034
spec 19335 19276 19336
+ 19276 51
+ 6525 19338
+ 19291 51
+ 369 19340
= 19341 1615
= 19340 1
+ 51 19275
+ 6525 19344
spec 19335 19275 19336
+ 19275 51
+ 6525 19347
+ 19290 51
+ 369 19349
= 19350 1615
= 19349 1
+ 51 19268
+ 6525 19353
spec 19335 19268 19336
+ 19268 51
+ 6525 19356
+ 370 51
+ 369 19358
= 19359 1615
+ 370 1
+ 1 370
= 19361 19362
spec 15 19268 2152
spec 19363 51 19364
refl 19357
law 19366
subst 19360 19356 19353 19365 19367
+ 19290 1
+ 369 19361
= 19369 19370
+ 1730 5
+ 19372 1
= 19373 8030
all 19374
spec 23 6525 2152
spec 19375 19268 19376
spec 19371 51 19377
subst 19352 19357 19354 19368 19378
subst 19352 19354 19344 19355 19379
refl 19348
law 19381
subst 19351 19347 19344 19380 19382
+ 19291 1
+ 369 19369
= 19384 19385
spec 19375 19275 19376
spec 19386 51 19387
subst 19343 19348 19345 19383 19388
subst 19343 19345 19332 19346 19389
refl 19339
law 19391
subst 19342 19338 19332 19390 19392
+ 19292 1
+ 369 19384
= 19394 19395
spec 19375 19276 19376
spec 19396 51 19397
subst 19331 19339 19333 19393 19398
subst 19331 19333 19323 19337 19399
refl 19327
law 19401
subst 19330 19326 19323 19400 19402
+ 19293 1
+ 5 19394
= 19404 19405
spec 22 19277 6155
spec 19406 51 19407
subst 19322 19327 19324 19403 19408
subst 19322 19324 19314 19325 19409
refl 19318
law 19411
subst 19321 19317 19314 19410 19412
+ 19294 1
+ 5 19404
= 19414 19415
spec 22 19278 6155
spec 19416 51 19417
subst 19313 19318 19315 19413 19418
subst 19313 19315 19305 19316 19419
refl 19309
law 19421
subst 19312 19308 19305 19420 19422
+ 19295 1
+ 5 19414
= 19424 19425
spec 22 19279 6155
spec 19426 51 19427
subst 19304 19309 19306 19423 19428
subst 19304 19306 19281 19307 19429
refl 19300
law 19431
subst 19303 19299 19281 19430 19432
+ 19296 1
+ 51 19424
= 19434 19435
spec 2507 19280 2508
spec 19436 51 19437
subst 19298 19300 19282 19433 19438
s 19281
= 1 19297
+ 19281 0
s 19442
+ 19296 0
s 19444
= 19445 208
add0 19281
law 19447
refl 19443
law 19449
subst 19446 19442 19281 19448 19450
addS 19281 0
law 19452
subst 19298 19443 19440 19451 19453
refl 19289
law 19455
subst 19441 19289 19440 19454 19456
= 19286 208
= 19285 1
* 246 7932
+ 5 369
+ 5 19461
+ 51 19462
* 2312 19463
= 19464 1
+ 1 19276
+ 7932 19466
+ 5 19291
+ 19463 19468
= 19469 1
+ 7931 19466
+ 51 19471
+ 19462 19468
+ 51 19473
= 19474 246
= 19473 1
+ 7930 19466
+ 1 19477
+ 19461 19468
+ 5 19479
= 19480 8
= 19479 1
+ 6525 19466
+ 1 19483
+ 369 19468
+ 5 19485
= 19486 8
spec 8029 19276 8035
refl 19484
law 19489
subst 19487 19483 19278 19488 19490
+ 19461 1
= 19492 8028
spec 22 6525 6155
spec 19493 19466 19494
subst 19482 19484 19279 19491 19495
refl 19478
law 19497
subst 19481 19477 19279 19496 19498
+ 19462 1
+ 5 19492
= 19500 19501
spec 22 7930 6155
spec 19502 19466 19503
subst 19476 19478 19280 19499 19504
refl 19472
law 19506
subst 19475 19471 19280 19505 19507
+ 19463 1
+ 51 19500
= 19509 19510
spec 2507 7931 2508
spec 19511 19466 19512
subst 19470 19472 19281 19508 19513
* 51 7932
* 1 7932
+ 19515 19516
* 51 19463
* 5 19463
+ 19518 19519
= 19520 1
+ 7932 19516
+ 19463 19519
= 19523 19509
= 19519 1
* 1 7931
+ 52 19526
* 5 19462
+ 7949 19528
= 19529 1
+ 1 19526
+ 5 19528
= 19532 8
= 19528 1
* 1 7930
+ 6525 19535
* 5 19461
+ 369 19537
= 19538 1615
* 5 8
+ 369 59
= 19540 19541
spec 73 1 7960
spec 19542 6525 19543
refl 19536
law 19545
subst 19539 19535 19275 19544 19546
spec 19542 7930 19543
subst 19534 19536 19276 19547 19548
refl 19531
law 19550
subst 19533 19526 19276 19549 19551
+ 1 19528
= 19529 19553
refl 19527
law 19555
subst 19554 52 1 7953 19556
subst 19530 19531 19466 19552 19557
spec 7959 7931 7961
subst 19525 19527 19466 19558 19559
refl 19522
law 19561
subst 19524 19516 19466 19560 19562
+ 1 19519
= 19520 19564
= 19518 1
* 51 7931
+ 1595 19567
* 51 19462
+ 1595 19569
= 19570 1
+ 51 19567
+ 51 19569
= 19573 246
= 19569 1
* 51 7930
+ 55 19576
* 51 19461
+ 3067 19578
= 19579 1
+ 1 19576
+ 5 19578
= 19582 8
= 19578 1
* 51 6525
+ 55 19585
* 51 369
+ 3067 19587
= 19588 1
+ 1 19585
+ 5 19587
= 19591 8
spec 56 6525 2152
refl 19590
law 19594
subst 19592 19585 6525 19593 19595
+ 1 19587
= 19588 19597
refl 19586
law 19599
subst 19598 55 1 6192 19600
subst 19589 19590 7930 19596 19601
spec 3091 1 3092
spec 3090 6525 19603
subst 19584 19586 7930 19602 19604
refl 19581
law 19606
subst 19583 19576 7930 19605 19607
+ 1 19578
= 19579 19609
refl 19577
law 19611
subst 19610 55 1 6192 19612
subst 19580 19581 7931 19608 19613
spec 3090 7930 19603
subst 19575 19577 7931 19614 19615
refl 19572
law 19617
subst 19574 19567 7931 19616 19618
+ 1 19569
= 19570 19620
refl 19568
law 19622
subst 19621 1595 51 2520 19623
subst 19571 19572 7932 19619 19624
spec 3087 7931 3093
subst 19566 19568 7932 19625 19626
refl 19517
law 19628
subst 19565 19515 7932 19627 19629
subst 19521 19522 19467 19563 19630
spec 2535 7932 7987
subst 19465 19517 19467 19631 19632
subst 19465 19467 19281 19514 19633
* 246 7011
* 2312 1609
= 19636 2533
refl 19635
law 19638
subst 19637 7011 7932 8003 19639
* 1 1609
= 19285 19641
refl 19283
law 19643
subst 19642 208 246 6129 19644
subst 19459 19635 19460 19640 19645
subst 19459 19460 19281 19634 19646
refl 19284
law 19648
subst 19458 19283 19281 19647 19649
subst 19288 19440 19289 19457 19650
subst 19288 19289 19282 19439 19651
subst 19287 19284 19282 19652 19649
+ 51 7930
* 2502 19654
+ 51 2312
+ 51 19461
* 19656 19657
= 19658 1
+ 1 19466
+ 51 19660
+ 19654 19661
+ 5 19468
+ 51 19663
+ 19657 19664
= 19665 1
+ 7930 19661
+ 51 19667
+ 19461 19664
+ 51 19669
= 19670 246
= 19669 1
+ 6525 19661
+ 1 19673
+ 369 19664
+ 5 19675
= 19676 8
= 19675 1
+ 6525 19660
+ 51 19679
+ 369 19663
+ 51 19681
= 19682 246
= 19681 1
spec 8029 19466 8035
subst 19684 19484 19279 19491 19685
refl 19680
law 19687
subst 19683 19679 19279 19686 19688
spec 19335 19660 19336
subst 19678 19680 19305 19689 19690
refl 19674
law 19692
subst 19677 19673 19305 19691 19693
spec 19493 19661 19494
subst 19672 19674 19306 19694 19695
subst 19672 19306 19281 19307 19696
refl 19668
law 19698
subst 19671 19667 19281 19697 19699
+ 19657 1
+ 51 19492
= 19701 19702
spec 2507 7930 2508
spec 19703 19661 19704
subst 19666 19668 19282 19700 19705
* 51 19654
* 246 19654
+ 19707 19708
* 51 19657
* 2312 19657
+ 19710 19711
= 19712 1
+ 19654 19708
+ 19657 19711
= 19715 19701
= 19711 1
+ 1 19275
+ 19654 19718
+ 5 19290
+ 19657 19720
= 19721 1
+ 7930 19718
+ 51 19723
+ 19461 19720
+ 51 19725
= 19726 246
= 19725 1
+ 6525 19718
+ 1 19729
+ 369 19720
+ 5 19731
= 19732 8
spec 8029 19275 8035
refl 19730
law 19735
subst 19733 19729 19466 19734 19736
spec 19493 19718 19494
subst 19728 19730 19660 19737 19738
refl 19724
law 19740
subst 19727 19723 19660 19739 19741
spec 19703 19718 19704
subst 19722 19724 19661 19742 19743
* 1 19654
+ 19707 19745
* 5 19657
+ 19710 19747
= 19748 1
+ 19654 19745
+ 19657 19747
= 19751 19701
= 19747 1
+ 52 19535
+ 7949 19537
= 19755 1
+ 1 19535
+ 5 19537
= 19758 8
refl 19757
law 19760
subst 19759 19535 19275 19544 19761
+ 1 19537
= 19755 19763
refl 19754
law 19765
subst 19764 52 1 7953 19766
subst 19756 19757 19718 19762 19767
spec 7959 7930 7961
subst 19753 19754 19718 19768 19769
refl 19750
law 19771
subst 19752 19745 19718 19770 19772
+ 1 19747
= 19748 19774
= 19710 1
+ 1595 19576
+ 1595 19578
= 19778 1
+ 51 19576
+ 51 19578
= 19781 246
refl 19780
law 19783
subst 19782 19576 7930 19605 19784
= 19778 19609
refl 19777
law 19787
subst 19786 1595 51 2520 19788
subst 19779 19780 19654 19785 19789
spec 3087 7930 3093
subst 19776 19777 19654 19790 19791
refl 19746
law 19793
subst 19775 19707 19654 19792 19794
subst 19749 19750 19719 19773 19795
spec 2535 19654 7987
subst 19717 19746 19719 19796 19797
subst 19717 19719 19661 19744 19798
refl 19714
law 19800
subst 19716 19708 19661 19799 19801
+ 1 19711
= 19712 19803
refl 19709
law 19805
subst 19804 19707 19654 19792 19806
subst 19713 19714 19662 19802 19807
* 19656 1
+ 55 2533
= 19809 19810
spec 2536 246 2537
spec 19811 19654 19812
subst 19659 19709 19662 19808 19813
subst 19659 19662 19282 19706 19814
* 208 1
s 19816
* 2502 19817
* 19656 19272
= 19819 19809
= 19272 1
+ 7930 51
+ 19461 51
= 19823 1
+ 1 8005
spec 6098 6525 6100
+ 1 8050
+ 5 8052
= 19828 8
refl 19827
law 19830
subst 19829 8050 8005 8051 19831
spec 19493 51 19494
subst 19824 19827 19825 19832 19833
subst 19824 19825 19654 19826 19834
s 7930
= 1 19823
+ 7930 0
s 19838
+ 19461 0
s 19840
= 19841 208
add0 7930
law 19843
refl 19839
law 19845
subst 19842 19838 7930 19844 19846
addS 7930 0
law 19848
subst 19824 19839 19836 19847 19849
refl 19822
law 19851
subst 19837 19822 19836 19850 19852
= 19272 208
= 19271 1
* 246 1
* 2312 5
= 19857 1
+ 55 6525
+ 3067 369
= 19860 7951
refl 19859
law 19862
subst 19861 55 1 6192 19863
spec 2535 1 7987
subst 19858 19859 7930 19864 19865
= 19271 64
refl 19816
law 19868
subst 19867 208 246 6129 19869
subst 19855 19856 7930 19866 19870
refl 19817
law 19872
subst 19854 19816 7930 19871 19873
subst 19821 19836 19822 19853 19874
subst 19821 19822 19654 19835 19875
refl 19818
law 19877
subst 19820 19817 19654 19876 19878
* 1 19272
= 19273 19880
s 208
= 7832 1
+ 246 51
+ 2312 51
= 19885 1
+ 51 2511
+ 51 2309
= 19888 246
refl 19887
law 19890
subst 19889 2511 246 6113 19891
spec 2506 51 6105
subst 19886 19887 2502 19892 19893
s 246
= 1 19885
+ 246 0
s 19897
+ 2312 0
s 19899
= 19900 208
add0 246
law 19902
refl 19898
law 19904
subst 19901 19897 246 19903 19905
addS 246 0
law 19907
subst 19886 19898 19895 19906 19908
refl 19884
law 19910
subst 19896 19884 19895 19909 19911
= 7832 208
refl 19882
law 19914
subst 19913 208 246 6129 19915
subst 19883 19895 19884 19912 19916
subst 19883 19884 2502 19894 19917
* 19882 19817
refl 19919
law 19920
subst 19881 19882 2502 19918 19921
subst 19274 19818 19655 19879 19922
subst 19274 19655 19282 19815 19923
subst 19274 19282 19284 19653 19924
subst 19270 208 5 12595 19925
mp 19264 19265 19926
intro 19927
mp 19261 2152 19928
intro 19929
gen 19930
mp 211 2170 19931
intro 19932
dne 19933
intro 19934
gen 19935
mp 377 19255 19936
intro 19937
spec 213 1 2152
mp 207 19939 10916
intro 19940
gen 19941
mp 368 19938 19942
intro 19943
imp 346 89
all 19945
= 14934 17
imp 19947 89
all 19948
imp 19949 89
imp 19950 89
imp 646 19951
imp 19952 89
imp 19953 89
all 19954
imp 19955 89
* 208 5
spec 330 19957 2152
spec 19956 17 19958
imp 654 89
all 19960
imp 19961 89
spec 19960 1 2152
imp 14941 654
* 411 1
+ 19965 5
= 19966 542
imp 19967 89
all 19968
imp 19969 89
imp 19970 89
imp 863 19971
imp 19972 89
imp 19973 872
all 19974
= 339 549
imp 19976 89
all 19977
imp 19978 89
imp 19979 89
imp 337 19980
imp 19981 89
= 549 348
imp 19983 89
all 19984
imp 19985 89
imp 19986 89
imp 337 19987
imp 19988 89
imp 19982 19989
all 19990
all 19991
spec 359 127 2152
spec 19992 17 19993
spec 19975 5 19994
spec 19964 1 19995
mp 346 19996 2152
mp 355 19963 19997
intro 19998
mp 19962 2152 19999
intro 20000
gen 20001
mp 19946 19959 20002
intro 20003
dne 20004
gen 20005
gen 20006
gen 20007
mp 366 19944 20008
intro 20009
mp 345 2152 15060
intro 20011
dne 20012
mp 337 2152 20013
mp 343 2152 2152
intro 20015
intro 20016
mp 345 2152 20017
intro 20018
dne 20019
spec 494 1 2152
= 1 15073
subst 20022 339 142 2152 15081
subst 4321 339 348 15082 20023
mp 349 20021 20024
intro 20025
mp 496 2152 20026
intro 20027
gen 20028
mp 342 20020 20029
intro 20030
dne 20031
mp 352 20014 20032
intro 20033
intro 20034
gen 20035
gen 20036
gen 20037
gen 20038
mp 360 20010 20039
intro 20040
= 319 183
imp 20042 89
all 20043
imp 20044 89
imp 20045 89
imp 317 20046
imp 20047 89
imp 20048 89
all 20049
imp 20050 89
imp 329 20051
all 20052
= 12596 0
imp 20054 89
all 20055
imp 20056 89
imp 20057 89
imp 5846 20058
imp 20059 89
imp 20060 89
all 20061
imp 20062 89
ind 329
+ 58 0
= 20065 0
imp 20066 89
all 20067
imp 20068 89
imp 20069 89
imp 250 20070
imp 20071 89
spec 20061 0 2152
mp 250 2152 18552
* 208 0
+ 20075 0
= 20076 0
spec 20067 0 2152
* 6 0
+ 20079 0
= 20080 1
mul0 208
law 20082
add0 20075
law 20084
subst 20081 20075 0 20083 20085
mp 20077 20078 20086
intro 20087
mp 20069 20074 20088
intro 20089
mp 20072 20073 20090
intro 20091
mp 20063 20064 20092
+ 601 5
= 20094 313
imp 20095 89
all 20096
imp 20097 89
imp 20098 89
imp 8851 20099
imp 20100 89
imp 20101 89
all 20102
imp 20103 89
mp 323 2152 2152
intro 20105
intro 20106
mp 325 2152 20107
intro 20108
dne 20109
+ 8962 5
= 20111 591
imp 20112 89
all 20113
imp 20114 89
imp 20115 89
imp 12622 20116
imp 20117 89
imp 20118 89
all 20119
imp 20120 89
= 6 313
imp 20122 89
= 7765 591
imp 20124 89
all 20125
imp 20126 89
+ 601 183
= 20128 313
imp 20129 89
all 20130
imp 20131 89
imp 20132 89
imp 20127 20133
imp 20134 89
spec 20119 6 2152
imp 2311 89
imp 20137 7862
imp 3251 20138
spec 225 6 2152
spec 20139 313 20140
mp 14327 20141 2152
mp 20123 20142 2152
mp 20127 2152 20143
+ 318 6
= 20145 183
spec 20130 1 2152
+ 598 183
= 20148 1
s 319
s 15103
= 20151 208
refl 20150
law 20153
subst 20152 319 17 2152 20154
addS 318 5
law 20156
subst 20149 20150 183 20155 20157
mp 20146 20147 20158
intro 20159
mp 20132 20144 20160
intro 20161
mp 20135 20136 20162
intro 20163
mp 20121 2152 20164
intro 20165
+ 601 0
= 20167 313
imp 20168 89
all 20169
imp 20170 89
imp 20171 89
imp 3779 20172
imp 20173 89
spec 20119 0 2152
spec 250 127 2152
mp 3779 2152 20176
* 313 208
+ 20178 0
= 20179 183
spec 20169 208 2152
+ 15523 0
= 20182 1
+ 318 313
= 15369 1
+ 64 1
+ 64 183
= 20186 20187
= 1 183
refl 6
law 20190
subst 20189 6 313 2152 20191
subst 1474 313 6 20192 6219
+ 58 6
refl 20194
law 20195
subst 20188 6 313 20193 20196
subst 20185 20145 183 20158 20197
mulS 313 1
law 20199
add0 20178
law 20201
subst 20183 20178 20184 20200 20202
subst 20183 20184 183 20198 20203
mp 20180 20181 20204
intro 20205
mp 20171 20177 20206
intro 20207
mp 20174 20175 20208
intro 20209
mp 20121 2152 20210
intro 20211
mp 20123 20166 20212
intro 20213
dne 20214
mp 20121 2152 20215
intro 20216
gen 20217
mp 322 20110 20218
intro 20219
dne 20220
intro 20221
mp 325 2152 15260
intro 20223
dne 20224
mp 317 20222 20225
mp 20104 2152 20226
intro 20227
gen 20228
mp 328 2152 20229
intro 20230
dne 20231
intro 20232
gen 20233
mp 20053 20093 20234
gen 20235
mp 331 20041 20236
intro 20237
imp 7867 298
imp 259 20239
all 20240
imp 20241 302
imp 20242 89
imp 20243 89
imp 259 20244
imp 20245 89
imp 20246 89
all 20247
imp 20248 89
imp 310 20249
all 20250
imp 998 298
imp 259 20252
all 20253
imp 20254 215
imp 20255 89
imp 20256 89
imp 259 20257
imp 20258 89
imp 20259 89
all 20260
imp 20261 89
ind 310
= 59 183
imp 20264 89
all 20265
imp 20266 89
imp 998 20267
imp 259 20268
all 20269
imp 117 89
imp 20270 20271
imp 20272 89
imp 20273 89
imp 250 20274
imp 20275 89
spec 20260 208 2152
= 246 0
imp 20278 89
all 20279
imp 20280 89
spec 196 0 2152
spec 2370 1 2371
spec 2369 0 20283
mp 259 20284 2152
mp 998 20285 2152
mp 20281 20282 20286
intro 20287
dne 20288
intro 20289
intro 20290
gen 20291
mp 20270 2152 20292
mp 117 20293 14916
intro 20294
mp 20273 20074 20295
intro 20296
mp 20276 20277 20297
intro 20298
mp 20262 20263 20299
imp 259 1494
all 20301
imp 20302 6837
imp 20303 89
imp 20304 89
imp 259 20305
imp 20306 89
imp 20307 89
all 20308
imp 20309 89
= 246 766
imp 20311 89
all 20312
imp 20313 89
= 59 1481
imp 20315 89
all 20316
imp 20317 89
imp 7867 20318
imp 259 20319
all 20320
= 128 766
imp 20322 89
all 20323
imp 20324 89
imp 20325 89
imp 20321 20326
imp 20327 89
imp 20328 89
imp 20314 20329
imp 20330 89
spec 20308 7997 2152
spec 266 1 2152
spec 265 6 20333
mp 259 20334 2152
spec 250 5 2152
mp 10935 20335 20336
mp 20314 2152 20337
imp 20189 89
spec 9204 183 9205
imp 259 1462
spec 20341 1 2152
mp 259 20342 2152
spec 281 17 2607
spec 224 183 2613
mp 7867 20345 2152
mp 20339 20346 2152
mp 317 20344 20347
mp 294 20343 20348
mp 298 20340 20349
mp 20318 2152 20350
intro 20351
= 64 766
spec 20316 5 2152
= 3198 1481
subst 770 1 183 2152 2241
* 1 313
= 318 20357
spec 66 183 2152
spec 20358 5 20359
subst 20355 183 1 20356 20360
mp 20353 20354 20361
intro 20362
mp 20318 2152 20363
intro 20364
mp 20339 20352 20365
intro 20366
dne 20367
intro 20368
intro 20369
gen 20370
mp 20321 2152 20371
= 8 766
imp 20373 89
all 20374
imp 20375 89
spec 8640 1 8641
spec 5213 7997 20377
mp 136 20378 2152
spec 289 1 2152
spec 288 6 20380
mp 10935 20381 20336
mp 20376 20379 20382
mp 20325 20372 20383
intro 20384
mp 20328 20338 20385
intro 20386
mp 20331 20332 20387
intro 20388
intro 20389
mp 136 2152 2152
intro 20391
intro 20392
mp 303 2152 20393
intro 20394
dne 20395
mp 136 20390 20396
intro 20397
mp 301 2152 2152
intro 20399
intro 20400
mp 303 2152 20401
intro 20402
dne 20403
mp 301 20398 20404
intro 20405
mp 304 2152 2152
intro 20407
intro 20408
mp 306 2152 20409
intro 20410
dne 20411
mp 304 20406 20412
intro 20413
mp 306 2152 14293
intro 20415
dne 20416
mp 259 20414 20417
intro 20418
mp 307 20419 2152
mp 20310 2152 20420
intro 20421
gen 20422
mp 309 2152 20423
intro 20424
dne 20425
intro 20426
gen 20427
mp 20251 20300 20428
gen 20429
mp 312 20238 20430
intro 20431
+ 8975 1
= 20433 69
imp 20434 89
all 20435
imp 20436 89
= 25 8975
imp 20438 89
all 20439
imp 20440 89
= 128 8977
imp 20442 89
all 20443
imp 20444 89
+ 8977 1
= 20446 5
imp 20447 89
all 20448
imp 20449 89
imp 20450 136
imp 20445 20451
spec 5214 7949 5215
spec 20452 59 20453
= 5 7949
spec 15624 7949 15625
= 1 8975
refl 7949
law 20458
subst 20457 7949 5 6715 20459
mp 20455 20456 20460
mp 20441 20454 20461
= 20446 163
imp 20463 89
all 20464
imp 20465 89
imp 259 20466
imp 5269 20467
= 162 1145
imp 20469 89
all 20470
imp 20471 89
imp 123 20472
imp 5273 20473
all 20474
spec 6831 5 6832
spec 20475 51 20476
spec 20468 1 20477
mp 6797 20478 6843
mp 259 20479 2152
mp 20437 20462 20480
intro 20481
gen 20482
gen 20483
mp 290 20432 20484
intro 20485
+ 2294 1
= 20487 2309
imp 20488 89
all 20489
imp 20490 89
= 5637 18
imp 20492 89
all 20493
imp 20494 89
imp 20495 5211
all 20496
spec 181 5 2152
spec 20497 1 20498
spec 179 51 20499
= 184 2309
imp 20501 89
all 20502
imp 20503 89
= 20487 183
imp 20505 89
all 20506
imp 20507 89
+ 7637 1
= 20509 313
imp 20510 89
all 20511
imp 20512 89
= 20509 5
imp 20514 89
all 20515
imp 20516 89
imp 3251 20517
imp 20513 20518
+ 7639 1
= 20520 17
imp 20521 89
all 20522
imp 20523 89
= 20520 5
imp 20525 89
all 20526
imp 20527 89
imp 123 20528
imp 20524 20529
all 20530
spec 140 2309 2152
spec 20531 6 20532
spec 20519 2511 20533
= 2309 6
imp 2320 20517
spec 125 2309 2152
spec 20536 6 20537
subst 20189 6 2312 2335 20191
subst 2320 2312 6 20539 2316
mp 20535 20538 20540
mp 20508 20534 20541
= 7 2309
imp 20543 89
all 20544
imp 20545 89
spec 6636 2511 6637
mp 188 20547 2152
= 208 2511
spec 7309 2511 7310
subst 6114 2511 246 6113 6127
subst 6111 246 2511 20551 6129
mp 20549 20550 20552
mp 20546 20548 20553
mp 20504 20542 20554
mp 20491 20500 20555
intro 20556
gen 20557
gen 20558
mp 283 20486 20559
intro 20560
= 1147 378
imp 20562 89
all 20563
imp 20564 89
* 127 64
= 20566 69
spec 20563 64 2152
* 142 6686
= 20569 1
* 268 5
* 1145 17
= 20572 3198
refl 20571
law 20574
subst 20573 268 17 2152 20575
= 1 20572
spec 9807 5 9808
subst 20577 20571 20566 20578 20575
subst 20570 20571 69 20576 20579
mp 20567 20568 20580
intro 20581
mp 20565 2152 20582
intro 20583
gen 20584
mp 271 2152 20585
intro 20586
dne 20587
intro 20588
gen 20589
gen 20590
gen 20591
mp 280 20561 20592
intro 20593
+ 1595 1
= 20595 69
imp 20596 89
all 20597
imp 20598 89
= 20595 5
imp 20600 89
all 20601
imp 20602 89
imp 20603 259
imp 1599 20604
spec 2370 1595 2371
spec 20605 59 20606
= 51 1595
imp 2176 259
spec 125 51 2152
spec 20609 1595 20610
mp 20608 20611 8110
mp 1599 20607 20612
= 20595 163
imp 20614 89
all 20615
imp 20616 89
imp 259 20617
imp 523 20618
= 15813 1145
imp 20620 89
all 20621
imp 20622 89
imp 123 20623
imp 389 20624
all 20625
spec 15828 5 15829
spec 20626 51 20627
spec 20619 1 20628
mp 255 20629 2152
mp 259 20630 2152
mp 20599 20613 20631
intro 20632
intro 20633
gen 20634
gen 20635
mp 267 20594 20636
intro 20637
gen 10941
mp 251 20638 20639
intro 20640
= 236 235
= 235 9658
imp 20643 10003
imp 6801 20644
= 9658 236
imp 20646 1252
imp 5211 20647
all 20648
spec 241 5 2152
spec 20649 17 20650
spec 20645 1 20651
mp 405 20652 6841
* 127 6
= 1 20654
refl 235
law 20656
subst 20655 235 236 2152 20657
mp 20642 20653 20658
subst 980 5 17 20659 2232
mp 37 2152 20660
intro 20661
= 9658 235
imp 20663 4271
imp 147 20664
* 142 208
= 20666 236
imp 20667 4347
imp 8637 20668
all 20669
spec 241 17 2152
spec 20670 5 20671
spec 20665 1 20672
mp 132 20673 2152
mp 237 20674 2152
mp 37 2152 20675
intro 20676
mp 6836 20662 20677
intro 20678
dne 20679
intro 20680
gen 20681
gen 20682
gen 20683
mp 245 20641 20684
intro 20685
= 7997 0
= 142 143
= 1 5532
refl 4961
law 20690
subst 20689 4961 127 4963 20691
subst 20688 0 1 5404 20692
subst 4300 128 17 2152 20693
intro 20694
= 20186 0
= 16838 0
imp 20697 206
spec 233 64 2152
spec 20698 1 20699
+ 6686 5
= 20701 1
mulS 1 5
law 20703
refl 7997
law 20705
subst 767 7997 20186 20704 20706
subst 20702 7997 0 2152 20707
mp 20696 20700 20708
mp 206 20695 20709
intro 20710
+ 20654 7997
+ 20654 0
= 20712 20713
+ 1 766
= 20715 4241
= 766 0
imp 20716 20717
+ 1 1481
= 20719 13
= 1481 5
imp 20720 20721
all 20722
spec 46 7997 2152
spec 20723 0 20724
spec 20718 20654 20725
* 142 183
+ 20727 766
= 20728 1
* 128 6
* 5279 183
= 20731 1
* 17 6
* 127 183
= 20734 1
+ 20727 0
= 1 20736
add0 20654
law 20738
refl 20713
law 20740
subst 20737 20713 20654 20739 20741
= 1 20727
refl 20654
law 20744
subst 20743 20654 20733 2152 20745
subst 20735 20654 20713 20742 20746
= 20731 3114
refl 20730
law 20749
subst 20748 128 17 2152 20750
subst 20732 20733 20713 20747 20751
+ 7459 127
+ 64 20753
+ 1 20754
= 1 20731
* 5069 2312
* 5036 3029
= 20758 1
+ 1 64
+ 20760 20753
+ 18798 1
+ 5 16838
= 20762 20763
spec 22 64 6155
spec 20764 20753 20765
* 1 2312
* 127 2312
+ 20767 20768
* 5 3029
* 142 3029
+ 20770 20771
= 20772 1
+ 20760 20768
+ 18798 20771
= 20775 20762
= 20771 1
+ 127 7459
spec 5629 7459 5630
+ 8977 163
+ 9248 161
= 20781 1
+ 127 163
+ 142 161
= 20784 143
refl 20783
law 20786
subst 20785 163 7459 7473 20787
= 20781 7624
spec 53 127 2152
refl 20780
law 20791
subst 20789 8977 127 20790 20792
subst 20782 20783 20778 20788 20793
* 142 246
+ 9248 1147
= 20795 20796
spec 18865 51 18866
spec 20797 5 20798
subst 20777 20780 20778 20794 20799
subst 20777 20778 20753 20779 20800
refl 20774
law 20802
subst 20776 20768 20753 20801 20803
+ 1 20771
= 20772 20805
= 20770 1
+ 52 64
+ 7949 6686
+ 1 6686
= 20809 20810
refl 20808
law 20812
subst 20811 52 1 7953 20813
spec 7959 5 7961
subst 20807 20808 20760 20814 20815
refl 20769
law 20817
subst 20806 20767 20760 20816 20818
subst 20773 20774 20761 20804 20819
* 5036 1
+ 59 1147
= 20821 20822
spec 79 127 16301
spec 20823 2312 20824
subst 20759 20769 20761 20820 20825
subst 20759 20761 20755 20766 20826
* 5069 6
* 5036 183
= 20829 20821
refl 20828
law 20831
subst 20830 6 2312 2335 20832
spec 5629 1 5630
subst 20748 128 5069 20834 20750
subst 20732 20828 20757 20833 20835
subst 20732 20757 20755 20827 20836
subst 20756 20730 20755 20837 20750
+ 20753 20760
+ 1373 142
+ 20840 18798
= 20841 1
+ 64 127
+ 1 20843
+ 7459 20844
+ 6686 142
+ 5 20846
+ 1373 20847
= 20848 1
+ 7459 20843
+ 1 20850
+ 1373 20846
+ 5 20852
= 20853 8
+ 1373 16838
+ 6686 7464
= 20855 20856
spec 18982 64 18983
spec 20857 127 20858
refl 20851
law 20860
subst 20854 20850 20754 20859 20861
spec 18982 1 18983
spec 18047 20843 20863
subst 20849 20851 20755 20862 20864
+ 127 20760
+ 7459 20866
+ 142 18798
+ 1373 20868
= 20869 7464
= 20868 1
+ 127 64
+ 1 20872
+ 142 6686
+ 5 20874
= 20875 8
spec 5629 64 5630
refl 20873
law 20878
subst 20876 20872 20843 20877 20879
spec 5618 64 16617
subst 20871 20873 20844 20880 20881
refl 20867
law 20883
subst 20870 20866 20844 20882 20884
+ 20840 1
+ 1373 143
= 20886 20887
+ 9359 5
+ 20889 1
= 20890 18978
all 20891
spec 23 7459 2152
spec 20892 127 20893
spec 20888 20760 20894
subst 20842 20867 20845 20885 20895
subst 20842 20845 20755 20865 20896
+ 20753 7997
+ 20840 766
= 20899 20886
= 766 1
= 766 59
subst 20902 6 2312 2335 20706
subst 20901 20767 20760 20816 20903
refl 20898
law 20905
subst 20900 7997 20760 20904 20906
= 20728 20715
= 20727 1
= 20727 1147
subst 20910 6 2312 2335 20745
subst 20909 20768 20753 20801 20911
refl 20712
law 20913
subst 20908 20654 20753 20912 20914
subst 20729 20898 20839 20907 20915
subst 20729 20839 20755 20897 20916
subst 20729 20755 20730 20838 20917
subst 20729 20730 20713 20752 20918
mp 20714 20726 20919
mp 20687 20711 20920
mp 4271 2152 20921
intro 20922
gen 20923
mp 131 2152 20924
intro 20925
dne 20926
intro 20927
intro 20928
gen 20929
gen 20930
gen 20931
mp 242 20686 20932
intro 20933
+ 5 208
= 20935 0
= 208 0
imp 20936 20937
imp 232 20938
all 20939
= 4241 0
imp 20941 4177
ind 232
mp 20942 20943 4228
= 9 0
nz 8
law 20946
s 18
= 20948 1
+ 17 6
= 1 20950
addS 5 1
law 20952
refl 20935
law 20954
subst 20951 20935 9 20953 20955
subst 20949 20935 0 2152 20956
mp 20945 20947 20957
intro 20958
dne 20959
intro 20960
intro 20961
gen 20962
mp 20940 20944 20963
gen 20964
mp 234 20934 20965
intro 20966
spec 5063 1 5064
spec 5121 5 20968
spec 14657 1 14658
mp 123 20970 2152
mp 202 20971 2152
mp 201 20969 20972
mp 219 20973 2152
mp 5146 5147 20974
intro 20975
dne 20976
intro 20977
intro 20978
gen 20979
gen 20980
mp 230 20967 20981
intro 20982
mp 207 19939 2152
spec 1671 1 2152
+ 591 5
= 20986 1
= 1 148
refl 150
law 20989
subst 20988 150 17 2152 20990
subst 1026 17 150 20991 2408
= 20986 143
+ 51 5069
+ 127 208
+ 142 6
= 1 20996
= 20996 1
+ 127 246
+ 142 2312
= 21000 1
+ 51 128
+ 51 5279
= 21003 246
refl 21002
law 21005
subst 21004 128 5069 20834 21006
+ 142 246
+ 51 143
= 21008 21009
spec 16609 51 16610
spec 21010 1 21011
subst 21001 21002 20994 21007 21012
= 20996 143
refl 20995
law 21015
subst 21014 208 246 6129 21016
subst 20998 20999 20994 21013 21017
subst 20997 20995 20994 21018 21016
+ 7610 1
+ 7612 5
= 21021 1
+ 7612 1
= 21023 21009
spec 2507 127 2508
spec 21024 1 21025
subst 21022 21002 20994 21007 21026
= 20986 13
refl 695
law 21029
subst 21028 313 7610 7654 21030
subst 20987 21020 20994 21027 21031
subst 20987 20994 20995 21019 21032
subst 20993 208 5 12595 21033
subst 20987 150 17 20992 21034
mp 2171 20985 21035
intro 21036
mp 1673 2152 21037
intro 21038
gen 21039
mp 211 20984 21040
intro 21041
dne 21042
mp 2174 2152 21043
intro 21044
= 127 128
subst 21046 0 1 5404 5410
subst 2310 25 5 2152 21047
mp 37 2152 21048
intro 21049
dne 21050
mp 2174 2152 21051
intro 21052
mp 207 21045 21053
intro 21054
dne 21055
mp 2174 2152 21056
intro 21057
gen 21058
mp 122 2152 21059
intro 21060
dne 21061
intro 21062
intro 21063
gen 21064
gen 21065
mp 226 20983 21066
intro 21067
= 8 183
imp 21069 89
all 21070
imp 21071 89
imp 1603 21072
all 21073
imp 221 21074
all 21075
imp 112 89
imp 21077 998
all 21078
ind 221
mp 112 2152 5823
intro 21081
dne 21082
intro 21083
gen 21084
mp 21079 21080 21085
spec 190 1 2152
spec 189 17 21087
spec 6838 1 2152
imp 665 6052
spec 190 17 2152
spec 21090 1 21091
mp 136 21092 2152
subst 2280 208 5 12595 21093
mp 2174 2152 21094
intro 21095
mp 302 21089 21096
mp 294 21088 21097
subst 1492 208 5 12595 21098
mp 9898 2152 21099
intro 21100
gen 21101
mp 211 20984 21102
intro 21103
dne 21104
mp 21072 2152 21105
intro 21106
spec 112 6 2152
subst 7867 0 1 5404 21108
mp 21072 2152 21109
intro 21110
mp 207 21107 21111
intro 21112
dne 21113
intro 21114
gen 21115
intro 21116
gen 21117
mp 21076 21086 21118
mp 222 21068 21119
intro 21120
imp 20937 89
= 6 208
imp 21123 89
all 21124
imp 21125 89
imp 21122 21126
imp 213 21127
all 21128
imp 4177 89
= 0 208
imp 21131 89
all 21132
imp 21133 89
imp 21130 21134
ind 213
mp 4177 2152 4227
intro 21137
dne 21138
intro 21139
mp 21135 21136 21140
= 208 208
spec 21124 1 2152
refl 208
law 21144
mp 21142 21143 21145
intro 21146
intro 21147
intro 21148
gen 21149
mp 21129 21141 21150
mp 214 21121 21151
intro 21152
mp 201 20969 2152
spec 124 5 8875
mp 770 21155 4932
mp 219 21154 21156
mp 5146 5147 21157
intro 21158
intro 21159
gen 21160
gen 21161
mp 205 21153 21162
intro 21163
nz 1
law 21165
= 20935 2321
= 6133 4241
= 6 0
imp 21168 21169
+ 1 183
= 21171 13
= 183 5
imp 21172 21173
all 21174
spec 46 208 2152
spec 21175 0 21176
spec 21170 5 21177
= 20950 1
subst 18563 5 2321 5503 2152
+ 17 2312
= 21181 1
spec 3042 1 3048
subst 21182 2505 18560 18570 21183
= 20950 25
subst 21185 208 246 6129 20955
subst 21179 6097 18560 21184 21186
subst 21179 18560 7 18578 21187
subst 21179 7 2321 21180 21188
mp 21167 21178 21189
mp 20937 21166 21190
mp 89 2152 21191
intro 21192
gen 21193
mp 194 2152 21194
intro 21195
dne 21196
intro 21197
gen 21198
mp 197 21164 21199
intro 21200
spec 6632 1 2152
+ 313 5
= 21203 208
subst 980 5 25 5383 2232
= 21203 1
+ 51 42
s 25
s 150
= 1 21209
= 21209 1
+ 42 51
+ 1891 51
= 21213 1
+ 1 3029
spec 6098 17 6100
+ 1 2294
+ 5 7637
= 21218 8
refl 21217
law 21220
subst 21219 2294 3029 18926 21221
= 5148 3044
spec 22 17 6155
spec 21223 51 21224
subst 21214 21217 21215 21222 21225
subst 21214 21215 21207 21216 21226
s 42
= 1 21213
+ 42 0
s 21230
+ 1891 0
s 21232
= 21233 208
add0 42
law 21235
refl 21231
law 21237
subst 21234 21230 42 21236 21238
addS 42 0
law 21240
subst 21214 21231 21228 21239 21241
refl 21212
law 21243
subst 21229 21212 21228 21242 21244
= 21209 208
refl 21208
law 21247
subst 21246 25 42 5072 21248
subst 21211 21228 21212 21245 21249
subst 21211 21212 21207 21227 21250
subst 21210 21208 21207 21251 21248
+ 7610 5
= 21253 1
+ 51 150
= 21255 246
refl 3041
law 21257
subst 21256 25 42 5072 21258
= 21020 21002
spec 2507 17 2508
spec 21260 1 21261
subst 21254 3041 21207 21259 21262
= 21203 13
refl 184
law 21265
subst 21264 183 3029 18939 21266
subst 21206 3053 21207 21263 21267
subst 21206 21207 21208 21252 21268
subst 21204 25 5 21205 21269
mp 185 21202 21270
intro 21271
mp 6634 2152 21272
intro 21273
gen 21274
mp 122 2152 21275
intro 21276
dne 21277
intro 21278
gen 21279
gen 21280
mp 191 21201 21281
intro 21282
spec 145 1 2152
+ 128 5
= 21285 18
= 5637 128
= 5279 127
imp 21287 21288
= 5291 8
= 5290 5
imp 21290 21291
all 21292
spec 40 128 2152
spec 21293 17 21294
spec 21289 5 21295
+ 5279 17
= 21297 1
+ 1 1891
+ 148 5
= 1 21300
= 21300 1
+ 1843 5
= 21303 1
+ 5 5069
spec 32 127 16473
+ 17 5279
= 21307 25
refl 3044
law 21309
subst 21308 128 5069 20834 21310
+ 17 143
= 5157 21312
spec 3143 127 3144
spec 21313 1 21314
subst 21304 3044 21305 21311 21315
subst 21304 21305 21299 21306 21316
= 21300 13
refl 174
law 21319
subst 21318 150 1891 11970 21320
subst 21302 5148 21299 21317 21321
subst 21301 174 21299 21322 21320
+ 5069 5
+ 5036 17
= 21325 1
+ 1 150
+ 5 148
= 21328 8
refl 21327
law 21330
subst 21329 150 1891 11970 21331
+ 5036 1
= 21333 5617
spec 22 127 6155
spec 21334 5 21335
subst 21326 21327 21299 21332 21336
= 21297 42
refl 21285
law 21339
subst 21338 128 5069 20834 21340
subst 21298 21324 21299 21337 21341
subst 21298 21299 174 21323 21342
subst 21298 174 18 2152 21343
mp 21286 21296 21344
mp 129 21284 21345
intro 21346
mp 147 2152 21347
intro 21348
gen 21349
mp 177 2152 21350
intro 21351
dne 21352
intro 21353
gen 21354
gen 21355
gen 21356
mp 182 21283 21357
intro 21358
= 7551 161
imp 21360 89
all 21361
imp 21362 89
= 7563 7391
imp 21364 89
all 21365
imp 21366 89
+ 7459 1147
+ 7391 21368
= 21369 161
spec 21365 21368 2152
+ 1373 64
+ 7410 21372
= 21373 9025
= 1 5304
refl 505
law 21376
subst 21375 505 142 2152 21377
subst 2822 142 505 21378 10769
* 5304 5
+ 1373 21380
+ 7410 21381
* 5304 1
= 21382 21383
= 1 5279
refl 128
law 21386
subst 21385 128 17 2152 21387
subst 1026 17 128 21388 2408
= 21382 1
+ 7459 9359
+ 5601 21391
+ 64 21392
* 505 128
* 5304 5279
= 1 21395
= 21395 1
* 5043 5069
+ 17 542
* 21399 5036
= 21400 1
+ 64 7459
+ 5601 9359
+ 21402 21403
+ 6686 1373
+ 5607 9369
+ 21405 21406
= 21407 1
+ 7459 21403
+ 64 21409
+ 1373 21406
+ 6686 21411
= 21412 16838
+ 1373 5612
+ 5607 7464
= 21414 21415
spec 18982 5601 18983
spec 21416 9359 21417
refl 21410
law 21419
subst 21413 21409 21392 21418 21420
+ 21405 1
= 21422 20856
spec 16946 7459 16947
spec 21423 21403 21424
subst 21408 21410 21393 21421 21425
* 5 5069
* 394 5069
+ 21427 21428
* 17 5036
* 542 5036
+ 21430 21431
= 21432 1
+ 21402 21428
+ 21405 21431
= 21435 21422
= 21431 1
+ 1114 7391
+ 1970 7410
= 21439 1
+ 5601 7391
+ 5607 7410
= 21442 5612
spec 5647 127 5648
refl 21441
law 21445
subst 21443 7391 9359 21444 21446
+ 1 7410
= 21439 21448
refl 21438
law 21450
subst 21449 1114 5601 5649 21451
subst 21440 21441 21403 21447 21452
* 542 8
+ 1970 1972
= 21454 21455
spec 12407 1 12408
spec 21456 127 21457
subst 21437 21438 21403 21453 21458
refl 21434
law 21460
subst 21436 21428 21403 21459 21461
+ 1 21431
= 21432 21463
= 21430 1
+ 59 7459
+ 69 1373
= 21467 7465
refl 21466
law 21469
subst 21468 59 64 6691 21470
spec 16245 1 16246
spec 72 127 21472
subst 21465 21466 21402 21471 21473
refl 21429
law 21475
subst 21464 21427 21402 21474 21476
subst 21433 21434 21404 21462 21477
* 21399 1
+ 70 1972
= 21479 21480
* 150 1
+ 268 59
= 21482 21483
all 21484
spec 80 5 2152
spec 21485 394 21486
spec 21481 5069 21487
subst 21401 21429 21404 21478 21488
subst 21401 21404 21393 21426 21489
* 5043 128
* 21399 5279
= 21492 21479
refl 21491
law 21494
subst 21493 128 5069 20834 21495
* 1 5279
= 21395 21497
spec 11751 5 11752
refl 21394
law 21500
subst 21498 505 5043 21499 21501
subst 21397 21491 21398 21496 21502
subst 21397 21398 21393 21490 21503
subst 21396 21394 21393 21504 21501
+ 5601 7459
+ 64 21506
+ 9359 21507
+ 5607 1373
+ 6686 21509
+ 9369 21510
= 21511 1
+ 9359 21506
+ 64 21513
+ 9369 21509
+ 6686 21515
= 21516 16838
= 21515 1
+ 9359 7459
+ 5601 21519
+ 9369 1373
+ 5607 21521
= 21522 5612
+ 9369 1
+ 1 9369
= 21524 21525
spec 15 9359 2152
spec 21526 7459 21527
refl 21520
law 21529
subst 21523 21519 21391 21528 21530
+ 9369 5612
+ 5607 21524
= 21532 21533
+ 9468 8
+ 9468 1
+ 5 21536
= 21535 21537
all 21538
spec 34 9359 2152
spec 21539 5601 21540
spec 21534 7459 21541
subst 21518 21520 21392 21531 21542
refl 21514
law 21544
subst 21517 21513 21392 21543 21545
+ 9369 16838
+ 6686 21524
= 21547 21548
spec 21539 64 21540
spec 21549 21506 21550
subst 21512 21514 21393 21546 21551
* 505 1
+ 7459 21553
+ 9359 21554
+ 9369 21381
= 21556 21524
= 21381 1
+ 64 5601
+ 7459 21559
+ 6686 5607
+ 1373 21561
= 21562 1
+ 7459 5601
+ 64 21564
+ 1373 5607
+ 6686 21566
= 21567 16838
spec 7466 5601 7467
refl 21565
law 21570
subst 21568 21564 21506 21569 21571
spec 20857 5601 20858
subst 21563 21565 21507 21572 21573
= 21381 7464
= 21380 1
* 5043 1
* 21399 5
= 21578 1
+ 59 1114
+ 69 1970
= 21581 1
+ 64 1114
+ 6686 1970
= 21584 16838
refl 21583
law 21586
subst 21585 1114 5601 5649 21587
= 21581 12376
refl 21580
law 21590
subst 21589 59 64 6691 21591
subst 21582 21583 21559 21588 21592
spec 21481 1 21487
subst 21579 21580 21559 21593 21594
= 21380 64
refl 21553
law 21597
subst 21596 505 5043 21499 21598
subst 21576 21577 21559 21595 21599
refl 21554
law 21601
subst 21575 21553 21559 21600 21602
subst 21558 21560 21507 21574 21603
refl 21555
law 21605
subst 21557 21554 21507 21604 21606
+ 1 21381
= 21382 21608
+ 7391 21554
refl 21610
law 21611
subst 21609 7391 9359 21444 21612
subst 21390 21555 21508 21607 21613
subst 21390 21508 21393 21552 21614
subst 21390 21393 21394 21505 21615
subst 21384 128 17 21389 21616
subst 21374 505 142 21379 21617
mp 21370 21371 21618
intro 21619
mp 21367 2152 21620
intro 21621
gen 21622
mp 131 2152 21623
intro 21624
dne 21625
mp 21363 2152 21626
intro 21627
gen 21628
mp 146 2152 21629
intro 21630
dne 21631
intro 21632
intro 21633
gen 21634
gen 21635
gen 21636
gen 21637
mp 173 21359 21638
intro 21639
+ 394 127
+ 21641 1
= 21642 148
imp 21643 89
all 21644
imp 21645 89
+ 542 142
+ 21647 1
= 21648 21641
imp 21649 89
all 21650
imp 21651 89
+ 21641 8
= 21653 148
spec 21650 8 2152
+ 21647 18
= 21656 5069
= 21656 5305
= 21656 1
+ 5 5565
+ 1 21660
+ 505 128
+ 5304 5279
= 1 21663
= 21663 1
+ 5043 5069
+ 21399 5036
= 21667 1
+ 1 5565
+ 5 21669
spec 32 5565 16473
+ 394 5069
+ 5 21672
+ 542 5036
+ 17 21674
= 21675 25
= 21674 1
+ 1 21641
+ 5 21647
= 21679 8
spec 11751 127 11752
refl 21678
law 21682
subst 21680 21641 5565 21681 21683
+ 549 8
+ 5 11880
= 21685 21686
all 21687
spec 34 394 2152
spec 21688 1 21689
spec 11640 127 21690
subst 21677 21678 21669 21684 21691
refl 21673
law 21693
subst 21676 21672 21669 21692 21694
+ 21399 1
+ 17 5299
= 21696 21697
spec 3143 394 3144
spec 21698 5069 21699
subst 21668 21673 21670 21695 21700
subst 21668 21670 21661 21671 21701
+ 5043 128
+ 21399 5279
= 21704 21696
refl 21703
law 21706
subst 21705 128 5069 20834 21707
+ 1 5279
= 21663 21709
refl 21662
law 21711
subst 21710 505 5043 21499 21712
subst 21665 21703 21666 21708 21713
subst 21665 21666 21661 21702 21714
subst 21664 21662 21661 21715 21712
+ 5565 13
+ 5575 5119
= 21718 1
+ 1 5043
+ 127 21720
+ 5 21399
+ 142 21722
= 21723 1
+ 127 5043
+ 1 21725
+ 142 21399
+ 5 21727
= 21728 8
+ 142 25
= 21730 21312
spec 16609 5 16610
spec 21731 394 21732
refl 21726
law 21734
subst 21729 21725 21660 21733 21735
spec 5618 5043 16617
subst 21724 21726 21661 21736 21737
+ 394 13
+ 127 21739
+ 542 5119
+ 142 21741
= 21742 143
= 21741 1
+ 1 505
+ 5 5304
= 21746 8
refl 21745
law 21748
subst 21747 505 5043 21499 21749
spec 11640 5 21690
subst 21744 21745 21720 21750 21751
refl 21740
law 21753
subst 21743 21739 21720 21752 21754
+ 5575 1
+ 142 5299
= 21756 21757
= 12159 16606
all 21759
spec 23 127 2152
spec 21760 394 21761
spec 21758 13 21762
subst 21719 21740 21721 21755 21763
subst 21719 21721 21661 21738 21764
+ 5565 8
+ 5575 18
= 21767 21756
refl 21766
law 21769
subst 21768 8 13 12118 21770
+ 1 18
= 21656 21772
refl 21653
law 21774
subst 21773 21641 5565 21681 21775
subst 21659 21766 21717 21771 21776
subst 21659 21717 21661 21765 21777
subst 21659 21661 21662 21716 21778
subst 21658 128 17 21389 21779
subst 21657 505 142 21379 21780
mp 21654 21655 21781
intro 21782
mp 21652 2152 21783
intro 21784
gen 21785
mp 131 2152 21786
intro 21787
dne 21788
mp 21646 2152 21789
intro 21790
gen 21791
mp 146 2152 21792
intro 21793
dne 21794
intro 21795
intro 21796
gen 21797
gen 21798
gen 21799
gen 21800
mp 160 21640 21801
intro 21802
= 5616 17
spec 6820 8 2152
+ 394 18
= 21806 1
= 21806 13
= 1 5290
subst 21809 5279 127 2152 13936
refl 127
law 21811
subst 2794 127 5279 21810 21812
+ 1 5036
+ 5290 5
= 1 21815
= 21815 1
+ 5169 5
= 21818 1
+ 5 5628
spec 32 142 16473
+ 17 505
= 21822 25
spec 5687 1 5688
refl 5617
law 21825
subst 21823 143 5628 21824 21826
+ 17 5274
= 5170 21828
spec 3143 142 3144
spec 21829 1 21830
subst 21819 5617 21820 21827 21831
subst 21819 21820 21814 21821 21832
= 21815 13
spec 5687 5 5688
refl 5637
law 21836
subst 21834 5279 5036 21835 21837
subst 21817 21333 21814 21833 21838
subst 21816 5637 21814 21839 21837
+ 142 13
+ 394 5119
= 21842 1
+ 5 5290
= 21844 8
refl 21709
law 21846
subst 21845 5279 5036 21835 21847
spec 11641 1 11642
spec 16608 5 21849
subst 21843 21709 21814 21848 21850
= 21806 5274
refl 5616
law 21853
subst 21852 8 13 12118 21854
subst 21807 21841 21814 21851 21855
subst 21807 21814 5637 21840 21856
subst 21808 5279 127 21813 21857
subst 21807 128 17 21389 21858
mp 21804 21805 21859
intro 21860
mp 6822 2152 21861
intro 21862
gen 21863
mp 131 2152 21864
intro 21865
dne 21866
mp 5211 2152 21867
intro 21868
gen 21869
mp 131 2152 21870
intro 21871
dne 21872
intro 21873
intro 21874
gen 21875
gen 21876
gen 21877
mp 141 21803 21878
intro 21879
= 2321 1
spec 121 0 2152
= 2323 1
subst 21883 5 1 2152 2327
mp 21881 21882 21884
intro 21885
intro 21886
gen 21887
gen 21888
mp 126 21880 21889
intro 21890
= 2511 208
spec 115 51 2152
= 1 6
subst 21894 208 246 6129 21145
subst 6115 246 208 21895 6113
mp 21892 21893 21896
intro 21897
gen 21898
mp 118 21891 21899
intro 21900
spec 110 1 2152
mp 3 21902 10471
intro 21903
gen 21904
mp 113 21901 21905
intro 21906
= 4241 1
spec 105 0 2152
mp 21908 21909 6119
intro 21910
gen 21911
mp 108 21907 21912
intro 21913
* 1 0
= 21915 0
spec 100 0 2152
mul0 1
law 21918
mp 21916 21917 21919
intro 21920
gen 21921
mp 103 21914 21922
intro 21923
spec 95 1 2152
mp 56 21925 6192
intro 21926
gen 21927
mp 98 21924 21928
intro 21929
spec 90 51 2152
mp 53 21931 7953
intro 21932
gen 21933
mp 93 21930 21934
intro 21935
* 69 208
* 17 236
= 21937 21938
imp 84 21939
all 21940
* 59 0
* 5 21915
= 21942 21943
ind 84
* 69 0
= 21946 1
= 4235 70
= 1 4231
refl 21915
law 21950
subst 21949 21915 0 21919 21951
refl 4231
law 21953
subst 21948 0 21915 21952 21954
= 1 4235
subst 21956 4231 0 4244 21954
subst 2225 4231 21943 21955 21957
mul0 59
law 21959
subst 21947 0 21943 21958 21960
mp 21944 21945 21961
* 378 6
= 21963 1
+ 82 69
* 378 5
+ 21966 378
= 21967 1
+ 83 69
+ 19197 378
= 21970 1
+ 59 5
* 17 21972
+ 69 17
* 127 21974
= 21975 268
= 1 20733
mulS 5 1
law 21978
refl 236
law 21980
subst 21977 236 21972 21979 21981
refl 21973
law 21983
subst 21976 21972 236 21982 21984
= 1 21975
* 127 1011
+ 19197 268
= 21987 21988
spec 8992 59 8993
spec 21989 5 21990
subst 21986 21973 21969 21991 21984
subst 21971 21973 21938 21985 21992
= 21967 18376
refl 21965
law 21995
subst 21994 82 83 2152 21996
subst 21968 21969 21938 21993 21997
mulS 69 1
law 21999
subst 21964 21965 21938 21998 22000
intro 22001
gen 22002
mp 21941 21962 22003
gen 22004
gen 22005
mp 87 21936 22006
intro 22007
* 1864 5
= 22009 1
* 1 18
* 5 1864
= 22012 1
+ 3198 64
+ 7459 6686
= 22015 1
+ 70 64
+ 163 6686
= 22018 10253
spec 66 1 2152
spec 65 5 22020
refl 22017
law 22022
subst 22019 64 59 22021 22023
= 22015 20810
spec 65 17 22020
refl 22014
law 22027
subst 22025 3198 70 22026 22028
subst 22016 22017 77 22024 22029
* 5 128
+ 7459 59
= 22031 22032
spec 73 17 7960
spec 22033 5 22034
subst 22013 22014 77 22030 22035
* 1864 1
* 1 1864
= 22037 22038
spec 66 18 2152
spec 22039 1 22040
subst 22010 22011 77 22036 22041
gen 22042
gen 22043
gen 22044
mp 81 22008 22045
intro 22046
* 17 20935
+ 69 235
= 22048 22049
imp 72 22050
all 22051
* 5 4241
+ 59 4231
= 22053 22054
ind 72
* 17 2321
= 22057 1
= 69 1
+ 59 0
+ 69 0
= 22061 1011
refl 22060
law 22063
subst 22062 0 4231 21957 22064
= 1 22061
add0 59
law 22067
subst 22066 22060 59 22068 22064
subst 22059 22060 22054 22065 22069
= 22057 70
refl 22053
law 22072
subst 22071 4241 1 6119 22073
subst 22058 59 22054 22070 22074
mp 22055 22056 22075
* 127 20950
= 22077 1
* 17 9
* 127 20948
= 22080 1
+ 68 17
* 127 18
+ 22083 127
= 22084 1
+ 71 17
+ 378 163
+ 22087 127
= 22088 1
+ 70 17
+ 69 22090
+ 163 127
+ 378 22092
= 22093 1210
mulS 17 1
law 22095
subst 20655 235 22090 22096 20657
refl 22091
law 22098
subst 22094 22090 235 22097 22099
+ 22087 1
+ 378 10253
= 22101 22102
+ 10512 1
+ 1237 8
= 22104 22105
all 22106
spec 23 69 2152
spec 22107 70 22108
spec 22103 17 22109
subst 22089 22091 22049 22100 22110
= 22084 5069
refl 22082
law 22113
subst 22112 68 71 2152 22114
subst 22085 22086 22049 22111 22115
mulS 17 8
law 22117
subst 22081 22082 22049 22116 22118
= 22077 268
refl 22048
law 22121
subst 22120 20935 9 20953 22122
subst 22078 22079 22049 22119 22123
intro 22124
gen 22125
mp 22052 22076 22126
gen 22127
gen 22128
mp 75 22047 22129
intro 22130
= 236 19957
imp 65 22132
all 22133
= 21915 48
ind 65
= 4231 1
subst 12782 48 0 4954 12784
subst 22137 0 48 22138 21919
mp 22135 22136 22139
= 20733 1
= 21974 1
+ 64 5
* 6 17
= 1 22144
spec 62 1 2152
spec 61 5 22146
refl 19957
law 22148
subst 22145 19957 22143 22147 22149
= 21974 42
refl 21972
law 22152
subst 22151 59 64 2152 22153
subst 22142 22143 19957 22150 22154
subst 22141 21972 19957 22155 21979
intro 22156
gen 22157
mp 22134 22140 22158
gen 22159
mp 67 22131 22160
intro 22161
* 6 208
+ 236 208
= 22163 22164
imp 61 22165
all 22166
+ 21915 0
= 20075 22168
ind 61
= 20079 1
= 1 4232
add0 21915
law 22173
refl 22168
law 22175
subst 22172 22168 21915 22174 22176
subst 2225 21915 22168 22177 21952
subst 22171 0 22168 22178 20083
mp 22169 22170 22179
* 183 6
= 22181 1
+ 10663 183
= 22183 1
+ 60 6
+ 69 5
+ 22186 183
= 22187 1
+ 60 5
s 22189
+ 22186 17
s 22191
= 22192 1
+ 21972 1
s 22194
+ 21974 5
s 22196
= 22197 1
+ 21972 208
+ 21974 6
= 22200 6133
refl 22199
law 22202
subst 22201 21972 236 21982 22203
= 1 22200
addS 21972 1
law 22206
subst 22205 22199 22195 22207 22203
subst 22198 22199 22164 22204 22208
= 22192 208
+ 22186 1
+ 1011 5
= 22211 22212
+ 475 1
+ 1210 5
= 22214 22215
all 22216
spec 29 59 2152
spec 22217 1 22218
spec 22213 5 22219
refl 22190
law 22221
subst 22210 22189 22194 22220 22222
subst 22193 22195 22164 22209 22223
addS 60 5
law 22225
subst 22188 22190 22164 22224 22226
= 22183 21171
subst 22228 58 60 2152 20196
subst 22184 22185 22164 22227 22229
mulS 6 1
law 22231
subst 22182 20194 22164 22230 22232
intro 22233
gen 22234
mp 22167 22180 22235
gen 22236
mp 63 22162 22237
intro 22238
* 51 208
= 22240 208
imp 56 22241
all 22242
* 51 0
= 22244 0
ind 56
mul0 51
law 22247
mp 22245 22246 22248
* 51 6
= 22250 1
+ 55 51
+ 3067 51
= 22253 1
+ 55 0
s 22255
+ 3067 0
s 22257
= 22258 1
subst 7314 55 1 2152 7316
= 22258 208
add0 55
law 22262
refl 22256
law 22264
subst 22261 22255 55 22263 22265
subst 22259 7305 208 22260 22266
addS 55 0
law 22268
subst 22254 22256 208 22267 22269
mulS 51 1
law 22271
subst 22251 22252 208 22270 22272
intro 22273
gen 22274
mp 22243 22249 22275
mp 57 22239 22276
intro 22277
= 7949 1
+ 21915 1
+ 4231 5
= 22281 1
= 22281 13
refl 22280
law 22284
subst 22283 21915 0 21919 22285
subst 22282 2 1 10471 22286
mulS 1 0
law 22288
subst 22279 22280 1 22287 22289
gen 22290
mp 54 22278 22291
intro 22292
* 0 208
= 22294 0
imp 49 22295
all 22296
= 1589 0
ind 49
mp 22298 22299 8096
* 0 6
= 22301 1
+ 48 0
+ 1921 0
= 22304 1
add0 48
law 22306
subst 22305 48 0 2152 22307
mulS 0 1
law 22309
subst 22302 22303 0 22308 22310
intro 22311
gen 22312
mp 22297 22300 22313
mp 50 22293 22314
intro 22315
= 128 25
imp 22317 4271
= 143 8
imp 22319 4347
all 22320
spec 40 17 2152
spec 22321 5 22322
spec 22318 1 22323
= 1891 1
spec 14 5 6112
subst 22325 13 8 22326 2152
subst 5390 42 8 22327 5072
mp 36 22324 22328
intro 22329
gen 22330
gen 22331
gen 22332
mp 47 22316 22333
intro 22334
+ 17 208
= 22336 20935
imp 22337 37
imp 38 22338
all 22339
= 2321 4241
imp 22341 119
ind 38
subst 21883 4241 1 6119 2152
subst 1253 2321 1 22344 5503
intro 22345
mp 22342 22343 22346
= 21208 9
inj 25 8
law 22349
+ 127 6
= 22351 1
subst 22352 20935 9 20953 2152
= 1 22351
addS 17 1
law 22355
refl 22336
law 22357
subst 22354 22336 21208 22356 22358
subst 21211 22336 9 22353 22359
mp 22348 22350 22360
mp 36 2152 22361
intro 22362
intro 22363
gen 22364
mp 22340 22347 22365
gen 22366
gen 22367
mp 41 22335 22368
intro 22369
+ 127 18
= 22371 1
+ 1864 5
= 22373 1
+ 5119 1
= 1881 16865
spec 3143 17 3144
spec 22376 1 22377
= 22373 13
refl 19
law 22380
subst 22379 18 5119 5129 22381
subst 22374 22375 31 22378 22382
= 1 22373
+ 1864 1
= 22385 16864
spec 5639 5 5640
spec 22386 1 22387
subst 22384 19 20 22388 22381
subst 22372 19 31 22383 22389
gen 22390
gen 22391
gen 22392
mp 35 22370 22393
intro 22394
+ 17 13
+ 150 17
= 1 22397
spec 5639 1 5640
spec 3142 5 22399
refl 26
law 22401
subst 22398 26 22396 22400 22402
= 22371 128
refl 20
law 22405
subst 22404 8 13 12118 22406
subst 22372 22396 26 22403 22407
subst 22374 20 26 22408 22388
gen 22409
gen 22410
gen 22411
mp 30 22395 22412
intro 22413
+ 18 208
+ 17 20935
= 22415 22416
imp 21 22417
all 22418
+ 8 0
+ 5 4241
= 22420 22421
ind 21
+ 18 0
= 22424 1
= 18 25
= 1 2321
refl 4241
law 22428
subst 22427 4241 1 6119 22429
subst 22426 1 4241 22430 5505
add0 8
law 22432
subst 22425 8 22421 22431 22433
mp 22422 22423 22434
+ 1864 6
= 22436 1
s 19
s 22373
= 22439 1
s 20
s 22371
= 22442 1
+ 17 9
+ 127 20948
= 22445 128
refl 22444
law 22447
subst 22446 9 20935 20956 22448
= 1 22445
addS 17 8
law 22451
subst 22450 22444 22441 22452 22448
subst 22443 22444 22416 22449 22453
= 22439 208
refl 22438
law 22456
subst 22455 19 20 2152 22457
subst 22440 22441 22416 22454 22458
addS 18 1
law 22460
subst 22437 22438 22416 22459 22461
intro 22462
gen 22463
mp 22419 22435 22464
gen 22465
gen 22466
mp 24 22414 22467
intro 22468
= 20935 18555
imp 14 22470
all 22471
= 4241 2
ind 14
= 1 12149
refl 2
law 22476
subst 22475 2 1 10471 22477
subst 21881 1 2 22478 6119
mp 22473 22474 22479
s 13
= 1 18558
spec 11 1 2152
spec 10 5 22483
subst 22482 18555 22481 22484 18583
= 20948 208
refl 9
law 22487
subst 22486 8 13 2152 22488
subst 20949 22481 18555 22485 22489
subst 21179 9 18555 22490 20953
intro 22491
gen 22492
mp 22472 22480 22493
gen 22494
mp 16 22469 22495
intro 22496
+ 6 208
s 20935
= 22498 22499
imp 10 22500
all 22501
+ 208 0
= 22503 6116
ind 10
+ 6 0
= 22506 1
subst 21123 1 4241 22430 21145
add0 208
law 22509
subst 22507 208 6116 22508 22510
mp 22504 22505 22511
+ 183 6
= 22513 1
s 7
s 18561
= 22516 1
s 9
s 20948
= 22519 208
refl 22518
law 22521
subst 22520 9 20935 20956 22522
= 22516 208
refl 22515
law 22525
subst 22524 7 9 2152 22526
subst 22517 22518 22499 22523 22527
addS 6 1
law 22529
subst 22514 22515 22499 22528 22530
intro 22531
gen 22532
mp 22502 22512 22533
gen 22534
mp 12 22497 22535
intro 22536
+ 0 208
= 22538 208
imp 3 22539
all 22540
= 4238 0
ind 3
mp 22542 22543 4240
+ 0 6
= 22545 1
s 2
s 12149
= 22548 208
refl 22547
law 22550
subst 22549 2 1 2152 22551
addS 0 1
law 22553
subst 22546 22547 208 22552 22554
intro 22555
gen 22556
mp 22541 22544 22557
mp 4 22537 22558"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = (Nat.succ n4)) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4))))) → False)) → False) → (n6 = (n5 * (Nat.succ n4)))) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = (Nat.succ n4)) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4))))) → False)) → False) → False) → (n6 = n5)) → False)) → False))))))) → ((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((n4 + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n8)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ n6)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = (Nat.succ n6)) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = (Nat.succ n6))))) → False)) → False) → (n8 = (n7 * (Nat.succ n6)))) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ n6)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = (Nat.succ n6)) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = (Nat.succ n6))))) → False)) → False) → False) → (n8 = n7)) → False)) → False))))))) → ((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4)))) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (Nat.succ n5)) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5))))) → False)) → False) → (n7 = (n6 * (Nat.succ n5)))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (Nat.succ n5)) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5))))) → False)) → False) → False) → (n7 = n6)) → False)) → False))))))) → (((((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False)) → ((((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((∀ n3 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False) → ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ n0)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (Nat.succ n0)) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = (Nat.succ n0))))) → False)) → False) → (n2 = (n1 * (Nat.succ n0)))) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ n0)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (Nat.succ n0)) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = (Nat.succ n0))))) → False)) → False) → False) → (n2 = n1)) → False)) → False) → (n2 = n1))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False)) → ((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False)) → False)) → False))) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = (Nat.succ n4))) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4)))))) → (n6 = (n5 * (Nat.succ n4)))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = (Nat.succ n4))) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4)))))) → False) → (n6 = n5))))))))) → (∃ n4 : Nat, (((Nat.succ 0) + n4) = n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∃ n6 : Nat, ((n4 + n6) = n2)) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n8)))) → ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ n6))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = (Nat.succ n6))) → (((n9 = (Nat.succ 0)) → False) → (n9 = (Nat.succ n6)))))) → (n8 = (n7 * (Nat.succ n6)))) ∧ ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ n6))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = (Nat.succ n6))) → (((n9 = (Nat.succ 0)) → False) → (n9 = (Nat.succ n6)))))) → False) → (n8 = n7))))))))) → (∃ n6 : Nat, ((n5 * n6) = n3)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n4)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4))))) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (Nat.succ n5))) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5)))))) → (n7 = (n6 * (Nat.succ n5)))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (Nat.succ n5))) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5)))))) → False) → (n7 = n6))))))))) → (((∃ n5 : Nat, ((n4 * n5) = n3)) → (∃ n5 : Nat, ((n4 + n5) = n2))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n2)) → (∃ n5 : Nat, ((n4 * n5) = n3))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))) → (((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ n0))) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (Nat.succ n0))) → (((n3 = (Nat.succ 0)) → False) → (n3 = (Nat.succ n0)))))) → (n2 = (n1 * (Nat.succ n0)))) ∧ ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ n0))) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (Nat.succ n0))) → (((n3 = (Nat.succ 0)) → False) → (n3 = (Nat.succ n0)))))) → False) → (n2 = n1))) → (n2 = n1))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → (((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, ((n2 + n3) = n0))) ∧ ((∃ n3 : Nat, ((n2 + n3) = n0)) → (∃ n3 : Nat, ((n2 * n3) = n1)))))) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)))))))))))) :=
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
