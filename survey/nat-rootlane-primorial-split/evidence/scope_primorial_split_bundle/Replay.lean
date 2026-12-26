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
* 83 40
s 84
= 32 85
imp 86 10
all 87
imp 88 10
v n9
* 2 85
+ 91 6
= 90 92
imp 93 10
all 94
imp 95 10
imp 96 10
imp 89 97
imp 98 10
s 83
+ 100 2
* 83 26
s 102
= 101 103
imp 104 10
all 105
imp 106 10
* 2 103
+ 108 83
= 33 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 107 114
imp 115 10
+ 5 2
v n5
s 118
* 119 40
s 120
= 117 121
imp 122 10
all 123
imp 124 10
* 2 121
+ 126 4
= 90 127
imp 128 10
all 129
imp 130 10
imp 131 10
imp 125 132
imp 133 10
* 119 26
s 135
= 3 136
imp 137 10
all 138
imp 139 10
* 2 136
+ 141 0
= 33 142
imp 143 10
all 144
imp 145 10
imp 146 10
imp 140 147
imp 148 10
= 3 40
imp 150 10
all 151
imp 152 10
v n11
* 1 154
s 155
= 25 156
imp 157 10
all 158
imp 159 10
v n12
* 2 156
+ 162 14
= 161 163
imp 164 10
all 165
imp 166 10
imp 167 10
imp 160 168
imp 169 10
s 1
* 171 154
s 172
= 32 173
imp 174 10
all 175
imp 176 10
* 2 173
+ 178 6
= 161 179
imp 180 10
all 181
imp 182 10
imp 183 10
imp 177 184
imp 185 10
+ 118 0
s 187
= 101 188
imp 189 10
all 190
imp 191 10
* 6 2
+ 26 4
s 194
= 193 195
imp 196 10
all 197
imp 198 10
= 2 83
imp 200 10
= 2 188
imp 201 202
imp 199 203
all 204
imp 205 10
imp 192 206
imp 207 10
+ 4 14
s 209
* 6 210
= 2 211
imp 208 212
imp 208 10
= 2 6
imp 214 215
imp 216 10
imp 213 217
imp 218 10
imp 186 219
imp 170 220
imp 153 221
all 222
all 223
all 224
* 1 90
s 226
= 25 227
imp 228 10
all 229
imp 230 10
v n10
* 2 227
+ 233 14
= 232 234
imp 235 10
all 236
imp 237 10
imp 238 10
imp 231 239
imp 240 10
* 171 90
s 242
= 32 243
imp 244 10
all 245
imp 246 10
* 2 243
+ 248 6
= 232 249
imp 250 10
all 251
imp 252 10
imp 253 10
imp 247 254
imp 255 10
imp 256 219
imp 241 257
imp 153 258
all 259
all 260
all 261
* 2 14
= 0 263
imp 262 264
imp 225 265
imp 149 266
imp 134 267
imp 116 268
imp 99 269
all 270
all 271
all 272
all 273
all 274
all 275
all 276
all 277
all 278
imp 279 10
imp 81 280
imp 281 10"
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
* 51 690
s 717
= 7 718
imp 719 89
all 720
imp 721 89
v n9
* 1 718
+ 724 5
= 723 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 722 730
imp 731 89
s 51
+ 733 1
* 51 512
s 735
= 734 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 51
= 519 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 740 747
imp 748 89
* 563 690
s 750
= 562 751
imp 752 89
all 753
imp 754 89
* 1 751
+ 756 127
= 723 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 755 762
imp 763 89
* 563 512
s 765
= 665 766
imp 767 89
all 768
imp 769 89
* 1 766
+ 771 112
= 519 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 770 777
imp 778 89
= 665 690
imp 780 89
all 781
imp 782 89
v n11
* 283 784
s 785
= 169 786
imp 787 89
all 788
imp 789 89
v n12
* 1 786
+ 792 17
= 791 793
imp 794 89
all 795
imp 796 89
imp 797 89
imp 790 798
imp 799 89
s 283
* 801 784
s 802
= 7 803
imp 804 89
all 805
imp 806 89
* 1 803
+ 808 5
= 791 809
imp 810 89
all 811
imp 812 89
imp 813 89
imp 807 814
imp 815 89
+ 364 112
s 817
= 734 818
imp 819 89
all 820
imp 821 89
+ 512 127
s 823
= 59 824
imp 825 89
all 826
imp 827 89
= 1 51
imp 829 89
= 1 818
imp 830 831
imp 828 832
all 833
imp 834 89
imp 822 835
imp 836 89
s 133
* 5 838
= 1 839
imp 837 840
imp 837 89
= 1 5
imp 842 843
imp 844 89
imp 841 845
imp 846 89
imp 816 847
imp 800 848
imp 783 849
all 850
all 851
all 852
* 283 723
s 854
= 169 855
imp 856 89
all 857
imp 858 89
v n10
* 1 855
+ 861 17
= 860 862
imp 863 89
all 864
imp 865 89
imp 866 89
imp 859 867
imp 868 89
* 801 723
s 870
= 7 871
imp 872 89
all 873
imp 874 89
* 1 871
+ 876 5
= 860 877
imp 878 89
all 879
imp 880 89
imp 881 89
imp 875 882
imp 883 89
imp 884 847
imp 869 885
imp 783 886
all 887
all 888
all 889
* 1 17
= 112 891
imp 890 892
imp 853 893
imp 779 894
imp 764 895
imp 749 896
imp 732 897
all 898
all 899
all 900
all 901
all 902
all 903
all 904
all 905
all 906
hyp
mp 716 908 908
mp 907 909 908
intro 910
intro 911
+ 364 1
= 913 364
imp 914 89
all 915
imp 916 89
+ 512 1
= 918 512
imp 919 89
all 920
imp 921 89
+ 563 1
s 512
* 924 723
s 925
= 923 926
imp 927 89
all 928
imp 929 89
* 1 926
+ 931 364
= 860 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 930 937
imp 938 89
* 924 519
s 940
= 7 941
imp 942 89
all 943
imp 944 89
* 1 941
+ 946 5
= 690 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 945 952
imp 953 89
= 127 59
imp 954 955
imp 939 956
imp 922 957
+ 519 1
= 959 519
imp 960 89
all 961
imp 962 89
s 519
* 964 860
s 965
= 169 966
imp 967 89
all 968
imp 969 89
* 1 966
+ 971 17
= 784 972
imp 973 89
all 974
imp 975 89
imp 976 89
imp 970 977
imp 978 89
* 964 690
s 980
= 7 981
imp 982 89
all 983
imp 984 89
* 1 981
+ 986 5
= 723 987
imp 988 89
all 989
imp 990 89
imp 991 89
imp 985 992
imp 993 89
= 5 70
imp 994 995
imp 979 996
imp 963 997
all 998
= 113 690
imp 1000 89
all 1001
imp 1002 89
= 7 855
imp 1004 89
all 1005
imp 1006 89
+ 861 5
= 860 1008
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
imp 1007 1013
imp 1014 89
= 5 238
imp 1015 1016
imp 800 1017
imp 1003 1018
all 1019
all 1020
= 169 803
imp 1022 89
all 1023
imp 1024 89
+ 808 17
= 791 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1025 1031
imp 1032 89
imp 884 1016
imp 1033 1034
imp 783 1035
all 1036
all 1037
imp 1021 1038
all 1039
= 2 519
imp 1041 89
all 1042
imp 1043 89
* 51 860
s 1045
= 169 1046
imp 1047 89
all 1048
imp 1049 89
* 1 1046
+ 1051 17
= 784 1052
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
imp 1050 1057
imp 1058 89
imp 732 995
imp 1059 1060
imp 1044 1061
all 1062
all 1063
ind 1021
= 17 1
= 112 1
* 17 51
* 112 51
= 1069 238
= 734 718
imp 1071 89
all 1072
imp 1073 89
+ 724 51
= 723 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
* 51 723
s 1083
= 169 1084
imp 1085 89
all 1086
imp 1087 89
* 1 1084
+ 1089 17
= 860 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1088 1095
imp 1096 89
= 7 1084
imp 1098 89
all 1099
imp 1100 89
+ 1089 5
= 860 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1101 1107
imp 1108 89
imp 1109 104
imp 1097 1110
= 7 1046
imp 1112 89
all 1113
imp 1114 89
+ 1051 5
= 784 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1115 1121
imp 1122 89
imp 1123 104
imp 1059 1124
all 1125
= 7 786
imp 1127 89
all 1128
imp 1129 89
+ 792 5
= 791 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
imp 1130 1136
imp 1137 89
imp 1138 104
imp 800 1139
all 1140
all 1141
v n13
= 1143 462
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
imp 460 1148
imp 1149 89
= 1143 617
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 616 1155
imp 1156 89
imp 1157 104
imp 1150 1158
all 1159
all 1160
all 1161
spec 630 690 908
spec 1162 519 1163
spec 1142 0 1164
spec 1126 1 1165
spec 1111 51 1166
mp 732 1167 908
mp 1082 1168 908
refl 1
law 1170
subst 843 1 51 1169 1171
refl 1068
law 1173
subst 1070 51 1 1172 1174
= 1 1069
spec 53 17 908
subst 1176 1068 17 1177 1174
subst 1067 1068 70 1175 1178
= 665 1046
imp 1180 89
all 1181
imp 1182 89
+ 1051 112
= 784 1184
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
imp 1183 1189
imp 1190 89
* 51 784
s 1192
= 665 1193
imp 1194 89
all 1195
imp 1196 89
* 1 1193
+ 1198 112
= 791 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 1197 1204
imp 1205 89
= 7 1193
imp 1207 89
all 1208
imp 1209 89
+ 1198 5
= 791 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
imp 1210 1216
imp 1217 89
imp 1218 1066
imp 1206 1219
* 51 791
s 1221
= 169 1222
imp 1223 89
all 1224
imp 1225 89
* 1 1222
+ 1227 17
= 1143 1228
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
imp 1226 1233
imp 1234 89
= 7 1222
imp 1236 89
all 1237
imp 1238 89
+ 1227 5
= 1143 1240
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
imp 1239 1245
imp 1246 89
imp 1247 104
imp 1235 1248
all 1249
* 283 1143
s 1251
= 169 1252
imp 1253 89
all 1254
imp 1255 89
v n14
* 1 1252
+ 1258 17
= 1257 1259
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
imp 1256 1264
imp 1265 89
= 7 1252
imp 1267 89
all 1268
imp 1269 89
+ 1258 5
= 1257 1271
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 1270 1276
imp 1277 89
imp 1278 104
imp 1266 1279
all 1280
all 1281
v n15
= 1283 462
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
imp 460 1288
imp 1289 89
= 1283 617
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 616 1295
imp 1296 89
imp 1297 104
imp 1290 1298
all 1299
all 1300
all 1301
spec 630 860 908
spec 1302 723 1303
spec 1282 0 1304
spec 1250 5 1305
spec 1220 17 1306
mp 1059 1307 908
mp 1191 1308 908
subst 1066 17 70 1179 1309
intro 1310
intro 1311
intro 1312
gen 1313
gen 1314
mp 1064 1065 1315
* 561 791
s 1317
= 7 1318
imp 1319 89
all 1320
imp 1321 89
* 1 1318
+ 1323 5
= 1143 1324
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
imp 1322 1329
imp 1330 89
imp 1331 89
all 1332
* 168 1143
s 1334
= 7 1335
imp 1336 89
all 1337
imp 1338 89
* 1 1335
+ 1340 5
= 1257 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1339 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
= 1283 318
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
imp 307 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
all 1361
spec 335 784 908
spec 1362 860 1363
spec 1351 17 1364
* 127 5
= 17 1366
* 563 784
s 1368
= 7 1369
imp 1370 89
all 1371
imp 1372 89
* 1 1369
+ 1374 5
= 791 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 1373 1380
imp 1381 89
imp 1382 89
all 1383
* 168 791
s 1385
= 7 1386
imp 1387 89
all 1388
imp 1389 89
* 1 1386
+ 1391 5
= 1143 1392
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
imp 1390 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
= 1257 318
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 307 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
all 1412
spec 335 860 908
spec 1413 723 1414
spec 1402 112 1415
* 364 17
= 112 1417
+ 519 364
s 1419
= 734 1420
imp 1421 89
all 1422
imp 1423 89
+ 690 512
s 1425
= 59 1426
imp 1427 89
all 1428
imp 1429 89
= 1 1420
imp 830 1431
imp 1430 1432
all 1433
imp 1434 89
imp 1424 1435
imp 1436 89
imp 1437 89
= 127 1
* 364 1
* 512 5
* 512 1
= 1441 1442
= 1 112
* 1 824
= 17 1445
imp 1437 1446
imp 1438 1066
imp 1448 89
imp 1447 1449
s 563
* 1451 784
s 1452
= 665 1453
imp 1454 89
all 1455
imp 1456 89
* 1 1453
+ 1458 112
= 791 1459
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1457 1464
imp 1465 89
= 923 860
imp 1467 89
all 1468
imp 1469 89
+ 924 1
= 1471 784
imp 1472 89
all 1473
imp 1474 89
* 924 791
s 1476
= 169 1477
imp 1478 89
all 1479
imp 1480 89
* 1 1477
+ 1482 17
= 1143 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 1481 1488
imp 1489 89
s 924
* 1491 791
s 1492
= 7 1493
imp 1494 89
all 1495
imp 1496 89
* 1 1493
+ 1498 5
= 1143 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1497 1504
imp 1505 89
= 734 1426
imp 1507 89
all 1508
imp 1509 89
+ 723 519
s 1511
= 59 1512
imp 1513 89
all 1514
imp 1515 89
= 1 1426
imp 830 1517
imp 1516 1518
all 1519
imp 1520 89
imp 1510 1521
imp 1522 89
* 5 1420
= 1 1524
imp 1523 1525
imp 1523 89
imp 1527 843
imp 1528 89
imp 1526 1529
imp 1530 89
imp 1506 1531
imp 1490 1532
imp 1475 1533
+ 964 1
= 1535 791
imp 1536 89
all 1537
imp 1538 89
* 964 1143
s 1540
= 169 1541
imp 1542 89
all 1543
imp 1544 89
* 1 1541
+ 1546 17
= 1257 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
imp 1545 1552
imp 1553 89
s 964
* 1555 1143
s 1556
= 7 1557
imp 1558 89
all 1559
imp 1560 89
* 1 1557
+ 1562 5
= 1257 1563
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
imp 1561 1568
imp 1569 89
= 734 1512
imp 1571 89
all 1572
imp 1573 89
+ 860 690
s 1575
= 59 1576
imp 1577 89
all 1578
imp 1579 89
= 1 1512
imp 830 1581
imp 1580 1582
all 1583
imp 1584 89
imp 1574 1585
imp 1586 89
* 5 1426
= 1 1588
imp 1587 1589
imp 1587 89
imp 1591 843
imp 1592 89
imp 1590 1593
imp 1594 89
imp 1570 1595
imp 1554 1596
imp 1539 1597
all 1598
= 665 1143
imp 1600 89
all 1601
imp 1602 89
* 283 1257
s 1604
= 169 1605
imp 1606 89
all 1607
imp 1608 89
* 1 1605
+ 1610 17
= 1283 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1609 1616
imp 1617 89
* 801 1257
s 1619
= 7 1620
imp 1621 89
all 1622
imp 1623 89
* 1 1620
+ 1625 5
= 1283 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1624 1631
imp 1632 89
+ 860 112
s 1634
= 734 1635
imp 1636 89
all 1637
imp 1638 89
+ 784 127
s 1640
= 59 1641
imp 1642 89
all 1643
imp 1644 89
= 1 1635
imp 830 1646
imp 1645 1647
all 1648
imp 1649 89
imp 1639 1650
imp 1651 89
+ 723 17
s 1653
* 5 1654
= 1 1655
imp 1652 1656
imp 1652 89
imp 1658 843
imp 1659 89
imp 1657 1660
imp 1661 89
imp 1633 1662
imp 1618 1663
imp 1603 1664
all 1665
all 1666
spec 1667 127 908
spec 1599 1 1668
spec 1534 17 1669
mp 1470 1670 908
mp 1382 1671 908
mp 1466 1672 908
mp 1448 908 908
intro 1674
intro 1675
mp 1450 1673 1676
intro 1677
dne 1678
mp 1438 1679 908
refl 17
law 1681
subst 1444 17 1 1680 1682
refl 1440
law 1684
subst 1443 1 17 1683 1685
* 563 1143
s 1687
= 169 1688
imp 1689 89
all 1690
imp 1691 89
* 1 1688
+ 1693 17
= 1257 1694
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
imp 1692 1699
imp 1700 89
= 913 860
imp 1702 89
all 1703
imp 1704 89
= 918 784
imp 1706 89
all 1707
imp 1708 89
* 924 1257
s 1710
= 665 1711
imp 1712 89
all 1713
imp 1714 89
* 1 1711
+ 1716 112
= 1283 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1715 1722
imp 1723 89
= 7 1477
imp 1725 89
all 1726
imp 1727 89
+ 1482 5
= 1143 1729
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 1728 1734
imp 1735 89
= 17 1442
imp 1736 1737
imp 1724 1738
imp 1709 1739
= 959 791
imp 1741 89
all 1742
imp 1743 89
* 964 1283
s 1745
= 169 1746
imp 1747 89
all 1748
imp 1749 89
v n16
* 1 1746
+ 1752 17
= 1751 1753
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
imp 1750 1758
imp 1759 89
= 7 1541
imp 1761 89
all 1762
imp 1763 89
+ 1546 5
= 1257 1765
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
imp 1764 1770
imp 1771 89
* 519 1
= 5 1773
imp 1772 1774
imp 1760 1775
imp 1744 1776
all 1777
spec 1778 5 908
spec 1740 1 1779
= 913 563
imp 1781 89
all 1782
imp 1783 89
= 918 924
imp 1785 89
all 1786
imp 1787 89
= 1471 5
imp 1789 89
all 1790
imp 1791 89
= 918 5
imp 1793 89
all 1794
imp 1795 89
imp 1792 1796
imp 1788 1797
= 959 17
imp 1799 89
all 1800
imp 1801 89
= 959 5
imp 1803 89
all 1804
imp 1805 89
imp 108 1806
imp 1802 1807
all 1808
spec 125 127 908
spec 1809 561 1810
spec 1798 723 1811
spec 102 127 908
mp 1784 1812 1813
mp 1470 1814 908
mp 1705 1780 1815
mp 1701 1816 908
mp 1382 1817 908
subst 1066 1440 1417 1686 1818
* 5 824
= 112 1820
imp 1437 1821
= 112 5
imp 1438 1823
imp 1824 89
imp 1822 1825
* 1451 1143
s 1827
= 562 1828
imp 1829 89
all 1830
imp 1831 89
* 1 1828
+ 1833 127
= 1257 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
imp 1832 1839
imp 1840 89
* 1491 1257
s 1842
= 7 1843
imp 1844 89
all 1845
imp 1846 89
* 1 1843
+ 1848 5
= 1283 1849
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 1847 1854
imp 1855 89
* 17 1420
= 1 1857
imp 1523 1858
= 1 17
imp 1527 1860
imp 1861 89
imp 1859 1862
imp 1863 89
imp 1856 1864
imp 1724 1865
imp 1475 1866
* 1555 1283
s 1868
= 7 1869
imp 1870 89
all 1871
imp 1872 89
* 1 1869
+ 1874 5
= 1751 1875
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 1873 1880
imp 1881 89
imp 1882 1595
imp 1760 1883
imp 1539 1884
all 1885
* 283 1751
s 1887
= 169 1888
imp 1889 89
all 1890
imp 1891 89
v n17
* 1 1888
+ 1894 17
= 1893 1895
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
imp 1892 1900
imp 1901 89
* 801 1751
s 1903
= 7 1904
imp 1905 89
all 1906
imp 1907 89
* 1 1904
+ 1909 5
= 1893 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1908 1915
imp 1916 89
imp 1917 1662
imp 1902 1918
imp 1603 1919
all 1920
all 1921
spec 1922 127 908
spec 1886 5 1923
spec 1867 112 1924
mp 1470 1925 908
mp 1701 1926 908
mp 1841 1927 908
mp 1824 908 908
intro 1929
intro 1930
mp 1826 1928 1931
intro 1932
dne 1933
mp 1438 1934 908
subst 1439 5 1417 1819 1935
mp 1418 908 1936
intro 1937
= 1857 1
* 1440 824
* 1441 1420
= 1941 1
* 364 1445
* 512 1524
= 1944 1442
mp 1447 908 908
intro 1946
intro 1947
mp 1450 1673 1948
intro 1949
dne 1950
mp 1437 1951 908
subst 1444 17 1445 1952 1682
refl 1943
law 1954
subst 1945 1445 17 1953 1955
* 127 364
* 1 1957
* 1 364
* 364 512
* 1 1960
+ 1959 1961
+ 1958 1962
= 1 1944
= 1944 1
* 1 127
* 1 512
+ 1966 1967
+ 1 1968
* 364 1969
* 5 364
* 5 519
+ 1971 1972
+ 5 1973
* 512 1974
= 1975 1
+ 1958 1961
+ 1959 1977
* 5 512
* 5 1960
+ 1980 1
+ 1979 1981
+ 1979 1
+ 1980 1983
= 1982 1984
* 17 519
+ 1986 8
+ 1986 1
+ 5 1988
= 1987 1989
all 1990
spec 34 1959 908
spec 1991 1958 1992
spec 1985 1961 1993
* 364 1968
+ 1440 1995
* 512 1973
+ 1441 1997
= 1998 1
+ 1959 1995
+ 1979 1997
= 2001 1983
= 1997 1
* 364 1966
* 364 1967
+ 2004 2005
* 512 1971
* 512 1972
+ 2007 2008
= 2009 1
+ 1958 2005
+ 1980 2008
= 2012 1981
= 2008 1
* 1959 512
* 1979 1
* 5 1442
= 2016 2017
spec 86 1 908
spec 85 364 2019
spec 2018 512 2020
* 1440 512
* 1441 519
* 1 519
= 2023 2024
= 1442 1967
spec 66 364 908
spec 2026 1 2027
refl 2022
law 2029
subst 2025 1440 1959 2028 2030
= 1 2023
* 1441 1
* 512 59
= 2033 2034
* 519 5
* 2036 1
* 519 59
= 2037 2038
all 2039
spec 86 364 908
spec 2040 1 2041
spec 2035 512 2042
subst 2032 2022 2005 2043 2030
subst 2014 2022 2015 2031 2044
subst 2014 2015 1961 2021 2045
refl 2011
law 2047
subst 2013 2005 1961 2046 2048
+ 1 2008
= 2009 2050
= 2007 1
* 364 127
* 1 2053
* 512 364
* 5 2055
= 2056 59
spec 2026 127 2027
refl 2054
law 2059
subst 2057 2053 1957 2058 2060
* 1959 127
spec 2018 127 2020
* 1440 127
* 1441 364
= 2065 1959
refl 2064
law 2067
subst 2066 1440 1959 2028 2068
= 1 2065
spec 2035 127 2042
subst 2070 2064 2004 2071 2068
subst 2052 2064 2062 2069 2072
subst 2052 2062 2054 2063 2073
subst 2052 2054 1958 2061 2074
refl 2006
law 2076
subst 2051 2004 1958 2075 2077
subst 2010 2011 1977 2049 2078
+ 1971 1
* 512 2080
+ 2007 1442
= 2081 2082
* 519 8
+ 2036 1773
= 2084 2085
all 2086
spec 74 364 908
spec 2087 1966 2088
spec 2083 1967 2089
subst 2003 2006 1977 2079 2090
refl 2000
law 2092
subst 2002 1995 1977 2091 2093
+ 1 1997
= 1998 2095
refl 1996
law 2097
subst 2096 1440 1959 2028 2098
subst 1999 2000 1978 2094 2099
* 512 8
+ 1441 1442
= 2101 2102
spec 2087 1 2088
spec 2103 1968 2104
subst 1976 1996 1978 2100 2105
subst 1976 1978 1963 1994 2106
= 1524 1
+ 127 512
+ 51 2109
* 1 2110
+ 364 519
+ 51 2112
* 5 2113
= 2114 1
* 1 2109
+ 52 2116
* 5 51
* 5 2112
+ 2118 2119
= 2120 1
+ 1 2116
+ 5 2119
= 2123 8
* 5 913
+ 1971 59
= 2125 2126
spec 74 1 908
spec 73 127 2128
spec 2127 512 2129
refl 2122
law 2131
subst 2124 2116 1968 2130 2132
+ 1 2119
= 2120 2134
spec 53 1 908
refl 2117
law 2137
subst 2135 52 1 2136 2138
subst 2121 2122 1969 2133 2139
* 5 216
+ 2118 59
= 2141 2142
spec 73 51 2128
spec 2143 2109 2144
subst 2115 2117 1969 2140 2145
= 1524 59
= 1420 1
+ 2109 51
+ 2112 51
= 2150 1
+ 51 512
+ 127 2152
+ 364 216
+ 51 913
= 2154 2155
+ 512 8
+ 5 918
= 2157 2158
all 2159
spec 34 127 908
spec 2160 51 2161
spec 2156 512 2162
+ 512 51
+ 127 2164
+ 519 51
+ 364 2166
= 2167 913
+ 1 519
= 959 2169
spec 15 512 908
spec 2170 51 2171
refl 2165
law 2173
subst 2168 2164 2152 2172 2174
+ 2112 1
+ 364 959
= 2176 2177
+ 512 5
+ 2179 1
= 2180 2157
all 2181
spec 23 127 908
spec 2182 512 2183
spec 2178 51 2184
subst 2151 2165 2153 2175 2185
subst 2151 2153 2110 2163 2186
s 2109
= 1 2150
+ 2109 0
s 2190
+ 2112 0
s 2192
= 2193 193
add0 2109
law 2195
refl 2191
law 2197
subst 2194 2190 2109 2196 2198
addS 2109 0
law 2200
subst 2151 2191 2188 2199 2201
refl 2149
law 2203
subst 2189 2149 2188 2202 2204
= 1420 193
spec 2170 127 2171
refl 824
law 2208
subst 2206 823 2109 2207 2209
subst 2148 2188 2149 2205 2210
subst 2148 2149 2110 2187 2211
refl 1445
law 2213
subst 2147 824 2110 2212 2214
subst 2108 2111 1969 2146 2215
subst 1945 1445 1969 2216 1955
subst 1965 1970 1963 2107 2217
subst 1964 1943 1963 2218 1955
* 1959 2110
* 1979 2113
= 2221 1
* 1959 51
* 1959 2109
+ 2223 2224
* 1979 51
* 1979 2112
+ 2226 2227
= 2228 1
+ 1959 2224
+ 1979 2227
= 2231 1983
= 2227 1
+ 2062 2015
* 1979 364
* 1979 519
+ 2235 2236
= 2237 1
+ 1958 2015
+ 1980 2236
= 2240 1981
refl 2239
law 2242
subst 2241 2015 1961 2021 2243
+ 1 2236
= 2237 2245
= 2235 1
subst 2247 2054 1958 2061 2063
refl 2234
law 2249
subst 2246 2062 1958 2248 2250
subst 2238 2239 1977 2244 2251
* 1979 913
+ 2235 2016
= 2253 2254
* 1986 8
* 1986 5
* 1986 1
+ 2257 2258
= 2256 2259
all 2260
spec 74 1959 908
spec 2261 127 2262
spec 2255 512 2263
subst 2233 2234 1977 2252 2264
refl 2230
law 2266
subst 2232 2224 1977 2265 2267
+ 1 2227
= 2228 2269
spec 53 1959 908
refl 2225
law 2272
subst 2270 2223 1959 2271 2273
subst 2229 2230 1978 2268 2274
* 1979 216
+ 2226 2016
= 2276 2277
spec 2261 51 2262
spec 2278 2109 2279
subst 2222 2225 1978 2275 2280
subst 2222 1978 1963 1994 2281
* 1959 824
* 1979 1420
= 2284 2016
refl 2283
law 2286
subst 2285 824 2110 2212 2287
* 1 1420
= 1941 2289
refl 1940
law 2291
subst 2290 1440 1959 2028 2292
subst 1942 2283 2220 2288 2293
subst 1942 2220 1963 2282 2294
subst 1942 1963 1943 2219 2295
subst 1942 1943 1417 1956 2296
= 1857 2289
refl 1820
law 2299
subst 2298 5 1440 1818 2300
subst 1939 1940 1417 2297 2301
mp 1822 908 908
intro 2303
intro 2304
mp 1826 1928 2305
intro 2306
dne 2307
mp 1437 2308 908
subst 1439 1820 1417 2302 2309
mp 1418 908 2310
intro 2311
mp 1438 1938 2312
intro 2313
dne 2314
mp 1418 908 2315
intro 2316
gen 2317
mp 1384 1416 2318
intro 2319
dne 2320
mp 1367 908 2321
intro 2322
gen 2323
mp 1333 1365 2324
intro 2325
dne 2326
intro 2327
intro 2328
intro 2329
gen 2330
gen 2331
intro 2332
gen 2333
mp 1040 1316 2334
spec 1021 127 2335
spec 999 112 2336
spec 958 17 2337
spec 92 127 908
mp 917 2338 2339
mp 764 2340 908
mp 779 2341 908
intro 2342
intro 2343
intro 2344
intro 2345
intro 2346
intro 2347
gen 2348
gen 2349
gen 2350
gen 2351
gen 2352
gen 2353
gen 2354
gen 2355
gen 2356
mp 907 912 2357
intro 2358
imp 363 268
imp 229 2360
all 2361
+ 364 17
+ 2363 1
= 2364 5
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 2362 2369
imp 2370 89
imp 2371 89
imp 229 2372
imp 2373 89
imp 2374 89
all 2375
+ 512 112
+ 2377 1
= 2378 5
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 271 2383
imp 2384 89
imp 2385 89
imp 229 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
spec 281 113 908
spec 2391 5 2392
* 563 5
s 2394
= 562 2395
imp 2396 89
all 2397
imp 2398 89
* 1 2395
+ 2400 127
= 17 2401
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2399 2406
imp 2407 89
= 169 519
imp 2409 89
all 2410
imp 2411 89
* 168 690
s 2413
= 7 2414
imp 2415 89
all 2416
imp 2417 89
* 1 2414
+ 2419 5
= 723 2420
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 2418 2425
imp 2426 89
imp 2427 325
imp 2412 2428
all 2429
all 2430
imp 2431 89
imp 2408 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 699 650
imp 683 2441
all 2442
all 2443
imp 2444 89
all 2445
= 913 5
imp 2447 89
all 2448
imp 2449 89
= 8 364
imp 2451 89
all 2452
imp 2453 89
imp 2454 268
imp 229 2455
all 2456
imp 2427 650
imp 2412 2458
all 2459
all 2460
imp 2461 89
all 2462
imp 2463 89
imp 1796 2464
imp 2457 2465
imp 229 2466
* 168 723
s 2468
= 7 2469
imp 2470 89
all 2471
imp 2472 89
* 1 2469
+ 2474 5
= 860 2475
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
imp 2473 2480
imp 2481 89
imp 2482 650
imp 511 2483
all 2484
all 2485
imp 2486 89
all 2487
imp 2488 89
imp 1806 2489
imp 271 2490
imp 229 2491
all 2492
+ 690 1
= 2494 5
imp 2495 89
all 2496
imp 2497 89
= 784 521
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
imp 518 2503
imp 2504 89
imp 2505 650
imp 511 2506
all 2507
all 2508
imp 2509 89
all 2510
imp 2511 89
imp 2498 2512
imp 271 2513
imp 229 2514
all 2515
all 2516
spec 663 127 908
spec 2517 112 2518
spec 2493 17 2519
spec 2467 1 2520
mp 229 2521 908
mp 2362 2522 908
= 913 2363
imp 2524 89
all 2525
imp 2526 89
= 918 2377
imp 2528 89
all 2529
imp 2530 89
imp 2382 1796
imp 2531 2532
+ 127 5
spec 1809 2534 1810
spec 2533 1 2535
= 2534 2534
spec 2525 5 908
refl 2534
law 2539
mp 2537 2538 2540
intro 2541
mp 2527 2536 2542
mp 2368 2543 908
mp 2450 2523 2544
* 924 5
s 2546
= 923 2547
imp 2548 89
all 2549
imp 2550 89
* 1 2547
+ 2552 364
= 17 2553
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2551 2558
imp 2559 89
= 169 690
imp 2561 89
all 2562
imp 2563 89
imp 2482 325
imp 2564 2565
all 2566
all 2567
imp 2568 89
imp 2560 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
* 563 112
s 2578
= 562 2579
imp 2580 89
all 2581
imp 2582 89
* 1 2579
+ 2584 127
= 5 2585
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
imp 2583 2590
imp 2591 89
= 7 381
imp 2593 89
all 2594
imp 2595 89
* 1 381
+ 2597 5
= 127 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 2596 2603
imp 2604 89
= 112 2598
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 2596 2610
imp 2611 89
imp 2605 2612
imp 2412 2613
all 2614
all 2615
imp 2616 89
imp 2592 2617
imp 2618 89
imp 2619 89
all 2620
imp 2454 416
imp 229 2622
all 2623
= 8 512
imp 2625 89
all 2626
imp 2627 89
imp 2628 497
imp 229 2629
all 2630
* 924 127
s 2632
= 169 2633
imp 2634 89
all 2635
imp 2636 89
* 1 2633
+ 2638 17
= 5 2639
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
imp 2637 2644
imp 2645 89
= 364 521
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 518 2651
imp 2652 89
imp 2653 535
imp 2564 2654
all 2655
all 2656
imp 2657 89
imp 2646 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 264 2663
imp 2631 2664
imp 493 2665
imp 264 368
imp 229 2667
all 2668
= 169 384
imp 2670 89
all 2671
imp 2672 89
* 1 384
+ 2674 17
= 5 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 2673 2680
imp 2681 89
= 512 692
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
imp 689 2687
imp 2688 89
= 112 692
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
imp 689 2694
imp 2695 89
imp 2689 2696
imp 511 2697
all 2698
all 2699
imp 2700 89
imp 2682 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 363 2706
imp 2669 2707
imp 359 2708
all 2709
spec 551 1 908
spec 550 5 2711
spec 2710 112 2712
spec 2666 17 2713
mp 225 2714 908
mp 2624 2715 908
= 2378 17
imp 2717 89
all 2718
imp 2719 89
= 113 2377
imp 2721 89
all 2722
imp 2723 89
+ 519 127
= 128 2725
imp 2726 89
all 2727
imp 2728 89
+ 2725 1
= 2730 5
imp 2731 89
all 2732
imp 2733 89
imp 2734 635
imp 2729 2735
= 913 17
imp 2737 89
all 2738
imp 2739 89
imp 108 2450
imp 2740 2741
all 2742
spec 125 17 908
spec 2743 2363 2744
spec 2736 5 2745
+ 17 364
= 2747 2363
spec 2722 364 908
+ 1 112
= 113 2750
spec 15 17 908
spec 2751 364 2752
mp 2748 2749 2753
intro 2754
mp 2724 2746 2755
mp 2720 2756 908
mp 117 2716 2757
* 964 5
s 2759
= 1471 2760
imp 2761 89
all 2762
imp 2763 89
* 1 2760
+ 2765 512
= 17 2766
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
imp 2764 2771
imp 2772 89
= 169 723
imp 2774 89
all 2775
imp 2776 89
* 168 860
s 2778
= 7 2779
imp 2780 89
all 2781
imp 2782 89
* 1 2779
+ 2784 5
= 784 2785
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
imp 2783 2790
imp 2791 89
imp 2792 325
imp 2777 2793
all 2794
all 2795
imp 2796 89
imp 2773 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
spec 2803 1 908
imp 2427 2612
imp 2412 2807
all 2808
all 2809
imp 2810 89
imp 2592 2811
imp 2812 89
spec 2572 17 908
mp 2592 908 908
* 283 512
s 2816
= 7 2817
imp 2818 89
all 2819
imp 2820 89
* 1 2817
+ 2822 5
= 364 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2821 2828
imp 2829 89
= 127 2823
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
imp 2821 2835
imp 2836 89
imp 2830 2837
imp 783 2838
= 364 692
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 689 2844
imp 2845 89
imp 2689 2846
imp 2777 2847
all 2848
spec 2849 5 908
spec 2839 1 2850
mp 2412 2851 908
imp 1015 2830
imp 783 2853
imp 2792 2689
imp 2777 2855
all 2856
spec 2857 5 908
spec 2854 1 2858
mp 2412 2859 908
mp 2427 2860 908
mp 2605 2852 2861
intro 2862
intro 2863
gen 2864
gen 2865
mp 2810 2815 2866
intro 2867
mp 2813 2814 2868
intro 2869
mp 2574 2806 2870
intro 2871
intro 2872
mp 2616 908 908
intro 2874
intro 2875
mp 2618 908 2876
intro 2877
dne 2878
mp 2616 2873 2879
intro 2880
intro 2815
intro 2882
mp 2618 908 2883
intro 2884
dne 2885
mp 2592 2881 2886
intro 2887
mp 2619 2888 908
mp 2805 908 2889
intro 2890
gen 2891
mp 2621 2758 2892
intro 2893
dne 2894
mp 2577 908 2895
intro 2896
gen 2897
mp 2446 2545 2898
intro 2899
dne 2900
intro 2901
mp 2368 908 908
intro 2903
intro 2904
mp 2370 908 2905
intro 2906
dne 2907
mp 2368 2902 2908
intro 2909
mp 2362 908 908
intro 2911
intro 2912
mp 2370 908 2913
intro 2914
dne 2915
mp 2362 2910 2916
intro 2917
mp 2371 908 908
intro 2919
intro 2920
mp 2373 908 2921
intro 2922
dne 2923
mp 2371 2918 2924
intro 2925
mp 229 908 908
intro 2927
intro 2928
mp 2373 908 2929
intro 2930
dne 2931
mp 229 2926 2932
intro 2933
mp 2374 2934 908
mp 2440 908 2935
intro 2936
gen 2937
mp 2376 2393 2938
intro 2939
dne 2940
gen 2941
gen 2942
gen 2943
gen 2944
mp 716 2359 2945
intro 2946
= 169 127
imp 2948 89
all 2949
imp 2950 89
imp 699 2612
imp 2951 2952
all 2953
all 2954
imp 2955 89
all 2956
imp 2957 89
imp 264 2958
all 2959
= 25 17
imp 2961 89
all 2962
imp 2963 89
spec 2959 5 908
spec 92 5 908
mp 2964 2965 2966
intro 2967
= 169 561
imp 2969 89
all 2970
imp 2971 89
imp 2972 2952
all 2973
all 2974
imp 2975 89
all 2976
imp 2977 89
imp 423 2978
imp 2959 2979
all 2980
= 2 17
imp 2982 89
all 2983
imp 2984 89
= 169 0
imp 2986 89
all 2987
imp 2988 89
imp 2989 651
all 2990
all 2991
imp 2992 89
all 2993
imp 2994 89
imp 2985 2995
ind 2959
= 512 2598
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
imp 2596 3002
imp 3003 89
= 0 318
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
imp 307 3009
imp 3010 89
imp 3004 3011
imp 2989 3012
all 3013
all 3014
spec 2993 0 908
= 169 17
imp 3017 89
all 3018
imp 3019 89
spec 181 5 908
= 665 0
imp 3022 89
all 3023
imp 3024 89
= 665 5
imp 3026 89
all 3027
imp 3028 89
imp 97 3029
imp 3025 3030
= 562 17
imp 3032 89
all 3033
imp 3034 89
= 562 5
imp 3036 89
all 3037
imp 3038 89
imp 108 3039
imp 3035 3040
all 3041
spec 125 6 908
spec 3042 0 3043
spec 3031 5 3044
mp 2989 3045 908
spec 97 5 908
mp 2985 3046 3047
mp 3020 3021 3048
intro 3049
dne 3050
intro 3051
intro 3052
gen 3053
gen 3054
mp 3015 3016 3055
intro 3056
intro 3057
mp 2996 2997 3058
mp 264 908 908
= 169 563
imp 3061 89
all 3062
imp 3063 89
imp 2427 535
imp 3064 3065
all 3066
all 3067
imp 3068 89
all 3069
imp 3070 89
= 519 2823
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 2821 3076
imp 3077 89
imp 3078 89
all 3079
imp 699 89
all 3081
imp 3082 89
= 723 318
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
imp 307 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
all 3093
spec 335 364 908
spec 3094 127 3095
spec 3083 5 3096
= 169 924
imp 3098 89
all 3099
imp 3100 89
imp 2482 2696
imp 3101 3102
all 3103
all 3104
imp 3105 89
all 3106
imp 3107 89
* 561 364
s 3109
= 169 3110
imp 3111 89
all 3112
imp 3113 89
* 1 3110
+ 3115 17
= 5 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 3114 3121
imp 3122 89
imp 2846 2696
imp 683 3124
all 3125
all 3126
imp 3127 89
imp 3123 3128
imp 3129 89
imp 3130 89
all 3131
= 216 364
imp 3133 89
all 3134
imp 3135 89
= 59 512
imp 3137 89
all 3138
imp 3139 89
imp 2454 3140
imp 229 3141
all 3142
= 169 766
imp 3144 89
all 3145
imp 3146 89
+ 771 17
= 5 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
imp 3147 3153
imp 3154 89
= 512 2420
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 2418 3160
imp 3161 89
= 112 2420
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 2418 3167
imp 3168 89
imp 3162 3169
imp 2412 3170
all 3171
all 3172
imp 3173 89
imp 3155 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 2454 3179
imp 3143 3180
imp 3136 3181
= 216 512
imp 3183 89
all 3184
imp 3185 89
= 59 519
imp 3187 89
all 3188
imp 3189 89
imp 264 3190
imp 229 3191
all 3192
* 283 519
s 3194
= 169 3195
imp 3196 89
all 3197
imp 3198 89
* 1 3195
+ 3200 17
= 5 3201
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
imp 3199 3206
imp 3207 89
= 519 2475
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
imp 2473 3213
imp 3214 89
= 112 2475
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
imp 2473 3220
imp 3221 89
imp 3215 3222
imp 511 3223
all 3224
all 3225
imp 3226 89
imp 3208 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 2628 3232
imp 3193 3233
imp 3186 3234
all 3235
= 690 521
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 518 3241
imp 3242 89
imp 3243 535
imp 511 3244
all 3245
all 3246
imp 3247 89
imp 507 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 264 3253
imp 500 3254
imp 493 3255
all 3256
all 3257
spec 551 5 908
spec 3258 112 3259
spec 3236 17 3260
spec 3182 1 3261
mp 359 3262 908
= 8 519
imp 3264 89
all 3265
imp 3266 89
imp 3267 3140
imp 229 3268
spec 3269 1 908
mp 229 3270 908
= 128 512
imp 3272 89
all 3273
imp 3274 89
= 25 364
imp 3276 89
all 3277
imp 3278 89
imp 2450 108
imp 3279 3280
spec 125 1 908
spec 124 112 3282
spec 3281 364 3283
mp 363 3284 908
mp 3275 3285 908
mp 2628 3271 3286
intro 3287
intro 3288
gen 3289
mp 371 3263 3290
= 959 127
imp 3292 89
all 3293
imp 3294 89
= 25 690
imp 3296 89
all 3297
imp 3298 89
imp 2498 108
imp 3299 3300
spec 124 512 3282
spec 3301 112 3302
* 561 519
s 3304
= 7 3305
imp 3306 89
all 3307
imp 3308 89
* 1 3305
+ 3310 5
= 690 3311
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 3309 3316
imp 3317 89
= 8 690
imp 3319 89
all 3320
imp 3321 89
imp 3318 3322
= 8 723
imp 3324 89
all 3325
imp 3326 89
imp 2427 3327
all 3328
= 860 318
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
imp 307 3334
imp 3335 89
= 8 860
imp 3337 89
all 3338
imp 3339 89
imp 3336 3340
all 3341
all 3342
spec 556 512 908
spec 3343 364 3344
spec 3329 17 3345
spec 3323 1 3346
mp 3078 3347 908
mp 3267 3303 3348
mp 3295 3349 908
mp 363 3291 3350
= 169 964
imp 3352 89
all 3353
imp 3354 89
imp 2792 3169
imp 3355 3356
all 3357
all 3358
imp 3359 89
all 3360
imp 3361 89
spec 3360 1 908
= 5 364
imp 3364 89
= 665 519
imp 3366 89
all 3367
imp 3368 89
* 283 690
s 3370
= 7 3371
imp 3372 89
all 3373
imp 3374 89
* 1 3371
+ 3376 5
= 512 3377
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
imp 3375 3382
imp 3383 89
= 127 3377
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 3375 3389
imp 3390 89
imp 3384 3391
imp 3369 3392
= 364 2475
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 2473 3398
imp 3399 89
imp 3215 3400
imp 2564 3401
all 3402
spec 3403 5 908
spec 3393 1 3404
mp 683 3405 908
* 283 860
s 3407
= 7 3408
imp 3409 89
all 3410
imp 3411 89
* 1 3408
+ 3413 5
= 784 3414
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 3412 3419
imp 3420 89
imp 3421 3384
imp 3369 3422
* 168 784
s 3424
= 7 3425
imp 3426 89
all 3427
imp 3428 89
* 1 3425
+ 3430 5
= 791 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 3429 3436
imp 3437 89
imp 3438 3215
imp 2564 3439
all 3440
spec 3441 5 908
spec 3423 1 3442
mp 683 3443 908
mp 2482 3444 908
mp 2846 3406 3445
intro 3446
= 25 512
imp 3448 89
all 3449
imp 3450 89
imp 1066 89
imp 3452 3029
imp 121 3453
spec 210 5 908
spec 3454 364 3455
= 665 6
imp 3457 89
all 3458
imp 3459 89
imp 3460 121
spec 252 5 908
spec 3461 364 3462
mp 3101 3463 908
mp 3451 3456 3464
mp 3365 3465 908
mp 683 3447 3466
mp 2696 908 3467
intro 3468
* 6 690
s 3470
= 169 3471
imp 3472 89
all 3473
imp 3474 89
* 1 3471
+ 3476 17
= 127 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 3475 3482
imp 3483 89
refl 5
law 3485
subst 1860 5 364 908 3486
= 7 926
imp 3488 89
all 3489
imp 3490 89
+ 931 5
= 860 3492
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 3491 3497
imp 3498 89
= 127 987
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 985 3504
imp 3505 89
= 562 926
imp 3507 89
all 3508
imp 3509 89
+ 931 127
= 860 3511
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 3510 3516
imp 3517 89
= 923 966
imp 3519 89
all 3520
imp 3521 89
+ 971 364
= 784 3523
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
imp 3522 3528
imp 3529 89
= 7 966
imp 3531 89
all 3532
imp 3533 89
+ 971 5
= 784 3535
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 3534 3540
imp 3541 89
imp 3542 1439
imp 3530 3543
s 690
* 3545 784
s 3546
= 169 3547
imp 3548 89
all 3549
imp 3550 89
* 1 3547
+ 3552 17
= 791 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 3551 3558
imp 3559 89
= 7 3547
imp 3561 89
all 3562
imp 3563 89
+ 3552 5
= 791 3565
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
imp 3564 3570
imp 3571 89
imp 3572 104
imp 3560 3573
all 3574
* 283 791
s 3576
= 169 3577
imp 3578 89
all 3579
imp 3580 89
* 1 3577
+ 3582 17
= 1143 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3581 3588
imp 3589 89
= 7 3577
imp 3591 89
all 3592
imp 3593 89
+ 3582 5
= 1143 3595
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
imp 3594 3600
imp 3601 89
imp 3602 104
imp 3590 3603
all 3604
all 3605
= 1257 462
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
imp 460 3611
imp 3612 89
= 1257 617
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 616 3618
imp 3619 89
imp 3620 104
imp 3613 3621
all 3622
all 3623
all 3624
spec 630 723 908
spec 3625 690 3626
spec 3606 364 3627
spec 3575 112 3628
spec 3544 1 3629
mp 3518 3630 908
mp 3499 3631 908
subst 3506 112 1 3632 908
intro 3633
* 6 860
s 3635
= 169 3636
imp 3637 89
all 3638
imp 3639 89
* 1 3636
+ 3641 17
= 784 3642
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
imp 3640 3647
imp 3648 89
= 1 512
refl 364
law 3651
subst 3650 364 5 3487 3652
subst 3649 5 364 3653 908
mp 3499 3634 3654
subst 3484 364 5 3487 3655
mp 2696 908 3656
intro 3657
mp 3365 3469 3658
intro 3659
dne 3660
intro 3661
intro 3662
gen 3663
gen 3664
mp 3105 3363 3665
intro 3666
intro 3667
mp 3127 908 908
intro 3669
intro 3670
mp 3129 908 3671
intro 3672
dne 3673
mp 3127 3668 3674
intro 3675
mp 3123 908 908
intro 3677
intro 3678
mp 3129 908 3679
intro 3680
dne 3681
mp 3123 3676 3682
intro 3683
mp 3130 3684 908
mp 3362 908 3685
intro 3686
gen 3687
mp 3132 3351 3688
intro 3689
dne 3690
mp 3108 908 3691
intro 3692
gen 3693
mp 3080 3097 3694
intro 3695
dne 3696
mp 3071 908 3697
intro 3698
gen 3699
mp 2957 3060 3700
intro 3701
dne 3702
intro 3703
= 25 168
imp 3705 89
all 3706
imp 3707 89
imp 186 108
imp 3708 3709
spec 124 193 3282
spec 3710 17 3711
spec 102 1 908
mp 102 3712 3713
mp 423 3714 908
mp 264 3704 3715
intro 3716
intro 3717
gen 3718
mp 2981 3059 3719
mp 2960 2968 3720
intro 3721
intro 3722
intro 3723
gen 3724
gen 3725
gen 3726
gen 3727
mp 664 2947 3728
intro 3729
+ 470 5
= 3731 364
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
imp 616 3736
imp 3737 89
+ 470 17
= 3739 364
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 460 3744
imp 3745 89
= 665 3110
imp 3747 89
all 3748
imp 3749 89
* 3110 1
+ 3751 112
= 3752 512
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
imp 3750 3757
imp 3758 89
= 7 3110
imp 3760 89
all 3761
imp 3762 89
+ 3751 5
= 3764 512
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
imp 3763 3769
imp 3770 89
imp 3771 1066
imp 3759 3772
* 766 1
+ 3774 17
= 3775 519
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3147 3780
imp 3781 89
= 7 766
imp 3783 89
all 3784
imp 3785 89
+ 3774 5
= 3787 519
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
imp 3786 3792
imp 3793 89
imp 3794 104
imp 3782 3795
all 3796
= 587 690
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
imp 586 3802
imp 3803 89
= 289 690
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 287 3809
imp 3810 89
imp 3811 104
imp 3804 3812
all 3813
all 3814
spec 606 127 908
spec 3815 302 3816
spec 3797 5 3817
spec 3773 1 3818
+ 3115 5
= 512 3820
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
imp 3763 3825
imp 3826 89
imp 3827 3771
* 514 1
+ 3829 5
= 3830 519
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 518 3835
imp 3836 89
imp 528 3837
all 3838
= 690 318
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
imp 307 3844
imp 3845 89
= 309 690
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
imp 307 3851
imp 3852 89
imp 3846 3853
all 3854
all 3855
spec 611 127 908
spec 3856 112 3857
spec 3839 17 3858
spec 3828 5 3859
mp 469 3860 908
mp 3746 3819 3861
spec 3828 1 3859
mp 624 3863 908
mp 3738 3862 3864
intro 3865
intro 3866
gen 3867
gen 3868
gen 3869
gen 3870
gen 3871
mp 631 3730 3872
intro 3873
mp 307 908 908
intro 3875
intro 3876
mp 324 908 3877
intro 3878
dne 3879
mp 307 908 3880
mp 322 908 908
intro 3882
intro 3883
mp 324 908 3884
intro 3885
dne 3886
spec 3741 1 908
* 428 5
+ 3889 17
= 3890 1
= 1 364
refl 127
law 3893
subst 3892 127 318 908 3894
= 3890 42
= 470 461
spec 66 303 908
spec 3897 1 3898
refl 309
law 3900
subst 3896 308 317 3899 3901
subst 3891 318 127 3895 3902
mp 310 3888 3903
intro 3904
mp 3743 908 3905
intro 3906
gen 3907
mp 321 3887 3908
intro 3909
dne 3910
mp 313 3881 3911
intro 3912
intro 3913
gen 3914
gen 3915
gen 3916
gen 3917
mp 612 3874 3918
intro 3919
imp 573 89
all 3921
= 112 17
+ 568 17
= 569 3924
+ 1 127
= 3926 2750
= 127 112
imp 3927 3928
+ 1 364
= 3930 13
= 364 5
imp 3931 3932
all 3933
spec 46 112 908
spec 3934 17 3935
spec 3929 568 3936
* 563 17
+ 3938 127
= 3939 1
= 512 1
* 563 1
+ 3942 112
+ 3938 112
= 3943 3944
imp 264 1066
imp 121 3946
spec 214 5 908
spec 3947 1 3948
= 665 563
imp 3950 89
all 3951
imp 3952 89
= 562 924
imp 3954 89
all 3955
imp 3956 89
+ 2394 112
= 3958 512
+ 3942 127
= 3960 512
imp 3961 204
imp 3959 3962
imp 3957 3963
= 923 964
imp 3965 89
all 3966
imp 3967 89
+ 2546 127
= 3969 519
* 924 1
+ 3971 364
= 3972 519
imp 3973 204
imp 3970 3974
imp 3968 3975
all 3976
= 1471 3545
imp 3978 89
all 3979
imp 3980 89
+ 2759 364
= 3982 690
* 964 1
+ 3984 17
= 3985 690
imp 3986 204
imp 3983 3987
imp 3981 3988
all 3989
all 3990
s 723
= 562 3992
imp 3993 89
all 3994
imp 3995 89
* 3545 5
+ 3997 112
= 3998 723
* 3545 1
+ 4000 17
= 4001 723
imp 4002 204
imp 3999 4003
imp 3996 4004
all 4005
all 4006
all 4007
= 569 860
= 572 860
imp 4010 204
imp 4009 4011
imp 567 4012
all 4013
all 4014
all 4015
all 4016
spec 581 364 908
spec 4017 127 4018
spec 4008 17 4019
spec 3991 112 4020
spec 3977 1 4021
spec 3964 5 4022
mp 3953 4023 908
mp 573 4024 908
mp 570 4025 908
mp 108 3949 4026
= 923 924
imp 4028 89
all 4029
imp 4030 89
= 3939 512
= 3943 512
imp 4033 264
imp 4032 4034
imp 4031 4035
= 1471 964
imp 4037 89
all 4038
imp 4039 89
+ 2546 364
= 4041 519
+ 3971 127
= 4043 519
imp 4044 204
imp 4042 4045
imp 4040 4046
all 4047
= 1535 3545
imp 4049 89
all 4050
imp 4051 89
+ 2759 512
= 4053 690
imp 4054 3987
imp 4052 4055
all 4056
all 4057
spec 4008 112 4019
spec 4058 17 4059
spec 4048 5 4060
spec 4036 1 4061
mp 567 4062 908
mp 570 4063 908
mp 573 4064 908
mp 204 4027 4065
subst 1860 5 1 4066 3486
subst 843 1 5 4067 1171
refl 3924
law 4069
subst 3945 5 1 4068 4070
= 1 3958
refl 572
law 4073
subst 4072 572 364 908 4074
subst 3941 572 3924 4071 4075
subst 3940 364 3924 4076 908
mp 3925 3937 4077
mp 3923 908 4078
intro 4079
gen 4080
mp 3922 908 4081
intro 4082
dne 4083
mp 37 908 4084
intro 4085
gen 4086
mp 590 908 4087
intro 4088
dne 4089
intro 4090
mp 598 908 908
intro 4092
intro 4093
mp 600 908 4094
intro 4095
dne 4096
mp 598 4091 4097
intro 4098
mp 287 908 908
intro 4100
intro 4101
mp 600 908 4102
intro 4103
dne 4104
mp 287 4099 4105
intro 4106
mp 601 4107 908
intro 4108
mp 591 908 908
intro 4110
intro 4111
mp 593 908 4112
intro 4113
dne 4114
mp 591 4109 4115
intro 4116
mp 586 908 908
intro 4118
intro 4119
mp 593 908 4120
intro 4121
dne 4122
mp 586 4117 4123
intro 4124
mp 594 4125 908
intro 4126
intro 4127
gen 4128
gen 4129
gen 4130
gen 4131
mp 607 3920 4132
intro 4133
s 3939
+ 4135 1
= 4136 3939
imp 4137 89
all 4138
imp 4139 89
spec 181 569 908
+ 3958 1
= 4142 3939
imp 4143 89
all 4144
imp 4145 89
= 4136 3958
imp 4147 89
all 4148
imp 4149 89
* 924 112
+ 4151 364
s 4152
+ 4153 1
* 924 17
+ 4155 127
= 4154 4156
imp 4157 89
all 4158
imp 4159 89
+ 4156 1
= 4161 5
imp 4162 89
all 4163
imp 4164 89
= 4154 5
imp 4166 89
all 4167
imp 4168 89
imp 4165 4169
imp 4160 4170
* 964 127
+ 4172 512
s 4173
+ 4174 1
= 4175 17
imp 4176 89
all 4177
imp 4178 89
= 4175 5
imp 4180 89
all 4181
imp 4182 89
imp 108 4183
imp 4179 4184
all 4185
s 569
spec 125 4187 908
spec 4186 572 4188
spec 4171 569 4189
+ 3938 563
+ 4191 1
= 4192 3958
imp 4193 89
all 4194
imp 4195 89
= 4136 4191
imp 4197 89
all 4198
imp 4199 89
+ 4151 924
= 4154 4201
imp 4202 89
all 4203
imp 4204 89
+ 4201 1
= 4206 5
imp 4207 89
all 4208
imp 4209 89
imp 4210 4169
imp 4205 4211
+ 568 561
spec 4186 4213 4188
spec 4212 572 4214
+ 3938 561
+ 4216 1
= 4217 4191
imp 4218 89
all 4219
imp 4220 89
= 4136 4216
imp 4222 89
all 4223
imp 4224 89
+ 4151 563
= 4154 4226
imp 4227 89
all 4228
imp 4229 89
+ 4226 1
= 4231 5
imp 4232 89
all 4233
imp 4234 89
imp 4235 4169
imp 4230 4236
+ 568 283
spec 4186 4238 4188
spec 4237 4213 4239
= 4187 4238
= 4135 1
imp 4242 4169
spec 110 4187 908
spec 4243 4238 4244
= 1 4216
addS 568 112
law 4247
refl 4238
law 4249
subst 4246 4238 4187 4248 4250
mp 4241 4245 4251
mp 4225 4240 4252
+ 3938 1
= 4254 3938
imp 4255 89
all 4256
imp 4257 89
+ 4151 1
= 4259 4151
imp 4260 89
all 4261
imp 4262 89
= 923 5
imp 4264 89
all 4265
imp 4266 89
+ 4151 5
= 4231 4268
imp 4269 89
all 4270
imp 4271 89
imp 4267 4272
imp 4263 4273
+ 4172 1
= 4275 4172
imp 4276 89
all 4277
imp 4278 89
+ 4172 17
+ 4280 1
+ 4172 5
= 4281 4282
imp 4283 89
all 4284
imp 4285 89
imp 108 4286
imp 4279 4287
all 4288
* 3545 364
+ 4290 1
= 4291 112
imp 4292 89
all 4293
imp 4294 89
+ 4290 17
+ 4296 1
= 4297 135
imp 4298 89
all 4299
imp 4300 89
imp 108 4301
imp 4295 4302
all 4303
all 4304
spec 144 568 908
spec 4305 568 4306
spec 4289 283 4307
spec 4274 561 4308
spec 92 568 908
mp 4258 4309 4310
mp 567 4311 908
mp 4221 4253 4312
mp 4200 4215 4313
+ 2394 1
= 4315 3958
imp 4316 89
all 4317
imp 4318 89
= 4192 2394
imp 4320 89
all 4321
imp 4322 89
= 4206 4155
imp 4324 89
all 4325
imp 4326 89
+ 4155 1
= 4328 5
imp 4329 89
all 4330
imp 4331 89
imp 4332 4210
imp 4327 4333
+ 4172 964
+ 4335 1
= 4336 17
imp 4337 89
all 4338
imp 4339 89
= 4336 5
imp 4341 89
all 4342
imp 4343 89
imp 108 4344
imp 4340 4345
all 4346
spec 125 4213 908
spec 4347 571 4348
spec 4334 572 4349
* 563 168
+ 4351 1
= 4352 2394
imp 4353 89
all 4354
imp 4355 89
= 4192 4351
imp 4357 89
all 4358
imp 4359 89
* 924 283
= 4206 4361
imp 4362 89
all 4363
imp 4364 89
+ 4361 1
= 4366 5
imp 4367 89
all 4368
imp 4369 89
imp 4370 4210
imp 4365 4371
* 561 6
spec 4347 4373 4348
spec 4372 571 4374
= 4213 4373
= 4191 1
imp 4377 4210
spec 110 4213 908
spec 4378 4373 4379
= 1 4351
mulS 561 5
law 4382
refl 4373
law 4384
subst 4381 4373 4213 4383 4385
mp 4376 4380 4386
mp 4360 4375 4387
= 923 563
imp 4389 89
all 4390
imp 4391 89
= 1471 924
imp 4393 89
all 4394
imp 4395 89
= 4366 2546
imp 4397 89
all 4398
imp 4399 89
imp 3029 4400
imp 4396 4401
= 1535 964
imp 4403 89
all 4404
imp 4405 89
* 964 17
+ 4407 1
= 4408 2759
imp 4409 89
all 4410
imp 4411 89
imp 108 4412
imp 4406 4413
all 4414
+ 3545 1
= 4416 112
imp 4417 89
all 4418
imp 4419 89
* 3545 17
+ 4421 1
= 4422 148
imp 4423 89
all 4424
imp 4425 89
imp 108 4426
imp 4420 4427
all 4428
all 4429
spec 157 561 908
spec 4430 561 4431
spec 4415 6 4432
spec 4402 1 4433
spec 92 561 908
mp 4392 4434 4435
mp 186 4436 908
mp 4356 4388 4437
mp 4323 4350 4438
= 572 572
spec 4317 17 908
mp 4440 4441 4074
intro 4442
mp 4319 4439 4443
mp 4196 4314 4444
mp 4150 4190 4445
= 572 569
= 3958 1
imp 4448 4165
spec 110 572 908
spec 4449 569 4450
= 1 3939
refl 569
law 4453
subst 4452 569 364 908 4454
subst 4448 364 569 4455 908
mp 4447 4451 4456
mp 4146 4446 4457
mp 4140 4141 4458
intro 4459
imp 204 89
spec 559 1 908
spec 558 5 4462
mp 4461 4463 908
mp 186 4460 4464
intro 4465
dne 4466
intro 4467
intro 4468
intro 4469
gen 4470
gen 4471
gen 4472
gen 4473
gen 4474
gen 4475
mp 582 4134 4476
intro 4477
imp 843 89
spec 210 1 908
spec 209 5 4480
imp 272 264
spec 206 5 908
spec 4482 1 4483
mp 200 4484 908
mp 204 4481 4485
imp 1066 121
spec 110 5 908
spec 4487 1 4488
subst 843 1 5 908 1171
mp 104 4489 4490
mp 108 908 4491
intro 4492
mp 4479 4486 4493
intro 4494
gen 4495
gen 4496
mp 560 4478 4497
intro 4498
+ 5 317
= 4500 127
spec 3277 317 908
* 5 428
+ 17 4503
= 4504 1
= 25 42
spec 15 5 908
spec 4506 317 4507
subst 4505 318 127 3895 4508
mp 4501 4502 4509
intro 4510
mp 3279 908 4511
intro 4512
gen 4513
mp 321 3887 4514
intro 4515
dne 4516
intro 4517
gen 4518
gen 4519
gen 4520
gen 4521
mp 557 4499 4522
intro 4523
= 7 127
imp 4525 89
all 4526
imp 4527 89
* 6 364
s 4529
* 4530 1
* 3110 17
s 4532
= 4531 4533
imp 4534 89
all 4535
imp 4536 89
imp 4528 4537
all 4538
imp 4539 89
all 4540
imp 204 368
imp 229 4542
all 4543
* 6 512
s 4545
* 4546 1
* 2817 17
s 4548
= 4547 4549
imp 4550 89
all 4551
imp 4552 89
imp 423 4553
all 4554
imp 4555 89
all 4556
imp 4557 89
imp 4544 4558
imp 359 4559
spec 442 17 908
spec 4560 5 4561
mp 493 4562 908
mp 500 4563 908
+ 3115 112
= 5 4565
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
imp 3750 4570
imp 4571 89
imp 699 2696
imp 683 4573
all 4574
all 4575
imp 4576 89
imp 4572 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
s 3889
* 427 364
+ 4584 17
* 4583 4585
+ 364 4586
= 4587 462
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 460 4592
imp 4593 89
* 766 112
s 4595
* 765 519
+ 4597 127
* 4596 4598
+ 519 4599
= 4600 521
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
imp 518 4605
imp 4606 89
imp 528 4607
imp 511 4608
all 4609
all 4610
imp 4611 89
imp 4594 4612
imp 4613 89
s 308
* 302 127
+ 4616 5
* 4615 4617
+ 127 4618
spec 4580 4619 908
= 25 427
imp 4621 89
all 4622
imp 4623 89
imp 121 3460
spec 175 5 908
spec 4625 302 4626
= 128 427
imp 4628 89
all 4629
imp 4630 89
= 25 127
imp 4632 89
all 4633
imp 4634 89
= 113 364
imp 4636 89
all 4637
imp 4638 89
imp 2450 121
imp 4639 4640
= 128 17
imp 4642 89
all 4643
imp 4644 89
imp 108 635
imp 4645 4646
all 4647
spec 125 5 908
spec 4648 112 4649
spec 4641 302 4650
mp 4635 4651 908
* 51 127
+ 4653 1
= 4654 427
imp 4655 89
all 4656
imp 4657 89
= 128 4653
imp 4659 89
all 4660
imp 4661 89
* 51 364
= 913 4663
imp 4664 89
all 4665
imp 4666 89
+ 4663 1
= 4668 5
imp 4669 89
all 4670
imp 4671 89
imp 4672 2450
imp 4667 4673
= 918 17
imp 4675 89
all 4676
imp 4677 89
imp 108 1796
imp 4678 4679
all 4680
* 51 112
spec 125 112 908
spec 4681 4682 4683
spec 4674 302 4684
= 112 4682
imp 1439 2450
spec 110 112 908
spec 4687 4682 4688
= 1 4653
spec 56 112 908
refl 4682
law 4692
subst 4690 4682 112 4691 4693
mp 4686 4689 4694
mp 4662 4685 4695
= 128 127
imp 4697 89
all 4698
imp 4699 89
= 216 283
imp 4701 89
all 4702
imp 4703 89
= 216 561
imp 4705 89
all 4706
imp 4707 89
= 4668 568
imp 4709 89
all 4710
imp 4711 89
imp 2450 4712
imp 4708 4713
= 216 563
imp 4715 89
all 4716
imp 4717 89
* 51 17
+ 4719 1
= 4720 2394
imp 4721 89
all 4722
imp 4723 89
imp 108 4724
imp 4718 4725
all 4726
= 4720 148
imp 4728 89
all 4729
imp 4730 89
imp 108 4731
imp 493 4732
all 4733
all 4734
spec 157 51 908
spec 4735 168 4736
spec 4727 112 4737
spec 4714 112 4738
spec 220 17 908
mp 4704 4739 4740
spec 92 112 908
mp 4700 4741 4742
mp 4658 4696 4743
mp 4631 4652 4744
mp 4624 4627 4745
mp 460 908 4746
* 1 4617
+ 4748 127
* 4749 303
+ 4750 5
= 4619 4751
spec 4589 4749 908
s 470
* 4754 4585
+ 364 4755
* 1 4585
+ 4757 364
* 4758 428
+ 4759 17
= 4756 4760
s 3751
* 3109 512
+ 4763 5
* 4762 4764
+ 512 4765
* 1 4764
+ 4767 512
* 4768 3110
+ 4769 5
= 4766 4770
all 4771
s 3774
* 765 17
+ 4774 5
* 4773 4775
+ 17 4776
* 1 4775
+ 4778 17
* 4779 766
+ 4780 5
= 4777 4781
all 4782
all 4783
spec 455 302 908
spec 4784 127 4785
spec 4772 5 4786
spec 4761 1 4787
mp 4752 4753 4788
intro 4789
mp 4591 4747 4790
intro 4791
mp 4594 908 4792
= 3829 4599
imp 4794 89
all 4795
imp 4796 89
= 690 3201
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
imp 3199 4802
imp 4803 89
* 3195 1
= 4805 5
imp 4806 89
all 4807
imp 4808 89
+ 690 5
= 4810 3201
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
imp 3199 4815
imp 4816 89
imp 4809 4817
imp 4804 4818
+ 4763 112
* 4533 4820
* 561 690
s 4822
= 169 4823
imp 4824 89
all 4825
imp 4826 89
* 1 4823
+ 4828 17
= 723 4829
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
imp 4827 4834
imp 4835 89
* 4823 1
= 4837 5
imp 4838 89
all 4839
imp 4840 89
+ 723 5
= 4842 4829
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
imp 4827 4847
imp 4848 89
imp 4841 4849
imp 4836 4850
all 4851
* 855 1
= 4853 5
imp 4854 89
all 4855
imp 4856 89
+ 860 5
= 4858 862
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
imp 859 4863
imp 4864 89
imp 4857 4865
imp 869 4866
all 4867
all 4868
= 784 462
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
imp 460 4874
imp 4875 89
+ 784 5
= 4877 462
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
imp 460 4882
imp 4883 89
imp 474 4884
imp 4876 4885
all 4886
all 4887
all 4888
spec 488 512 908
spec 4889 364 4890
spec 4869 5 4891
spec 4852 1 4892
spec 4819 4821 4893
mp 528 4894 908
= 3829 4596
imp 4896 89
all 4897
imp 4898 89
* 941 127
s 4900
= 4805 4901
imp 4902 89
all 4903
imp 4904 89
* 4901 5
= 4805 4906
imp 4907 89
all 4908
imp 4909 89
imp 4905 4910
= 4837 17
imp 4912 89
all 4913
imp 4914 89
= 4837 69
imp 4916 89
all 4917
imp 4918 89
imp 4915 4919
all 4920
spec 249 4530 908
spec 4921 4533 4922
spec 4911 4820 4923
= 7 512
imp 4925 89
all 4926
imp 4927 89
* 6 519
s 4929
* 4930 1
= 4931 4901
imp 4932 89
all 4933
imp 4934 89
imp 4928 4935
spec 4936 5 908
mp 511 4937 908
mp 4899 4924 4938
mp 4797 4895 4939
intro 4940
intro 4941
gen 4942
gen 4943
mp 4611 4793 4944
intro 4945
mp 4614 4620 4946
intro 4947
mp 4582 908 4948
intro 4949
gen 4950
mp 4541 4564 4951
intro 4952
dne 4953
intro 4954
intro 4955
intro 4956
gen 4957
gen 4958
gen 4959
gen 4960
mp 552 4524 4961
intro 4962
mp 460 908 908
intro 4964
intro 4965
mp 468 908 4966
intro 4967
dne 4968
mp 460 908 4969
mp 466 908 908
intro 4971
intro 4972
mp 468 908 4973
intro 4974
dne 4975
+ 512 17
= 4977 4565
imp 4978 89
all 4979
imp 4980 89
= 3751 17
imp 4982 89
all 4983
+ 519 112
+ 771 127
= 4985 4986
imp 4987 89
all 4988
imp 4989 89
* 8 3110
+ 4991 112
= 4977 4992
spec 4988 8 908
* 18 766
+ 4995 127
= 2750 4996
* 5 3110
+ 4998 112
= 1 519
refl 512
law 5001
subst 5000 512 4999 908 5002
* 17 766
+ 5004 127
+ 5005 1
= 5006 4996
* 766 5
= 1 5008
refl 3751
law 5010
subst 5009 3751 17 908 5011
subst 1444 17 3751 5012 1682
+ 5005 5008
= 5014 1
* 5 1957
+ 1971 112
+ 5016 5017
+ 5 5018
+ 1959 5019
+ 1958 5020
+ 1 5021
= 1 4996
= 4996 1
+ 5016 1971
+ 5 5025
+ 1959 5026
+ 1958 5027
+ 1 5028
+ 5029 112
* 17 1960
* 17 512
+ 5031 5032
+ 17 5033
+ 1979 5034
+ 1980 5035
+ 5 5036
+ 5037 127
= 5038 1
+ 5028 112
+ 1 5040
+ 5036 127
+ 5 5042
= 5043 8
= 5042 1
+ 5027 112
+ 1958 5046
+ 5035 127
+ 1980 5048
= 5049 1981
= 5048 1
+ 5026 112
+ 1959 5052
+ 5034 127
+ 1979 5054
= 5055 1983
= 5054 1
+ 5025 112
+ 5 5058
+ 5033 127
+ 17 5060
= 5061 25
+ 5033 1
+ 5032 1
+ 5031 5064
= 5063 5065
* 512 519
* 112 5067
+ 5068 5
+ 5069 1
+ 5068 8
= 5070 5071
all 5072
spec 23 5016 908
spec 5073 1971 5074
spec 5066 112 5075
refl 5059
law 5077
subst 5062 5058 5018 5076 5078
+ 5034 1
+ 17 5063
= 5080 5081
+ 112 8
= 159 5083
all 5084
spec 23 5 908
spec 5085 5025 5086
spec 5082 112 5087
subst 5057 5059 5019 5079 5088
refl 5053
law 5090
subst 5056 5052 5019 5089 5091
+ 5035 1
+ 1979 5080
= 5093 5094
+ 1986 5
+ 5096 1
= 5097 1987
all 5098
spec 23 1959 908
spec 5099 5026 5100
spec 5095 112 5101
subst 5051 5053 5020 5092 5102
refl 5047
law 5104
subst 5050 5046 5020 5103 5105
+ 5036 1
+ 1980 5093
= 5107 5108
* 17 5067
+ 5110 5
+ 5111 1
+ 5110 8
= 5112 5113
all 5114
spec 23 1958 908
spec 5115 5027 5116
spec 5109 112 5117
subst 5045 5047 5021 5106 5118
refl 5041
law 5120
subst 5044 5040 5021 5119 5121
+ 5037 1
+ 5 5107
= 5123 5124
spec 23 1 908
spec 22 5028 5126
spec 5125 112 5127
subst 5039 5041 5022 5122 5128
= 4996 3926
= 4995 1
+ 1957 364
+ 51 5132
* 13 5133
+ 5 17
+ 1960 512
+ 51 5136
* 5135 5137
= 5138 1
+ 1958 1959
+ 1 5140
+ 5141 5026
+ 1980 1979
+ 5 5143
+ 5144 5034
= 5145 1
+ 5140 5026
+ 1 5147
+ 5143 5034
+ 5 5149
= 5150 8
+ 5143 1
= 5152 1984
spec 5115 1959 5116
spec 5153 5026 5154
refl 5148
law 5156
subst 5151 5147 5028 5155 5157
+ 5144 1
+ 5 5152
= 5159 5160
spec 22 5140 5126
spec 5161 5026 5162
subst 5146 5148 5029 5158 5163
* 1 5133
* 5 5133
+ 5165 5166
* 5 5137
* 17 5137
+ 5168 5169
= 5170 1
+ 5141 5166
+ 5144 5169
= 5173 5159
= 5169 1
* 5 5132
+ 2118 5176
* 17 5136
+ 1068 5178
= 5179 1
+ 5 5176
+ 17 5178
= 5182 25
+ 1960 1
* 17 5184
+ 5031 70
= 5185 5186
* 112 8
+ 148 238
= 5188 5189
all 5190
spec 74 5 908
spec 5191 1957 5192
spec 5187 364 5193
refl 5181
law 5195
subst 5183 5176 5025 5194 5196
+ 1 5178
= 5179 5198
spec 53 5 908
refl 5177
law 5201
subst 5199 2118 5 5200 5202
subst 5180 5181 5026 5197 5203
* 17 216
+ 1068 70
= 5205 5206
spec 5191 51 5192
spec 5207 5132 5208
subst 5175 5177 5026 5204 5209
refl 5172
law 5211
subst 5174 5166 5026 5210 5212
+ 1 5169
= 5170 5214
= 5168 1
* 1 5132
+ 52 5217
* 5 5136
+ 2118 5219
= 5220 1
+ 1 5217
+ 5 5219
= 5223 8
* 5 5184
+ 1980 59
= 5225 5226
spec 73 1957 2128
spec 5227 364 5228
refl 5222
law 5230
subst 5224 5217 5140 5229 5231
+ 1 5219
= 5220 5233
refl 5218
law 5235
subst 5234 52 1 2136 5236
subst 5221 5222 5141 5232 5237
spec 2143 5132 2144
subst 5216 5218 5141 5238 5239
refl 5167
law 5241
subst 5215 5165 5141 5240 5242
subst 5171 5172 5142 5213 5243
* 5135 1
+ 59 70
= 5245 5246
spec 80 1 908
spec 79 5 5248
spec 5247 5133 5249
subst 5139 5167 5142 5244 5250
subst 5139 5142 5029 5164 5251
* 13 3110
* 5135 766
= 5254 5245
= 766 1
+ 5132 51
+ 5136 51
= 5258 1
+ 51 364
+ 1957 5260
+ 1960 216
+ 51 5184
= 5262 5263
+ 5067 8
+ 5067 1
+ 5 5266
= 5265 5267
all 5268
spec 34 1957 908
spec 5269 51 5270
spec 5264 364 5271
+ 364 51
+ 1957 5273
+ 1960 2164
= 5275 5184
+ 1 512
= 918 5277
spec 15 364 908
spec 5278 51 5279
refl 5274
law 5281
subst 5276 5273 5260 5280 5282
+ 5136 1
+ 1960 918
= 5284 5285
+ 5067 5
+ 5287 1
= 5288 5265
all 5289
spec 23 1957 908
spec 5290 364 5291
spec 5286 51 5292
subst 5259 5274 5261 5283 5293
subst 5259 5261 5133 5272 5294
s 5132
= 1 5258
+ 5132 0
s 5298
+ 5136 0
s 5300
= 5301 193
add0 5132
law 5303
refl 5299
law 5305
subst 5302 5298 5132 5304 5306
addS 5132 0
law 5308
subst 5259 5299 5296 5307 5309
refl 5257
law 5311
subst 5297 5257 5296 5310 5312
= 766 193
= 765 1
+ 51 127
* 5316 364
* 5260 512
= 5318 1
+ 364 1957
spec 5278 1957 5279
+ 4663 1957
+ 735 1960
+ 1 1960
= 5323 5324
spec 56 364 908
refl 5322
law 5327
subst 5325 4663 364 5326 5328
* 5260 1
+ 55 1440
= 5330 5331
+ 51 5
* 5333 1
+ 55 59
= 5334 5335
all 5336
spec 80 51 908
spec 5337 127 5338
spec 5332 364 5339
subst 5319 5322 5320 5329 5340
subst 5319 5320 5132 5321 5341
= 765 1967
= 563 1
+ 127 51
= 913 3930
spec 15 127 908
spec 5346 51 5347
= 1 5273
= 5273 1
+ 127 0
s 5351
+ 364 0
s 5353
= 5354 193
add0 127
law 5356
refl 5352
law 5358
subst 5355 5351 127 5357 5359
addS 127 0
law 5361
subst 5350 5352 561 5360 5362
refl 5345
law 5364
subst 5349 5345 561 5363 5365
subst 5344 5345 5316 5348 5366
refl 3109
law 5368
subst 5343 561 5316 5367 5369
subst 5315 5317 5132 5342 5370
refl 3110
law 5372
subst 5314 3109 5132 5371 5373
subst 5256 5296 5257 5313 5374
subst 5256 5257 5133 5295 5375
refl 5253
law 5377
subst 5255 3110 5133 5376 5378
= 4995 771
spec 4506 1 4507
refl 4991
law 5382
subst 5380 8 13 5381 5383
subst 5131 5253 5134 5379 5384
subst 5131 5134 5029 5252 5385
refl 4992
law 5387
subst 5130 4991 5029 5386 5388
subst 5024 5030 5022 5129 5389
subst 5023 4992 5022 5390 5388
+ 5019 5141
+ 5032 127
+ 5031 5393
+ 17 5394
+ 5395 5144
= 5396 1
+ 1959 5018
+ 1958 5398
+ 1 5399
+ 5 5400
+ 1979 5394
+ 1980 5402
+ 5 5403
+ 17 5404
= 5405 1
+ 5 5399
+ 1 5407
+ 17 5403
+ 5 5409
= 5410 8
= 5409 1
+ 5 5398
+ 1958 5413
+ 17 5402
+ 1980 5415
= 5416 1981
+ 17 1983
+ 1979 25
= 5418 5419
+ 5 113
= 5083 5421
all 5422
spec 34 5 908
spec 5423 1959 5424
spec 5420 5018 5425
refl 5414
law 5427
subst 5417 5413 5020 5426 5428
+ 17 1981
+ 1980 25
= 5430 5431
spec 5423 1958 5424
spec 5432 5398 5433
subst 5412 5414 5021 5429 5434
refl 5408
law 5436
subst 5411 5407 5021 5435 5437
spec 5423 1 5424
spec 32 5399 5439
subst 5406 5408 5022 5438 5440
+ 5018 5141
+ 5 5442
+ 5394 5144
+ 17 5444
= 5445 25
= 5444 1
+ 1959 5017
+ 1958 5448
+ 1 5449
+ 5016 5450
+ 1979 5393
+ 1980 5452
+ 5 5453
+ 5031 5454
= 5455 1
+ 5016 5449
+ 1 5457
+ 5031 5453
+ 5 5459
= 5460 8
= 5459 1
+ 5016 5448
+ 1958 5463
+ 5031 5452
+ 1980 5465
= 5466 1981
+ 5031 1983
+ 5031 1
+ 1979 5469
= 5468 5470
+ 5068 1
+ 5 5472
= 5071 5473
all 5474
spec 34 5016 908
spec 5475 1959 5476
spec 5471 5017 5477
refl 5464
law 5479
subst 5467 5463 5398 5478 5480
+ 5031 1981
+ 1980 5469
= 5482 5483
spec 5475 1958 5476
spec 5484 5448 5485
subst 5462 5464 5399 5481 5486
refl 5458
law 5488
subst 5461 5457 5399 5487 5489
+ 5031 8
+ 5 5469
= 5491 5492
spec 5475 1 5476
spec 5493 5449 5494
subst 5456 5458 5400 5490 5495
+ 5017 5141
+ 5016 5497
+ 5393 5144
+ 5031 5499
= 5500 5469
= 5499 1
+ 1959 112
+ 1958 5503
+ 1 5504
+ 1971 5505
+ 1979 127
+ 1980 5507
+ 5 5508
+ 5032 5509
= 5510 1
+ 1971 5504
+ 1 5512
+ 5032 5508
+ 5 5514
= 5515 8
= 5514 1
+ 1971 5503
+ 1958 5518
+ 5032 5507
+ 1980 5520
= 5521 1981
+ 5032 1983
+ 1979 5064
= 5523 5524
* 112 519
+ 5526 8
+ 5526 1
+ 5 5528
= 5527 5529
all 5530
spec 34 1971 908
spec 5531 1959 5532
spec 5525 112 5533
refl 5519
law 5535
subst 5522 5518 5448 5534 5536
+ 5032 1981
+ 1980 5064
= 5538 5539
spec 5531 1958 5532
spec 5540 5503 5541
subst 5517 5519 5449 5537 5542
refl 5513
law 5544
subst 5516 5512 5449 5543 5545
+ 5032 8
+ 5 5064
= 5547 5548
spec 5531 1 5532
spec 5549 5504 5550
subst 5511 5513 5450 5546 5551
+ 112 5141
+ 1971 5553
+ 127 5144
+ 5032 5555
= 5556 5064
= 5555 1
+ 112 5140
+ 1 5559
+ 127 5143
+ 5 5561
= 5562 8
= 5561 1
+ 112 1959
+ 1958 5565
+ 127 1979
+ 1980 5567
= 5568 1981
= 128 3926
spec 15 112 908
spec 5570 1959 5571
refl 5566
law 5573
subst 5569 5565 5503 5572 5574
+ 127 1981
+ 1980 128
= 5576 5577
+ 364 8
+ 5 913
= 5579 5580
all 5581
spec 34 112 908
spec 5582 1958 5583
spec 5578 1959 5584
subst 5564 5566 5504 5575 5585
refl 5560
law 5587
subst 5563 5559 5504 5586 5588
+ 127 8
+ 5 128
= 5590 5591
spec 5582 1 5583
spec 5592 5140 5593
subst 5558 5560 5505 5589 5594
refl 5554
law 5596
subst 5557 5553 5505 5595 5597
+ 5393 1
+ 5032 128
= 5599 5600
+ 5526 5
+ 5602 1
= 5603 5527
all 5604
spec 23 1971 908
spec 5605 112 5606
spec 5601 5141 5607
subst 5502 5554 5506 5598 5608
subst 5502 5506 5450 5552 5609
refl 5498
law 5611
subst 5501 5497 5450 5610 5612
+ 5394 1
+ 5031 5599
= 5614 5615
spec 5073 5017 5074
spec 5616 5141 5617
subst 5447 5498 5451 5613 5618
subst 5447 5451 5400 5496 5619
refl 5443
law 5621
subst 5446 5442 5400 5620 5622
+ 5395 1
+ 17 5614
= 5624 5625
spec 5085 5018 5086
spec 5626 5141 5627
subst 5397 5443 5401 5623 5628
subst 5397 5401 5022 5441 5629
+ 5019 3751
+ 5395 5008
= 5632 5624
= 5008 1
* 5133 1
* 5137 5
= 5636 1
* 5132 1
+ 55 5638
* 51 5
* 5136 5
+ 5640 5641
= 5642 1
+ 1 5638
+ 5 5641
= 5645 8
= 5641 1
* 1957 1
+ 5648 1440
* 1960 5
+ 5650 1441
= 5651 1
+ 1958 1440
+ 1980 1441
= 5654 1981
refl 5653
law 5656
subst 5655 1440 1959 2028 5657
+ 1 1441
= 5651 5659
= 5650 1
* 127 1959
* 364 1979
= 5663 1
* 1966 364
* 1971 1
* 5 1440
= 5666 5667
spec 85 127 2019
spec 5668 364 5669
* 127 1
* 5671 364
* 364 5
* 5673 512
= 5674 1967
= 1440 1959
spec 66 127 908
spec 5676 1 5677
refl 5672
law 5679
subst 5675 5671 1966 5678 5680
= 1 5674
* 5673 1
* 364 59
= 5683 5684
all 2035
spec 86 127 908
spec 5686 1 5687
spec 5685 364 5688
subst 5682 5672 5662 5689 5680
subst 5664 5672 5665 5681 5690
subst 5664 5665 1958 5670 5691
* 127 1440
* 364 1441
= 5694 1440
refl 5693
law 5696
subst 5695 1440 1959 2028 5697
* 1960 1
* 364 1442
= 5699 5700
spec 5686 364 5687
spec 5701 1 5702
subst 5661 5693 5662 5698 5703
subst 5661 5662 1958 5692 5704
refl 5649
law 5706
subst 5660 5648 1958 5705 5707
subst 5652 5653 5140 5658 5708
* 5136 1
+ 5699 1442
= 5710 5711
* 5287 1
* 5067 1
+ 5714 59
= 5713 5715
all 5716
spec 80 1957 908
spec 5717 364 5718
spec 5712 1 5719
subst 5647 5649 5140 5709 5720
refl 5644
law 5722
subst 5646 5638 5140 5721 5723
+ 1 5641
= 5642 5725
spec 56 1 908
refl 5639
law 5728
subst 5726 55 1 5727 5729
subst 5643 5644 5141 5724 5730
* 5137 1
+ 55 5710
= 5732 5733
spec 5337 5132 5338
spec 5734 1 5735
subst 5637 5639 5141 5731 5736
= 5008 64
subst 5738 3110 5133 5376 5011
subst 5634 5635 5141 5737 5739
refl 5631
law 5741
subst 5633 3751 5141 5740 5742
+ 1 5008
= 5014 5744
= 5005 1
= 5005 3926
= 5004 1
= 5004 70
refl 4998
law 5750
subst 5749 3110 5133 5376 5751
subst 5748 5166 5026 5210 5752
refl 4999
law 5754
subst 5747 4998 5026 5753 5755
subst 5746 5052 5019 5089 5756
+ 4999 3751
refl 5758
law 5759
subst 5745 4999 5019 5757 5760
subst 5015 5631 5392 5743 5761
subst 5015 5392 5022 5630 5762
subst 5015 5022 4992 5391 5763
subst 5007 3751 17 5013 5764
subst 4997 4999 512 5003 5765
mp 4993 4994 5766
intro 5767
mp 4990 908 5768
intro 5769
gen 5770
mp 4984 908 5771
intro 5772
dne 5773
mp 4981 908 5774
intro 5775
gen 5776
mp 465 4976 5777
intro 5778
dne 5779
mp 479 4970 5780
intro 5781
intro 5782
intro 5783
gen 5784
gen 5785
gen 5786
gen 5787
gen 5788
mp 489 4963 5789
intro 5790
* 127 112
+ 5792 17
* 666 5793
+ 112 5794
= 5795 1
* 5 112
* 1 5797
* 17 112
* 1 5799
* 112 112
* 17 5801
* 1 5802
+ 17 5799
+ 5 5804
+ 5803 5805
+ 5800 5806
+ 5798 5807
+ 64 5808
* 5 5793
+ 5810 112
* 5811 561
+ 5812 17
= 1 5813
= 5813 1
+ 5803 5804
+ 5800 5816
+ 5798 5817
+ 64 5818
+ 5819 5
* 5 17
* 17 127
* 5 5822
* 112 127
* 5 5824
* 127 127
* 112 5826
* 5 5827
+ 112 5824
+ 5828 5829
+ 5825 5830
+ 5823 5831
+ 5821 5832
+ 5833 17
= 5834 1
+ 5818 5
+ 64 5836
+ 5832 17
+ 5821 5838
+ 5821 1
= 5839 5840
= 5838 1
+ 5817 5
+ 5798 5843
+ 5831 17
+ 5823 5845
+ 5823 1
= 5846 5847
= 5845 1
+ 5816 5
+ 5800 5850
+ 5830 17
+ 5825 5852
+ 5825 1
= 5853 5854
= 5852 1
+ 5804 5
+ 5803 5857
+ 5829 17
+ 5828 5859
+ 5828 1
= 5860 5861
= 5859 1
+ 5 5799
+ 17 5864
+ 112 25
+ 17 113
= 5866 5867
all 5592
spec 34 17 908
spec 5869 5 5870
spec 5868 5799 5871
+ 5799 5
+ 17 5873
+ 5824 17
+ 112 5875
= 5876 113
+ 5824 1
+ 1 5824
= 5878 5879
spec 15 5799 908
spec 5880 5 5881
refl 5874
law 5883
subst 5877 5873 5864 5882 5884
+ 5829 1
+ 112 5878
= 5886 5887
+ 2534 1
= 5889 5590
all 5890
spec 23 17 908
spec 5891 5799 5892
spec 5888 5 5893
subst 5863 5874 5865 5885 5894
subst 5863 5865 5805 5872 5895
refl 5858
law 5897
subst 5862 5857 5805 5896 5898
+ 5830 1
+ 5828 5886
= 5900 5901
* 364 364
* 127 5903
* 17 5904
+ 5905 5
+ 5906 1
+ 5905 8
= 5907 5908
all 5909
spec 23 5803 908
spec 5910 5804 5911
spec 5902 5 5912
subst 5856 5858 5806 5899 5913
refl 5851
law 5915
subst 5855 5850 5806 5914 5916
+ 5831 1
+ 5825 5900
= 5918 5919
* 17 1957
+ 5921 5
+ 5922 1
+ 5921 8
= 5923 5924
all 5925
spec 23 5800 908
spec 5926 5816 5927
spec 5920 5 5928
subst 5849 5851 5807 5917 5929
refl 5844
law 5931
subst 5848 5843 5807 5930 5932
+ 5832 1
+ 5823 5918
= 5934 5935
* 112 364
* 17 5937
+ 5938 5
+ 5939 1
+ 5938 8
= 5940 5941
all 5942
spec 23 5798 908
spec 5943 5817 5944
spec 5936 5 5945
subst 5842 5844 5808 5933 5946
refl 5837
law 5948
subst 5841 5836 5808 5947 5949
+ 5833 1
+ 5821 5934
= 5951 5952
+ 5873 1
+ 5799 8
= 5954 5955
all 5956
spec 23 64 908
spec 5957 5818 5958
spec 5953 5 5959
subst 5835 5837 5809 5950 5960
= 5813 42
= 5812 1
+ 5800 17
+ 64 5964
+ 51 112
* 5965 5966
+ 5825 112
+ 5821 5968
* 5969 5316
= 5970 1
+ 64 5798
+ 5972 5817
+ 5821 5823
+ 5974 1
+ 5821 5847
= 5975 5976
spec 5957 5798 5958
spec 5977 5817 5978
* 64 5966
* 5964 5966
+ 5980 5981
* 5821 5316
* 5968 5316
+ 5983 5984
= 5985 1
+ 5972 5981
+ 5974 5984
= 5988 5975
= 5984 1
+ 5800 5803
+ 5991 5804
+ 5825 5828
+ 5993 1
+ 5825 5861
= 5994 5995
spec 5926 5803 5927
spec 5996 5804 5997
* 5800 5966
* 17 5966
+ 5999 6000
* 5825 5316
* 112 5316
+ 6002 6003
= 6004 1
+ 5991 6000
+ 5993 6003
= 6007 5994
= 6003 1
+ 1068 5799
+ 1069 5824
= 6011 5879
refl 6010
law 6013
subst 6012 1068 17 1177 6014
* 112 216
+ 1069 238
= 6016 6017
* 127 8
+ 1366 5671
= 6019 6020
all 6021
spec 74 17 908
spec 6022 51 6023
spec 6018 112 6024
subst 6009 6010 5804 6015 6025
refl 6006
law 6027
subst 6008 6000 5804 6026 6028
+ 1 6003
= 6004 6030
= 6002 1
* 5800 51
* 5800 112
+ 6033 6034
* 5825 51
* 5825 127
+ 6036 6037
= 6038 1
+ 5800 6034
+ 5825 6037
= 6041 5854
= 6037 1
* 5799 112
* 1 6044
* 5824 127
* 5 6046
= 6047 59
* 5824 1
* 112 5671
= 6049 6050
* 1366 1
* 127 59
= 6052 6053
all 6054
spec 86 17 908
spec 6055 112 6056
spec 6051 112 6057
refl 6045
law 6059
subst 6048 6044 5802 6058 6060
* 5825 1
* 5 6049
= 6062 6063
spec 85 5799 2019
spec 6064 112 6065
subst 6043 6045 5803 6061 6066
refl 6040
law 6068
subst 6042 6034 5803 6067 6069
+ 1 6037
= 6038 6071
spec 53 5800 908
refl 6035
law 6074
subst 6072 6033 5800 6073 6075
subst 6039 6040 5991 6070 6076
* 5825 216
+ 6036 6062
= 6078 6079
* 5921 8
* 5921 5
* 5921 1
+ 6082 6083
= 6081 6084
all 6085
spec 74 5800 908
spec 6086 51 6087
spec 6080 112 6088
subst 6032 6035 5991 6077 6089
refl 6001
law 6091
subst 6031 5999 5991 6090 6092
subst 6005 6006 5992 6029 6093
* 5968 1
+ 6062 238
= 6095 6096
* 5922 1
+ 6083 59
= 6098 6099
all 6100
spec 80 5800 908
spec 6101 17 6102
spec 6097 5966 6103
subst 5990 6001 5992 6094 6104
subst 5990 5992 5817 5998 6105
refl 5987
law 6107
subst 5989 5981 5817 6106 6108
+ 1 5984
= 5985 6110
= 5983 1
* 64 51
* 64 112
+ 6113 6114
* 5821 51
* 5821 127
+ 6116 6117
= 6118 1
+ 64 6114
+ 5821 6117
= 6121 5840
* 5821 1
* 5 70
= 6123 6124
spec 85 5 2019
spec 6125 112 6126
refl 6120
law 6128
subst 6122 6114 5798 6127 6129
+ 1 6117
= 6118 6131
spec 53 64 908
refl 6115
law 6134
subst 6132 6113 64 6133 6135
subst 6119 6120 5972 6130 6136
* 5821 216
+ 6116 6123
= 6138 6139
* 5799 8
* 5799 5
* 5799 1
+ 6142 6143
= 6141 6144
all 6145
spec 74 64 908
spec 6146 51 6147
spec 6140 112 6148
subst 6112 6115 5972 6137 6149
refl 5982
law 6151
subst 6111 5980 5972 6150 6152
subst 5986 5987 5973 6109 6153
* 5969 1
+ 6123 6095
= 6155 6156
* 5873 1
+ 6143 59
= 6158 6159
all 6160
spec 80 64 908
spec 6161 5964 6162
spec 6157 5966 6163
subst 5971 5982 5973 6154 6164
subst 5971 5973 5819 5979 6165
* 5965 283
* 5969 561
= 6168 6155
= 561 1
+ 112 51
spec 5570 51 5571
= 1 5345
= 5345 1
+ 112 0
s 6175
= 5352 193
add0 112
law 6178
refl 6176
law 6180
subst 6177 6175 112 6179 6181
addS 112 0
law 6183
subst 6174 6176 283 6182 6184
refl 6171
law 6186
subst 6173 6171 283 6185 6187
subst 6170 6171 5966 6172 6188
refl 6167
law 6190
subst 6169 283 5966 6189 6191
* 1 561
= 5812 6193
= 5811 1
+ 64 5800
+ 6196 17
+ 5821 5825
+ 6198 1
+ 5821 5854
= 6199 6200
spec 5957 5800 5958
spec 6201 17 6202
= 5811 2750
= 5810 1
* 1 5864
* 5 25
+ 5821 59
= 6207 6208
spec 73 5 2128
spec 6209 5799 6210
= 5810 59
= 5793 1
= 5793 42
= 5671 1966
spec 66 112 908
spec 6215 17 6216
refl 445
law 6218
subst 6214 348 5799 6217 6219
subst 6213 5873 5864 5882 6220
refl 448
law 6222
subst 6212 445 5864 6221 6223
subst 6205 6206 6196 6211 6224
refl 449
law 6226
subst 6204 448 6196 6225 6227
subst 6195 6197 5965 6203 6228
refl 450
law 6230
subst 6194 449 5965 6229 6231
subst 5963 6167 5967 6192 6232
subst 5963 5967 5819 6166 6233
refl 451
law 6235
subst 5962 450 5819 6234 6236
subst 5815 5820 5809 5961 6237
subst 5814 451 5809 6238 6236
+ 5803 5864
+ 5800 6240
+ 5798 6241
+ 64 6242
+ 17 6243
+ 17 5824
+ 5828 6245
+ 5825 6246
+ 5823 6247
+ 5821 6248
+ 112 6249
= 6250 1
+ 17 6242
+ 64 6252
+ 112 6248
+ 5821 6254
= 6255 5840
= 6254 1
+ 17 6241
+ 5798 6258
+ 112 6247
+ 5823 6260
= 6261 5847
= 6260 1
+ 17 6240
+ 5800 6264
+ 112 6246
+ 5825 6266
= 6267 5854
= 6266 1
+ 5803 5865
+ 112 6245
+ 5828 6271
= 6272 5861
refl 6270
law 6274
subst 6273 5865 5805 5872 6275
+ 112 5861
+ 5828 113
= 6277 6278
spec 5869 5803 5870
spec 6279 5864 6280
subst 6269 6270 5806 6276 6281
refl 6265
law 6283
subst 6268 6264 5806 6282 6284
+ 112 5854
+ 5825 113
= 6286 6287
spec 5869 5800 5870
spec 6288 6240 6289
subst 6263 6265 5807 6285 6290
refl 6259
law 6292
subst 6262 6258 5807 6291 6293
+ 112 5847
+ 5823 113
= 6295 6296
spec 5869 5798 5870
spec 6297 6241 6298
subst 6257 6259 5808 6294 6299
refl 6253
law 6301
subst 6256 6252 5808 6300 6302
+ 112 5840
+ 5821 113
= 6304 6305
spec 5869 64 5870
spec 6306 6242 6307
subst 6251 6253 5809 6303 6308
= 5795 113
= 5794 1
* 1 112
+ 1 6312
+ 51 6313
* 6314 5864
* 5 127
+ 5 6316
+ 51 6317
* 6318 6245
= 6319 1
+ 5798 5991
+ 64 6321
+ 5864 6322
+ 5823 5993
+ 5821 6324
+ 6245 6325
= 6326 1
+ 5803 5799
+ 5800 6328
+ 5798 6329
+ 64 6330
+ 5 6331
+ 5828 5824
+ 5825 6333
+ 5823 6334
+ 5821 6335
+ 17 6336
= 6337 1
+ 5 6330
+ 64 6339
+ 17 6335
+ 5821 6341
= 6342 5840
= 6341 1
+ 5 6329
+ 5798 6345
+ 17 6334
+ 5823 6347
= 6348 5847
= 6347 1
+ 5 6328
+ 5800 6351
+ 17 6333
+ 5825 6353
= 6354 5854
+ 17 5861
+ 5828 25
= 6356 6357
spec 5423 5803 5424
spec 6358 5799 6359
refl 6352
law 6361
subst 6355 6351 6240 6360 6362
+ 17 5854
+ 5825 25
= 6364 6365
spec 5423 5800 5424
spec 6366 6328 6367
subst 6350 6352 6241 6363 6368
refl 6346
law 6370
subst 6349 6345 6241 6369 6371
+ 17 5847
+ 5823 25
= 6373 6374
spec 5423 5798 5424
spec 6375 6329 6376
subst 6344 6346 6242 6372 6377
refl 6340
law 6379
subst 6343 6339 6242 6378 6380
+ 17 5840
+ 5821 25
= 6382 6383
spec 5423 64 5424
spec 6384 6330 6385
subst 6338 6340 6243 6381 6386
+ 5799 6322
+ 5 6388
+ 5824 6325
+ 17 6390
= 6391 25
= 6390 1
+ 5799 6321
+ 64 6394
+ 5824 6324
+ 5821 6396
= 6397 5840
= 6396 1
+ 5799 5991
+ 5798 6400
+ 5824 5993
+ 5823 6402
= 6403 5847
= 6402 1
+ 5799 5803
+ 5800 6406
+ 5824 5828
+ 5825 6408
= 6409 5854
spec 5880 5803 5881
refl 6407
law 6412
subst 6410 6406 6328 6411 6413
+ 5824 5854
+ 5825 5878
= 6415 6416
+ 1957 8
+ 1957 1
+ 5 6419
= 6418 6420
all 6421
spec 34 5799 908
spec 6422 5800 6423
spec 6417 5803 6424
subst 6405 6407 6329 6414 6425
refl 6401
law 6427
subst 6404 6400 6329 6426 6428
+ 5824 5847
+ 5823 5878
= 6430 6431
spec 6422 5798 6423
spec 6432 5991 6433
subst 6399 6401 6330 6429 6434
refl 6395
law 6436
subst 6398 6394 6330 6435 6437
+ 5824 5840
+ 5821 5878
= 6439 6440
spec 6422 64 6423
spec 6441 6321 6442
subst 6393 6395 6331 6438 6443
refl 6389
law 6445
subst 6392 6388 6331 6444 6446
+ 6245 1
+ 17 5878
= 6448 6449
spec 5085 5799 5086
spec 6450 6322 6451
subst 6327 6389 6332 6447 6452
subst 6327 6332 6243 6387 6453
* 51 5864
* 6313 5864
+ 6455 6456
* 51 6245
* 6317 6245
+ 6458 6459
= 6460 1
+ 5864 6456
+ 6245 6459
= 6463 6448
= 6459 1
+ 5798 5803
+ 6196 6466
+ 5823 5828
+ 6198 6468
= 6469 1
+ 5800 6466
+ 64 6471
+ 5825 6468
+ 5821 6473
= 6474 5840
+ 5825 5847
+ 5823 5854
= 6476 6477
+ 5921 1
+ 5 6479
= 5924 6480
all 6481
spec 34 5800 908
spec 6482 5798 6483
spec 6478 5803 6484
refl 6472
law 6486
subst 6475 6471 6321 6485 6487
spec 6201 6466 6202
subst 6470 6472 6322 6488 6489
* 6312 5864
+ 6206 6491
* 5 6245
* 6316 6245
+ 6493 6494
= 6495 1
+ 6196 6491
+ 6198 6494
= 6498 6199
= 6494 1
* 6312 5
* 6312 5799
+ 6501 6502
* 6316 17
* 6316 5824
+ 6504 6505
= 6506 1
+ 5798 6502
+ 5823 6505
= 6509 5847
= 6505 1
* 112 5799
* 1 6512
* 127 5824
* 5 6514
= 6515 59
= 6514 1
* 348 112
* 5792 127
= 6519 1966
refl 6518
law 6521
subst 6520 348 5799 6217 6522
= 1 6519
* 5792 1
* 127 238
= 6525 6526
all 5685
spec 86 112 908
spec 6528 17 6529
spec 6527 112 6530
subst 6524 6518 6512 6531 6522
subst 6517 6518 6044 6523 6532
subst 6517 6044 5802 6058 6533
refl 6513
law 6535
subst 6516 6512 5802 6534 6536
* 6316 1
* 5 5671
= 6538 6539
spec 85 112 2019
spec 6540 5799 6541
subst 6511 6513 5803 6537 6542
refl 6508
law 6544
subst 6510 6502 5803 6543 6545
+ 1 6505
= 6506 6547
= 6504 1
* 1 148
* 5 146
= 6551 59
spec 6215 5 6216
refl 6550
law 6554
subst 6552 148 5797 6553 6555
spec 6540 5 6541
subst 6549 6550 5798 6556 6557
refl 6503
law 6559
subst 6548 6501 5798 6558 6560
subst 6507 6508 6466 6546 6561
* 6316 25
+ 6504 6538
= 6563 6564
* 17 364
* 6566 8
* 6566 5
* 6566 1
+ 6568 6569
= 6567 6570
all 6571
spec 74 6312 908
spec 6572 5 6573
spec 6565 5799 6574
subst 6500 6503 6466 6562 6575
refl 6497
law 6577
subst 6499 6491 6466 6576 6578
+ 1 6494
= 6495 6580
refl 6492
law 6582
subst 6581 6206 6196 6211 6583
subst 6496 6497 6467 6579 6584
* 6317 1
+ 59 6538
= 6586 6587
spec 79 6312 5248
spec 6588 5864 6589
subst 6465 6492 6467 6585 6590
subst 6465 6467 6322 6490 6591
refl 6462
law 6593
subst 6464 6456 6322 6592 6594
+ 1 6459
= 6460 6596
= 6458 1
* 51 5799
+ 5640 6599
* 51 5824
+ 4719 6601
= 6602 1
+ 5 6599
+ 17 6601
= 6605 25
spec 56 5799 908
refl 6604
law 6608
subst 6606 6599 5799 6607 6609
+ 1 6601
= 6602 6611
spec 56 5 908
refl 6600
law 6614
subst 6612 5640 5 6613 6615
subst 6603 6604 5864 6610 6616
* 51 25
+ 4719 55
= 6618 6619
* 51 8
+ 5640 55
= 6621 6622
all 6623
spec 74 51 908
spec 6624 5 6625
spec 6620 5799 6626
subst 6598 6600 5864 6617 6627
refl 6457
law 6629
subst 6597 6455 5864 6628 6630
subst 6461 6462 6323 6595 6631
* 6318 1
+ 55 6586
= 6633 6634
spec 5337 6313 5338
spec 6635 5864 6636
subst 6320 6457 6323 6632 6637
subst 6320 6323 6243 6454 6638
* 6314 445
* 6318 5793
= 6641 6633
refl 6640
law 6643
subst 6642 445 5864 6221 6644
* 1 5793
= 5794 6646
= 666 1
+ 6313 51
+ 6317 51
= 6650 1
+ 51 6312
+ 1 6652
+ 5 216
+ 51 8
= 6654 6655
spec 34 1 908
spec 33 51 6657
spec 6656 6312 6658
+ 6312 51
+ 1 6660
+ 6316 51
+ 5 6662
= 6663 8
+ 6316 1
+ 1 6316
= 6665 6666
spec 15 6312 908
spec 6667 51 6668
refl 6661
law 6670
subst 6664 6660 6652 6669 6671
+ 6317 1
+ 5 6665
= 6673 6674
spec 22 6312 5126
spec 6675 51 6676
subst 6651 6661 6653 6672 6677
subst 6651 6653 6314 6659 6678
s 6313
= 1 6650
+ 6313 0
s 6682
+ 6317 0
s 6684
= 6685 193
add0 6313
law 6687
refl 6683
law 6689
subst 6686 6682 6313 6688 6690
addS 6313 0
law 6692
subst 6651 6683 6680 6691 6693
refl 6649
law 6695
subst 6681 6649 6680 6694 6696
= 666 193
= 568 1
* 5966 1
* 5316 5
= 6701 1
+ 55 238
+ 5640 1366
= 6704 1
+ 1 238
+ 5 1366
= 6707 8
spec 6215 1 6216
refl 6706
law 6710
subst 6708 238 6312 6709 6711
+ 1 1366
= 6704 6713
refl 6703
law 6715
subst 6714 55 1 5727 6716
subst 6705 6706 6313 6712 6717
* 5316 1
+ 55 5671
= 6719 6720
spec 5337 112 5338
spec 6721 1 6722
subst 6702 6703 6313 6718 6723
= 568 64
refl 288
law 6726
subst 6725 283 5966 6189 6727
subst 6699 6700 6313 6724 6728
refl 444
law 6730
subst 6698 288 6313 6729 6731
subst 6648 6680 6649 6697 6732
subst 6648 6649 6314 6679 6733
refl 446
law 6735
subst 6647 444 6314 6734 6736
subst 6311 6640 6315 6645 6737
subst 6311 6315 6243 6639 6738
refl 447
law 6740
subst 6310 446 6243 6739 6741
subst 5796 6244 5809 6309 6742
subst 5796 5809 451 6239 6743
gen 6744
gen 6745
gen 6746
gen 6747
mp 456 5791 6748
intro 6749
imp 423 4537
all 6751
imp 6752 89
all 6753
imp 6754 89
imp 204 6755
all 6756
spec 6756 1 908
spec 92 1 908
mp 92 6758 6759
intro 6760
imp 287 4537
all 6762
imp 6763 89
all 6764
imp 6765 89
imp 379 6766
imp 6756 6767
all 6768
= 7 0
imp 6770 89
all 6771
imp 6772 89
imp 6773 434
all 6774
imp 6775 89
all 6776
imp 6777 89
imp 97 6778
ind 6756
* 6 112
s 6781
* 6782 1
* 303 0
s 6784
= 6783 6785
imp 6786 89
all 6787
imp 6788 89
imp 6773 6789
all 6790
spec 6776 0 908
spec 181 1 908
imp 97 186
imp 2989 6794
= 665 17
imp 6796 89
all 6797
imp 6798 89
imp 108 3029
imp 6799 6800
all 6801
spec 125 193 908
spec 6802 0 6803
spec 6795 1 6804
mp 6773 6805 908
spec 97 1 908
mp 97 6806 6807
mp 180 6793 6808
intro 6809
dne 6810
intro 6811
gen 6812
mp 6791 6792 6813
intro 6814
intro 6815
mp 6779 6780 6816
spec 3710 5 3711
mp 102 6818 3713
mp 379 6819 908
mp 204 908 6820
= 7 561
imp 6822 89
all 6823
imp 6824 89
* 766 17
s 6826
= 4547 6827
imp 6828 89
all 6829
imp 6830 89
imp 6825 6831
all 6832
imp 6833 89
all 6834
imp 6835 89
* 384 5
= 6837 4762
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
all 6842
= 169 112
imp 6844 89
all 6845
imp 6846 89
= 113 112
imp 6848 89
all 6849
imp 6850 89
* 514 5
= 6852 4773
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 4528 6859
imp 4700 6860
imp 3143 6861
imp 3136 6862
imp 2628 3190
imp 229 6864
all 6865
* 685 5
s 4805
= 6867 6868
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 379 6875
imp 3279 6876
imp 6866 6877
imp 3186 6878
all 6879
= 216 519
imp 6881 89
all 6882
imp 6883 89
= 59 690
imp 6885 89
all 6886
imp 6887 89
imp 363 6888
imp 229 6889
all 6890
* 2414 5
* 3371 1
s 6893
= 6892 6894
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 379 6901
imp 375 6902
imp 6891 6903
imp 6884 6904
all 6905
all 6906
spec 400 112 908
spec 6907 17 6908
spec 6880 17 6909
spec 6863 5 6910
mp 359 6911 908
mp 371 6912 908
spec 92 17 908
mp 6851 6913 6914
mp 6847 6915 908
= 7 563
imp 6917 89
all 6918
imp 6919 89
* 941 17
s 6921
= 4931 6922
imp 6923 89
all 6924
imp 6925 89
imp 6920 6926
all 6927
imp 6928 89
all 6929
imp 6930 89
= 7 924
imp 6932 89
all 6933
imp 6934 89
* 3471 1
* 981 17
s 6937
= 6936 6938
imp 6939 89
all 6940
imp 6941 89
imp 6935 6942
all 6943
imp 6944 89
all 6945
imp 6946 89
* 127 6922
+ 6948 17
* 941 6949
s 6950
= 4931 6951
imp 6952 89
all 6953
imp 6954 89
imp 6920 6955
all 6956
* 17 4762
+ 6958 1
spec 6945 6959 908
* 2414 1
= 6961 5
imp 6962 89
all 6963
imp 6964 89
s 5008
* 4596 6966
* 112 6966
+ 6968 5
* 766 6969
s 6970
= 1 6951
* 941 1
s 6973
* 127 6974
+ 6975 1
* 941 6976
s 6977
* 4901 6974
= 6978 6979
* 981 1
s 6981
* 5 6982
+ 6983 1
* 981 6984
s 6985
* 981 5
s 6987
* 6988 6982
= 6986 6989
all 6990
spec 411 766 908
spec 6991 112 6992
spec 6980 5 6993
refl 6971
law 6995
subst 6972 6971 6967 6994 6996
= 1 127
imp 6998 89
* 4901 6922
= 4931 7000
imp 7001 89
all 7002
imp 7003 89
* 981 364
s 7005
= 6961 7006
imp 7007 89
all 7008
imp 7009 89
* 7006 5
= 6961 7011
imp 7012 89
all 7013
imp 7014 89
imp 7010 7015
= 4853 17
imp 7017 89
all 7018
imp 7019 89
= 4853 69
imp 7021 89
all 7022
imp 7023 89
imp 7020 7024
all 7025
* 193 512
s 7027
spec 249 7028 908
spec 7026 4596 7029
spec 7016 6966 7030
= 7 364
imp 7032 89
all 7033
imp 7034 89
= 6936 7006
imp 7036 89
all 7037
imp 7038 89
imp 4928 7039
spec 7040 1 908
spec 209 127 4480
spec 252 1 908
spec 251 127 7043
mp 6920 7044 908
mp 2454 7042 7045
mp 6999 7046 908
mp 7035 7041 7047
mp 4935 7031 7048
mp 7004 908 7049
intro 7050
* 981 112
s 7052
* 7006 7053
= 6936 7054
imp 7055 89
all 7056
imp 7057 89
subst 843 1 127 908 1171
* 924 690
s 7060
* 7061 1
= 7062 5
imp 7063 89
all 7064
imp 7065 89
* 6966 4596
= 1 7000
* 4901 1
* 1 4901
= 7069 7070
spec 66 4596 908
spec 7071 6966 7072
refl 6967
law 7074
subst 7068 6967 7067 7073 7075
* 563 519
s 7077
* 7078 1
= 7079 6922
imp 7080 89
all 7081
imp 7082 89
= 7062 7053
imp 7084 89
all 7085
imp 7086 89
* 7053 5
= 7062 7088
imp 7089 89
all 7090
imp 7091 89
imp 7087 7092
* 964 723
s 7094
* 7095 1
= 7096 17
imp 7097 89
all 7098
imp 7099 89
= 7096 69
imp 7101 89
all 7102
imp 7103 89
imp 7100 7104
all 7105
* 561 512
s 7107
spec 249 7108 908
spec 7106 6966 7109
spec 7093 4596 7110
* 7108 17
= 7112 6966
spec 7081 17 908
mp 7113 7114 908
intro 7115
mp 7083 7111 7116
subst 7066 7067 6967 7076 7117
subst 7058 127 1 7059 7118
mp 7004 908 7119
intro 7120
mp 6999 7051 7121
intro 7122
dne 7123
subst 6965 6967 6971 6997 7124
intro 7125
gen 7126
mp 6957 6960 7127
intro 7128
mp 6947 908 7129
intro 7130
gen 7131
mp 6840 908 7132
intro 7133
dne 7134
mp 6931 908 7135
intro 7136
gen 7137
mp 6843 6916 7138
intro 7139
dne 7140
mp 6836 908 7141
intro 7142
gen 7143
mp 6754 6821 7144
intro 7145
dne 7146
intro 7147
intro 7148
gen 7149
mp 6769 6817 7150
mp 6757 6761 7151
intro 7152
intro 7153
gen 7154
gen 7155
mp 443 6750 7156
intro 7157
s 148
* 17 7159
+ 7160 5
* 112 7161
s 7162
= 7163 1
* 17 17
* 5 7165
* 1 7166
+ 891 5821
+ 7167 7168
+ 51 7169
s 348
* 7171 7159
= 1 7172
= 7172 1
+ 51 5821
+ 51 891
* 7175 7176
+ 51 5799
+ 51 5797
* 7178 7179
= 7180 1
+ 7167 5821
+ 7176 7182
* 5 5802
+ 7184 5799
+ 7179 7185
= 7186 1
+ 891 7182
+ 51 7188
+ 5797 7185
+ 51 7190
= 7191 216
+ 7184 1
+ 5797 7193
+ 5797 1
+ 7184 7195
= 7194 7196
+ 5822 8
+ 5822 1
+ 5 7199
= 7198 7200
all 7201
spec 34 891 908
spec 7202 7167 7203
spec 7197 5821 7204
refl 7189
law 7206
subst 7192 7188 7169 7205 7207
+ 7179 1
+ 51 7195
= 7209 7210
+ 5333 1
= 7212 6655
all 7213
spec 23 51 908
spec 7214 891 7215
spec 7211 7182 7216
subst 7187 7189 7170 7208 7217
* 51 7176
* 5821 7176
+ 7219 7220
* 51 7179
* 5799 7179
+ 7222 7223
= 7224 1
+ 7176 7220
+ 7179 7223
= 7227 7209
= 7223 1
+ 5821 7167
+ 5799 1
+ 1 5799
= 7231 7232
spec 15 5821 908
spec 7233 7167 7234
* 5821 891
+ 6116 7236
* 5799 51
* 5799 5797
+ 7238 7239
= 7240 1
+ 5821 7236
+ 5799 7239
= 7243 7231
= 7239 1
* 1 7165
* 5 7246
* 5 5801
* 17 7248
= 7249 1
* 64 7165
spec 6125 7165 6126
* 59 7165
* 69 5801
* 1 5801
= 7254 7255
= 70 891
spec 66 5 908
spec 7257 1 7258
refl 7253
law 7260
subst 7256 59 64 7259 7261
= 1 7254
* 148 1
* 112 59
= 7264 7265
all 7266
spec 86 5 908
spec 7267 1 7268
spec 84 7165 7269
subst 7263 7253 7247 7270 7261
subst 7250 7253 7251 7262 7271
subst 7250 7251 7167 7252 7272
* 17 891
* 5 7274
* 112 5797
* 17 7276
= 7277 70
= 7276 1
* 891 17
* 5797 1
* 5 238
= 7281 7282
spec 85 17 2019
spec 7283 17 7284
* 70 17
* 148 112
= 7287 6312
= 238 6312
spec 66 17 908
spec 7289 1 7290
refl 7286
law 7292
subst 7288 70 891 7291 7293
= 1 7287
spec 6055 1 6056
spec 7266 17 7296
subst 7295 7286 7274 7297 7293
subst 7279 7286 7280 7294 7298
subst 7279 7280 7246 7285 7299
refl 7275
law 7301
subst 7278 7274 7246 7300 7302
* 17 238
= 6143 7304
spec 7267 17 7268
spec 7305 891 7306
subst 7245 7275 7247 7303 7307
subst 7245 7247 7167 7273 7308
refl 7242
law 7310
subst 7244 7236 7167 7309 7311
+ 1 7239
= 7240 7313
spec 53 5821 908
refl 7237
law 7316
subst 7314 6116 5821 7315 7317
subst 7241 7242 7230 7312 7318
* 5799 216
+ 7238 6143
= 7320 7321
* 5824 8
* 5824 5
+ 7324 6049
= 7323 7325
all 7326
spec 74 5821 908
spec 7327 51 7328
spec 7322 891 7329
subst 7229 7237 7230 7319 7330
subst 7229 7230 7182 7235 7331
refl 7226
law 7333
subst 7228 7220 7182 7332 7334
+ 1 7223
= 7224 7336
= 7222 1
* 51 51
* 51 891
+ 7339 7340
* 51 5797
+ 7339 7342
= 7343 1
+ 51 7340
+ 51 7342
= 7346 216
spec 56 891 908
refl 7345
law 7349
subst 7347 7340 891 7348 7350
+ 1 7342
= 7343 7352
spec 56 51 908
refl 7341
law 7355
subst 7353 7339 51 7354 7356
subst 7344 7345 7176 7351 7357
* 51 216
+ 7339 55
= 7359 7360
spec 6624 51 6625
spec 7361 891 7362
subst 7338 7341 7176 7358 7363
refl 7221
law 7365
subst 7337 7219 7176 7364 7366
subst 7225 7226 7183 7335 7367
* 7178 1
+ 55 6143
= 7369 7370
spec 5337 5821 5338
spec 7371 7176 7372
subst 7181 7221 7183 7368 7373
subst 7181 7183 7170 7218 7374
* 7175 402
* 7178 7159
= 7377 7369
= 7159 1
+ 891 51
+ 1 5797
= 7195 7381
spec 15 891 908
spec 7382 51 7383
s 891
+ 5797 51
= 1 7386
= 7386 1
+ 891 0
s 7389
+ 5797 0
s 7391
= 7392 193
add0 891
law 7394
refl 7390
law 7396
subst 7393 7389 891 7395 7397
addS 891 0
law 7399
subst 7388 7390 7385 7398 7400
refl 7380
law 7402
subst 7387 7380 7385 7401 7403
= 7159 193
refl 402
law 7406
subst 7405 70 891 7291 7407
subst 7379 7385 7380 7404 7408
subst 7379 7380 7176 7384 7409
refl 7376
law 7411
subst 7378 402 7176 7410 7412
* 1 7159
= 7172 7414
= 7171 1
+ 5821 51
spec 7233 51 7234
s 5821
+ 5799 51
= 1 7420
= 7420 1
+ 5821 0
s 7423
+ 5799 0
s 7425
= 7426 193
add0 5821
law 7428
refl 7424
law 7430
subst 7427 7423 5821 7429 7431
addS 5821 0
law 7433
subst 7422 7424 7419 7432 7434
refl 7417
law 7436
subst 7421 7417 7419 7435 7437
= 7171 193
spec 7289 5 7290
refl 407
law 7441
subst 7439 69 5821 7440 7442
subst 7416 7419 7417 7438 7443
subst 7416 7417 7175 7418 7444
refl 408
law 7446
subst 7415 407 7175 7445 7447
subst 7174 7376 7177 7413 7448
subst 7174 7177 7170 7375 7449
subst 7173 408 7170 7450 7447
+ 7169 51
+ 5797 5799
+ 7184 7453
+ 7454 51
= 7455 1
+ 51 7168
+ 7167 7457
+ 7184 216
+ 51 7193
= 7459 7460
* 17 5827
+ 7462 8
+ 7462 1
+ 5 7464
= 7463 7465
all 7466
spec 34 7167 908
spec 7467 51 7468
spec 7461 7168 7469
+ 7168 51
+ 7167 7471
+ 7453 51
+ 7184 7473
= 7474 7193
= 7473 1
+ 891 7175
+ 5797 216
= 7478 7210
spec 7202 51 7203
spec 7479 5821 7480
+ 891 7417
+ 5797 7420
= 7483 7195
refl 7482
law 7485
subst 7484 7417 7175 7418 7486
+ 7453 1
+ 5797 7231
= 7488 7489
+ 5822 5
+ 7491 1
= 7492 7198
all 7493
spec 23 891 908
spec 7494 5821 7495
spec 7490 51 7496
subst 7476 7482 7477 7487 7497
subst 7476 7477 7457 7481 7498
refl 7472
law 7500
subst 7475 7471 7457 7499 7501
+ 7454 1
+ 7184 7488
= 7503 7504
+ 7462 5
+ 7506 1
= 7507 7463
all 7508
spec 23 7167 908
spec 7509 7168 7510
spec 7505 51 7511
subst 7456 7472 7458 7502 7512
subst 7456 7458 7170 7470 7513
s 7169
= 1 7455
+ 7169 0
s 7517
+ 7454 0
s 7519
= 7520 193
add0 7169
law 7522
refl 7518
law 7524
subst 7521 7517 7169 7523 7525
addS 7169 0
law 7527
subst 7456 7518 7515 7526 7528
refl 7452
law 7530
subst 7516 7452 7515 7529 7531
= 7163 193
= 7162 1
* 1 5821
+ 7535 5
+ 1 7536
* 17 7537
* 5 5799
+ 7539 17
+ 5 7540
* 112 7541
= 7542 1
* 17 7536
+ 70 7544
* 112 7540
+ 148 7546
= 7547 1
+ 891 7544
+ 5797 7546
= 7550 7195
= 7546 1
* 17 7535
+ 7553 69
* 112 7539
+ 7555 348
= 7556 1
+ 7167 69
+ 7184 348
= 7559 7193
refl 7558
law 7561
subst 7560 69 5821 7440 7562
+ 1 348
= 7556 7564
= 7555 1
* 17 5821
* 1 7567
* 5 6512
= 7569 59
= 6512 1
* 5821 17
spec 7305 17 7306
* 69 17
= 6518 6312
refl 7574
law 7576
subst 7575 69 5821 7440 7577
= 1 6518
* 348 1
* 112 70
= 7580 7581
spec 6055 5 6056
spec 7582 17 7583
subst 7579 7574 7567 7584 7577
subst 7571 7574 7572 7578 7585
subst 7571 7572 7166 7573 7586
refl 7568
law 7588
subst 7570 7567 7166 7587 7589
* 891 5821
spec 7283 5821 7284
* 70 5821
* 148 5799
= 7594 5800
refl 7593
law 7596
subst 7595 70 891 7291 7597
= 1 7594
spec 7266 5821 7296
subst 7599 7593 7553 7600 7597
subst 7566 7593 7591 7598 7601
subst 7566 7591 7568 7592 7602
subst 7566 7568 7167 7590 7603
refl 7554
law 7605
subst 7565 7553 7167 7604 7606
subst 7557 7558 7182 7563 7607
+ 7539 1
* 112 7609
+ 7555 238
= 7610 7611
spec 6022 7535 6023
spec 7612 5 7613
subst 7552 7554 7182 7608 7614
refl 7549
law 7616
subst 7551 7544 7182 7615 7617
+ 1 7546
= 7547 7619
refl 7545
law 7621
subst 7620 70 891 7291 7622
subst 7548 7549 7188 7618 7623
spec 6022 1 6023
spec 5190 7536 7625
subst 7543 7545 7188 7624 7626
subst 7543 7188 7169 7205 7627
= 7162 238
= 7161 1
+ 7536 1
+ 7540 5
= 7632 1
+ 7535 13
+ 7539 8
+ 5 7609
= 7635 7636
* 17 5824
+ 7638 8
+ 7638 1
+ 5 7640
= 7639 7641
all 7642
spec 34 7535 908
spec 7643 1 7644
spec 7637 5 7645
+ 7535 8
+ 7539 18
= 7648 7609
refl 7647
law 7650
subst 7649 8 13 5381 7651
+ 7540 1
+ 7539 25
= 7653 7654
+ 7638 5
+ 7656 1
= 7657 7639
all 7658
spec 23 7535 908
spec 7659 5 7660
spec 7655 1 7661
subst 7633 7647 7634 7652 7662
subst 7633 7634 7537 7646 7663
= 7161 13
= 7160 1
* 5 7176
* 17 7179
= 7668 1
+ 5 7535
spec 4506 7535 4507
* 5 891
+ 2118 7672
* 17 5797
+ 1068 7674
= 7675 1
+ 5 7672
+ 17 7674
= 7678 25
= 7674 1
* 64 17
spec 6125 17 6126
* 59 17
* 69 112
= 7684 6312
refl 7683
law 7686
subst 7685 59 64 7259 7687
= 1 7684
spec 84 17 7269
subst 7689 7683 7672 7690 7687
subst 7680 7683 7681 7688 7691
subst 7680 7681 7535 7682 7692
refl 7677
law 7694
subst 7679 7672 7535 7693 7695
+ 1 7674
= 7675 7697
refl 7673
law 7699
subst 7698 2118 5 5200 7700
subst 7676 7677 7670 7696 7701
spec 5207 891 5208
subst 7669 7673 7670 7702 7703
subst 7669 7670 7536 7671 7704
= 7160 70
refl 403
law 7707
subst 7706 402 7176 7410 7708
subst 7666 7667 7536 7705 7709
refl 404
law 7711
subst 7665 403 7536 7710 7712
subst 7630 7631 7537 7664 7713
refl 405
law 7715
subst 7629 404 7537 7714 7716
subst 7534 7538 7169 7628 7717
refl 406
law 7719
subst 7533 405 7169 7718 7720
subst 7164 7515 7452 7532 7721
subst 7164 7452 7170 7514 7722
subst 7164 7170 408 7451 7723
gen 7724
gen 7725
gen 7726
mp 412 7158 7727
intro 7728
* 2817 5
* 7108 1
s 7731
= 7730 7732
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
= 58 364
imp 7740 89
all 7741
spec 3142 193 908
spec 220 1 908
mp 220 7743 7744
= 113 127
imp 7746 89
all 7747
imp 7748 89
imp 635 186
imp 2951 7750
spec 6802 17 6803
spec 7751 112 7752
+ 193 5
= 7754 17
spec 421 5 908
+ 6 17
= 7757 1
+ 51 13
+ 168 5
= 1 7760
= 7760 1
+ 51 17
+ 7763 5
= 7764 1
+ 51 18
= 7766 216
refl 6655
law 7768
subst 7767 8 13 5381 7769
+ 7763 1
+ 51 25
= 7771 7772
spec 7214 5 7215
spec 7773 1 7774
subst 7765 6655 7759 7770 7775
= 7760 13
= 168 1
+ 5 51
spec 4506 51 4507
+ 17 51
= 1 7781
= 7781 1
+ 5 0
s 7784
+ 17 0
s 7786
= 7787 193
add0 5
law 7789
refl 7785
law 7791
subst 7788 7784 5 7790 7792
addS 5 0
law 7794
subst 7783 7785 6 7793 7795
refl 7779
law 7797
subst 7782 7779 6 7796 7798
subst 7778 7779 5333 7780 7799
refl 7
law 7801
subst 7777 6 5333 7800 7802
subst 7762 7212 7759 7776 7803
subst 7761 7 7759 7804 7802
+ 216 5
spec 7214 1 7215
spec 7213 5 7807
= 7757 42
= 6 1
+ 1 51
spec 15 1 908
spec 14 51 7812
= 1 7779
= 7779 1
+ 1 0
s 7816
= 7785 193
add0 1
law 7819
refl 7817
law 7821
subst 7818 7816 1 7820 7822
addS 1 0
law 7824
subst 7815 7817 193 7823 7825
refl 7811
law 7827
subst 7814 7811 193 7826 7828
subst 7810 7811 216 7813 7829
refl 7754
law 7831
subst 7809 193 216 7830 7832
subst 7758 7806 7759 7808 7833
subst 7758 7759 7 7805 7834
subst 7758 7 17 908 7835
mp 7755 7756 7836
intro 7837
mp 423 7753 7838
mp 7749 7839 908
mp 4528 7745 7840
* 3305 5
s 7079
= 7842 7843
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
* 2817 1
* 2816 2816
* 2816 7852
s 7853
= 7851 7854
imp 7855 89
all 7856
= 216 2816
imp 7858 89
all 7859
imp 7860 89
spec 346 380 908
= 216 568
imp 7863 89
all 7864
imp 7865 89
imp 229 7866
imp 4708 7867
spec 236 168 908
spec 7868 364 7869
mp 4704 7870 4740
mp 3186 7871 908
mp 7861 7862 7872
* 751 5
s 7062
= 7874 7875
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
* 561 17
* 561 3304
* 7883 7884
+ 7885 5
* 3305 7886
= 7887 7843
imp 7888 89
all 7889
imp 7890 89
* 283 5
* 283 2816
* 7892 7893
+ 7894 1
spec 7880 7895 908
* 2817 7895
* 7108 7894
s 7898
= 7897 7899
spec 7889 7894 908
= 7887 1
* 2817 7894
+ 7903 7851
* 3305 7885
+ 7905 7842
= 7906 1
+ 7903 7854
* 3304 3304
* 3304 7909
s 7910
+ 7905 7911
= 7912 1
* 513 7894
s 7914
+ 7903 7915
* 3194 7885
s 7917
+ 7905 7918
= 7919 1
+ 2817 513
* 7921 7894
s 7922
+ 3305 3194
* 7924 7885
s 7925
* 1 7885
s 7927
= 7926 7928
= 1 7078
= 7078 1
+ 283 168
* 7932 512
s 7933
+ 561 283
* 7935 519
s 7936
= 7937 1
+ 2816 513
s 7939
= 1 7924
+ 3305 1
+ 3304 1
s 7943
= 7942 7944
spec 11 2816 908
spec 7945 513 7946
refl 7921
law 7948
subst 7941 7921 7940 7947 7949
= 7937 193
* 7935 1
+ 571 288
= 7952 7953
+ 563 5
* 7955 1
+ 3942 59
= 7956 7957
all 7958
spec 80 283 908
spec 7959 168 7960
spec 7954 512 7961
refl 7934
law 7963
subst 7951 7933 7939 7962 7964
subst 7938 7940 7921 7950 7965
s 2024
= 7078 7967
+ 283 17
s 7969
= 1 7935
addS 283 17
law 7972
refl 7932
law 7974
subst 7971 7932 7970 7973 7975
= 563 193
+ 561 112
= 1 7978
refl 7969
law 7980
subst 7979 7969 127 908 7981
refl 561
law 7983
subst 7977 127 7969 7982 7984
subst 5344 7970 7932 7976 7985
refl 7108
law 7987
subst 7968 561 7932 7986 7988
subst 7931 7934 7921 7966 7989
subst 7930 7108 7921 7990 7988
refl 7923
law 7992
subst 7929 7921 7108 7991 7993
+ 7903 7914
s 7995
+ 7905 7917
s 7997
= 7998 193
= 1 7925
* 7924 1
* 3305 1
* 3194 1
+ 8002 8003
= 8001 8004
+ 751 5
* 8006 1
* 751 1
+ 8008 59
= 8007 8009
all 8010
spec 80 2817 908
spec 8011 513 8012
spec 8005 7894 8013
refl 7922
law 8015
subst 8000 7922 7995 8014 8016
refl 7996
law 8018
subst 7999 7995 7922 8017 8019
addS 7903 7914
law 8021
subst 7920 7996 7923 8020 8022
subst 7920 7923 7899 7994 8023
+ 7905 193
= 7912 8025
= 1 7917
= 7917 1
* 168 7892
* 512 7893
* 8029 8030
* 519 7884
* 1 8032
= 8033 7910
* 283 7883
= 1 8035
= 8035 1
* 168 5
* 283 8038
* 283 17
* 561 8040
= 8041 571
refl 8039
law 8043
subst 8042 8038 512 908 8044
+ 7539 5797
+ 5821 8046
+ 5 8047
= 1 8041
= 8041 1
+ 5 5821
* 5966 8051
* 5316 5804
= 8053 1
+ 8051 8046
+ 5804 1
+ 17 7231
= 8056 8057
spec 5085 5821 5086
spec 8058 8046 8059
* 51 8051
* 112 8051
+ 8061 8062
* 51 5804
* 127 5804
+ 8064 8065
= 8066 1
+ 8051 8062
+ 5804 8065
= 8069 8056
= 8065 1
+ 5797 7539
+ 1 5822
= 7199 8073
spec 15 5797 908
spec 8074 7539 8075
* 112 5821
+ 148 8077
* 127 5799
+ 146 8079
= 8080 1
+ 5797 8077
+ 5822 8079
= 8083 7199
= 8079 1
* 5 348
* 17 5792
= 8087 70
refl 8086
law 8089
subst 8088 348 5799 6217 8090
* 5797 17
* 5822 1
* 17 5671
= 8093 8094
spec 7267 112 7268
spec 8095 17 8096
* 148 17
* 146 112
= 8099 6312
refl 8098
law 8101
subst 8100 148 5797 6553 8102
= 1 8099
* 146 1
* 127 70
= 8105 8106
spec 6528 5 6529
spec 8107 17 8108
subst 8104 8098 8077 8109 8102
subst 8085 8098 8092 8103 8110
subst 8085 8092 8086 8097 8111
subst 8085 8086 7539 8091 8112
refl 8082
law 8114
subst 8084 8077 7539 8113 8115
+ 1 8079
= 8080 8117
refl 8078
law 8119
subst 8118 148 5797 6553 8120
subst 8081 8082 8072 8116 8121
* 127 25
+ 146 5671
= 8123 8124
* 364 8
+ 5673 1440
= 8126 8127
all 8128
spec 74 112 908
spec 8129 5 8130
spec 8125 5821 8131
subst 8071 8078 8072 8122 8132
subst 8071 8072 8046 8076 8133
refl 8068
law 8135
subst 8070 8062 8046 8134 8136
+ 1 8065
= 8066 8138
= 8064 1
* 51 5821
+ 5640 8141
+ 4719 6599
= 8143 1
+ 5 8141
+ 17 6599
= 8146 25
spec 56 5821 908
refl 8145
law 8149
subst 8147 8141 5821 8148 8150
+ 1 6599
= 8143 8152
refl 8142
law 8154
subst 8153 5640 5 6613 8155
subst 8144 8145 8051 8151 8156
spec 6620 5821 6626
subst 8140 8142 8051 8157 8158
refl 8063
law 8160
subst 8139 8061 8051 8159 8161
subst 8067 8068 8055 8137 8162
spec 6721 8051 6722
subst 8054 8063 8055 8163 8164
subst 8054 8055 8048 8060 8165
* 5966 8038
* 5316 8040
= 8168 6719
= 8040 1
* 7763 5
* 5966 17
= 8172 1
+ 5640 69
+ 4719 348
= 8175 1
+ 5 69
+ 17 348
= 8178 25
refl 8177
law 8180
subst 8179 69 5821 7440 8181
= 8175 7564
refl 8174
law 8184
subst 8183 5640 5 6613 8185
subst 8176 8177 8051 8182 8186
= 6700 6703
spec 5337 17 5338
spec 8188 5 8189
subst 8173 8174 8051 8187 8190
= 8040 891
= 283 1
spec 2751 51 2752
= 1 6171
= 6171 1
= 6176 193
add0 17
law 8198
refl 7787
law 8200
subst 8197 7786 17 8199 8201
addS 17 0
law 8203
subst 8196 7787 168 8202 8204
refl 7781
law 8206
subst 8195 7781 168 8205 8207
subst 8193 7781 7763 8194 8208
refl 8038
law 8210
subst 8192 168 7763 8209 8211
subst 8170 8171 8051 8191 8212
refl 8167
law 8214
subst 8169 8038 8051 8213 8215
* 1 8040
= 8041 8217
subst 8218 283 5966 6189 8044
subst 8050 8167 8052 8216 8219
subst 8050 8052 8048 8166 8220
subst 8049 8039 8048 8221 8044
+ 5 5797
* 7763 8223
+ 17 5822
* 5966 8225
= 8226 1
+ 5821 7539
+ 8223 8228
+ 5799 7638
+ 8225 8230
= 8231 1
+ 5797 8228
+ 5 8233
+ 5822 8230
+ 17 8235
= 8236 25
= 8235 1
+ 5821 8072
+ 5822 7638
+ 5799 8240
= 8241 7231
refl 8239
law 8243
subst 8242 8072 8046 8076 8244
+ 5822 7231
+ 5799 7199
= 8246 8247
+ 5937 8
+ 5937 1
+ 5 8250
= 8249 8251
all 8252
spec 34 5797 908
spec 8253 5821 8254
spec 8248 7539 8255
subst 8238 8239 8047 8245 8256
refl 8234
law 8258
subst 8237 8233 8047 8257 8259
+ 8225 1
+ 17 7199
= 8261 8262
spec 5085 5797 5086
spec 8263 8228 8264
subst 8232 8234 8048 8260 8265
* 51 8223
* 17 8223
+ 8267 8268
* 51 8225
* 112 8225
+ 8270 8271
= 8272 1
+ 8223 8268
+ 8225 8271
= 8275 8261
= 8271 1
+ 69 7674
* 112 5822
+ 348 8279
= 8280 1
+ 5821 7674
+ 5799 8279
= 8283 7231
= 8279 1
* 5821 112
spec 7305 112 7306
* 348 127
= 8288 1966
refl 7684
law 8290
subst 8289 69 5821 7440 8291
= 1 8288
spec 7582 112 7583
subst 8293 7684 7674 8294 8291
subst 8285 7684 8286 8292 8295
subst 8285 8286 7539 8287 8296
refl 8282
law 8298
subst 8284 7674 7539 8297 8299
+ 1 8279
= 8280 8301
refl 8278
law 8303
subst 8302 69 5821 7440 8304
subst 8281 8282 8228 8300 8305
* 112 25
+ 348 238
= 8307 8308
spec 6022 5 6023
spec 8309 5797 8310
subst 8277 8278 8228 8306 8311
refl 8274
law 8313
subst 8276 8268 8228 8312 8314
+ 1 8271
= 8272 8316
= 8270 1
+ 5640 7342
* 51 5822
+ 4719 8320
= 8321 1
+ 5 7342
+ 17 8320
= 8324 25
spec 56 5797 908
refl 8323
law 8327
subst 8325 7342 5797 8326 8328
+ 1 8320
= 8321 8330
refl 8319
law 8332
subst 8331 5640 5 6613 8333
subst 8322 8323 8223 8329 8334
spec 6620 5797 6626
subst 8318 8319 8223 8335 8336
refl 8269
law 8338
subst 8317 8267 8223 8337 8339
subst 8273 8274 8229 8315 8340
spec 8188 8223 8189
subst 8227 8269 8229 8341 8342
subst 8227 8229 8048 8266 8343
* 7763 7892
* 5966 7883
= 8346 6700
= 7883 1
* 5966 5
* 5316 17
= 8350 1
+ 5640 148
+ 4719 146
= 8353 1
+ 5 148
+ 17 146
= 8356 25
refl 8355
law 8358
subst 8357 148 5797 6553 8359
+ 1 146
= 8353 8361
refl 8352
law 8363
subst 8362 5640 5 6613 8364
subst 8354 8355 8223 8360 8365
spec 6721 5 6722
subst 8351 8352 8223 8366 8367
= 7883 891
refl 7892
law 8370
subst 8369 283 5966 6189 8371
subst 8348 8349 8223 8368 8372
refl 8345
law 8374
subst 8347 7892 8223 8373 8375
* 1 7883
= 8035 8377
refl 8029
law 8379
subst 8378 168 7763 8209 8380
subst 8037 8345 8224 8376 8381
subst 8037 8224 8048 8344 8382
subst 8037 8048 8039 8222 8383
subst 8037 8039 2816 8045 8384
subst 8036 8029 2816 8385 8380
* 3304 1
= 8387 7910
= 1 8032
= 8032 1
* 512 283
* 8391 2816
* 519 561
* 8393 3304
* 1 3304
= 8394 8395
= 1773 2024
spec 66 512 908
spec 8397 283 8398
refl 8392
law 8400
subst 8396 8391 2816 8399 8401
= 1 8394
* 8393 1
* 519 571
= 8404 8405
* 690 5
* 8407 1
* 690 59
= 8408 8409
all 8410
spec 86 512 908
spec 8411 283 8412
spec 8406 2816 8413
subst 8403 8392 8030 8414 8401
subst 8390 8392 7852 8402 8415
refl 8030
law 8417
subst 8389 8030 7852 8416 8418
refl 7853
law 8420
subst 8388 7852 8030 8419 8421
subst 8034 2816 8029 8386 8422
* 7883 1
* 3194 8424
* 8035 1773
= 8425 8426
* 4822 59
* 690 1
* 568 8429
= 8428 8430
all 8431
* 3938 59
* 2394 70
= 8433 8434
all 8435
all 8436
spec 354 168 908
spec 8437 512 8438
spec 8432 7892 8439
spec 8427 7893 8440
subst 8028 8031 7853 8423 8441
refl 7914
law 8443
subst 8027 7914 7853 8442 8444
refl 7908
law 8446
subst 8026 7853 7914 8445 8447
subst 7913 7916 7899 8024 8448
+ 7905 1
= 7906 8450
refl 7904
law 8452
subst 8451 7851 7854 908 8453
subst 7907 7908 7899 8449 8454
+ 7885 1
* 3305 8456
+ 7905 8002
= 8457 8458
* 751 8
+ 7874 8008
= 8460 8461
all 8462
spec 74 2817 908
spec 8463 7894 8464
spec 8459 1 8465
subst 7902 7904 7899 8455 8466
mp 7900 7901 8467
intro 8468
mp 7891 7896 8469
intro 8470
mp 7882 908 8471
intro 8472
gen 8473
mp 7857 7873 8474
intro 8475
dne 8476
mp 7850 908 8477
intro 8478
gen 8479
mp 7742 7841 8480
intro 8481
dne 8482
mp 7739 908 8483
intro 8484
gen 8485
mp 378 908 8486
intro 8487
dne 8488
intro 8489
intro 8490
intro 8491
intro 8492
gen 8493
gen 8494
gen 8495
gen 8496
mp 401 7729 8497
intro 8498
* 5792 69
= 8500 1
* 112 83
* 112 69
* 127 8503
= 8504 1
* 112 6124
* 146 148
= 1 8507
spec 8107 70 8108
refl 350
law 8510
subst 8508 350 8506 8509 8511
= 8504 5671
= 8503 1
* 17 148
= 1 8515
= 8515 1
= 8515 70
refl 6124
law 8519
subst 8518 70 891 7291 8520
subst 8517 7672 7535 7693 8521
subst 8516 6124 7535 8522 8520
* 17 64
= 8077 1
* 1 69
= 8086 59
refl 8526
law 8528
subst 8527 69 5821 7440 8529
* 891 5
spec 7283 5 7284
* 70 5
= 8098 891
refl 8533
law 8535
subst 8534 70 891 7291 8536
= 1 8098
spec 7266 5 7296
subst 8538 8533 8524 8539 8536
subst 8525 8533 8531 8537 8540
subst 8525 8531 8526 8532 8541
subst 8525 8526 7535 8530 8542
= 8503 238
refl 83
law 8545
subst 8544 59 64 7259 8546
subst 8514 8524 7535 8543 8547
subst 8514 7535 6124 8523 8548
refl 8502
law 8550
subst 8513 83 6124 8549 8551
subst 8505 8506 350 8512 8552
spec 6527 59 6530
subst 8501 8502 350 8553 8554
gen 8555
gen 8556
gen 8557
gen 8558
mp 355 8499 8559
intro 8560
spec 337 1 908
mp 229 8562 908
* 168 1
* 17 7165
s 8565
= 8564 8566
imp 8567 89
all 8568
imp 8569 89
s 59
* 6 8571
= 8572 341
spec 8568 8571 908
s 64
* 193 8575
* 1 1
* 1 8577
s 8578
= 8576 8579
subst 1860 5 193 908 3486
s 6
* 6 5
s 8583
* 8582 8584
= 8585 1
+ 8577 8578
+ 8577 8587
+ 8577 8588
+ 1 8589
+ 1 8590
+ 1 8591
+ 51 8592
+ 51 8593
* 193 193
* 193 8595
s 8596
* 6 6
* 6 8598
s 8599
= 1 8600
= 8600 1
+ 8593 51
+ 339 340
+ 339 8604
+ 339 8605
+ 5 8606
+ 5 8607
+ 5 8608
+ 51 8609
+ 8610 51
= 8611 1
+ 8592 51
+ 51 8613
+ 8609 51
+ 51 8615
= 8616 216
= 8615 1
+ 51 8591
+ 1 8619
spec 6656 8591 6658
+ 8591 51
+ 1 8622
+ 8608 51
+ 5 8624
= 8625 8
= 8624 1
+ 51 8590
+ 1 8628
spec 6656 8590 6658
+ 8590 51
+ 1 8631
+ 8607 51
+ 5 8633
= 8634 8
= 8633 1
+ 51 8589
+ 1 8637
spec 6656 8589 6658
+ 8589 51
+ 1 8640
+ 8606 51
+ 5 8642
= 8643 8
= 8642 1
+ 51 8588
+ 8577 8646
+ 339 216
+ 339 1
+ 51 8649
= 8648 8650
+ 7165 8
+ 7165 1
+ 5 8653
= 8652 8654
all 8655
spec 34 8577 908
spec 8656 51 8657
spec 8651 8588 8658
+ 8588 51
+ 8577 8660
+ 8605 51
+ 339 8662
= 8663 8649
= 8662 1
+ 51 8587
+ 8577 8666
spec 8651 8587 8658
+ 8587 51
+ 8577 8669
+ 8604 51
+ 339 8671
= 8672 8649
= 8671 1
+ 51 8578
+ 8577 8675
spec 8651 8578 8658
+ 8578 51
+ 8577 8678
+ 340 51
+ 339 8680
= 8681 8649
+ 340 1
+ 1 340
= 8683 8684
spec 15 8578 908
spec 8685 51 8686
refl 8679
law 8688
subst 8682 8678 8675 8687 8689
+ 8604 1
+ 339 8683
= 8691 8692
+ 7165 5
+ 8694 1
= 8695 8652
all 8696
spec 23 8577 908
spec 8697 8578 8698
spec 8693 51 8699
subst 8674 8679 8676 8690 8700
subst 8674 8676 8666 8677 8701
refl 8670
law 8703
subst 8673 8669 8666 8702 8704
+ 8605 1
+ 339 8691
= 8706 8707
spec 8697 8587 8698
spec 8708 51 8709
subst 8665 8670 8667 8705 8710
subst 8665 8667 8646 8668 8711
refl 8661
law 8713
subst 8664 8660 8646 8712 8714
+ 8606 1
+ 339 8706
= 8716 8717
spec 8697 8588 8698
spec 8718 51 8719
subst 8645 8661 8647 8715 8720
subst 8645 8647 8637 8659 8721
refl 8641
law 8723
subst 8644 8640 8637 8722 8724
+ 8607 1
+ 5 8716
= 8726 8727
spec 22 8589 5126
spec 8728 51 8729
subst 8636 8641 8638 8725 8730
subst 8636 8638 8628 8639 8731
refl 8632
law 8733
subst 8635 8631 8628 8732 8734
+ 8608 1
+ 5 8726
= 8736 8737
spec 22 8590 5126
spec 8738 51 8739
subst 8627 8632 8629 8735 8740
subst 8627 8629 8619 8630 8741
refl 8623
law 8743
subst 8626 8622 8619 8742 8744
+ 8609 1
+ 5 8736
= 8746 8747
spec 22 8591 5126
spec 8748 51 8749
subst 8618 8623 8620 8745 8750
subst 8618 8620 8593 8621 8751
refl 8614
law 8753
subst 8617 8613 8593 8752 8754
+ 8610 1
+ 51 8746
= 8756 8757
spec 7214 8592 7215
spec 8758 51 8759
subst 8612 8614 8594 8755 8760
s 8593
= 1 8611
+ 8593 0
s 8764
+ 8610 0
s 8766
= 8767 193
add0 8593
law 8769
refl 8765
law 8771
subst 8768 8764 8593 8770 8772
addS 8593 0
law 8774
subst 8612 8765 8762 8773 8775
refl 8603
law 8777
subst 8763 8603 8762 8776 8778
= 8600 193
= 8599 1
+ 1 8577
+ 1 8782
+ 51 8783
* 216 8784
+ 5 339
+ 5 8786
+ 51 8787
* 5333 8788
= 8789 1
+ 1 8588
+ 8784 8791
+ 5 8605
+ 8788 8793
= 8794 1
+ 8783 8791
+ 51 8796
+ 8787 8793
+ 51 8798
= 8799 216
= 8798 1
+ 8782 8791
+ 1 8802
+ 8786 8793
+ 5 8804
= 8805 8
= 8804 1
+ 8577 8791
+ 1 8808
+ 339 8793
+ 5 8810
= 8811 8
+ 339 8
+ 5 8649
= 8813 8814
spec 8656 1 8657
spec 8815 8588 8816
refl 8809
law 8818
subst 8812 8808 8590 8817 8819
+ 8786 1
= 8821 8814
spec 22 8577 5126
spec 8822 8791 8823
subst 8807 8809 8591 8820 8824
refl 8803
law 8826
subst 8806 8802 8591 8825 8827
+ 8787 1
+ 5 8821
= 8829 8830
spec 22 8782 5126
spec 8831 8791 8832
subst 8801 8803 8592 8828 8833
refl 8797
law 8835
subst 8800 8796 8592 8834 8836
+ 8788 1
+ 51 8829
= 8838 8839
spec 7214 8783 7215
spec 8840 8791 8841
subst 8795 8797 8593 8837 8842
* 51 8784
* 1 8784
+ 8844 8845
* 51 8788
* 5 8788
+ 8847 8848
= 8849 1
+ 8784 8845
+ 8788 8848
= 8852 8838
= 8848 1
* 1 8783
+ 52 8855
* 5 8787
+ 2118 8857
= 8858 1
+ 1 8855
+ 5 8857
= 8861 8
= 8857 1
* 1 8782
+ 8577 8864
* 5 8786
+ 339 8866
= 8867 8649
* 5 8
+ 339 59
= 8869 8870
spec 73 1 2128
spec 8871 8577 8872
refl 8865
law 8874
subst 8868 8864 8587 8873 8875
spec 8871 8782 8872
subst 8863 8865 8588 8876 8877
refl 8860
law 8879
subst 8862 8855 8588 8878 8880
+ 1 8857
= 8858 8882
refl 8856
law 8884
subst 8883 52 1 2136 8885
subst 8859 8860 8791 8881 8886
spec 2143 8783 2144
subst 8854 8856 8791 8887 8888
refl 8851
law 8890
subst 8853 8845 8791 8889 8891
+ 1 8848
= 8849 8893
= 8847 1
* 51 8783
+ 7339 8896
* 51 8787
+ 7339 8898
= 8899 1
+ 51 8896
+ 51 8898
= 8902 216
= 8898 1
* 51 8782
+ 55 8905
* 51 8786
+ 5640 8907
= 8908 1
+ 1 8905
+ 5 8907
= 8911 8
= 8907 1
* 51 8577
+ 55 8914
* 51 339
+ 5640 8916
= 8917 1
+ 1 8914
+ 5 8916
= 8920 8
spec 56 8577 908
refl 8919
law 8923
subst 8921 8914 8577 8922 8924
+ 1 8916
= 8917 8926
refl 8915
law 8928
subst 8927 55 1 5727 8929
subst 8918 8919 8782 8925 8930
spec 6624 1 6625
spec 6623 8577 8932
subst 8913 8915 8782 8931 8933
refl 8910
law 8935
subst 8912 8905 8782 8934 8936
+ 1 8907
= 8908 8938
refl 8906
law 8940
subst 8939 55 1 5727 8941
subst 8909 8910 8783 8937 8942
spec 6623 8782 8932
subst 8904 8906 8783 8943 8944
refl 8901
law 8946
subst 8903 8896 8783 8945 8947
+ 1 8898
= 8899 8949
refl 8897
law 8951
subst 8950 7339 51 7354 8952
subst 8900 8901 8784 8948 8953
spec 7361 8783 7362
subst 8895 8897 8784 8954 8955
refl 8846
law 8957
subst 8894 8844 8784 8956 8958
subst 8850 8851 8792 8892 8959
spec 5337 1 5338
spec 5336 8784 8961
subst 8790 8846 8792 8960 8962
subst 8790 8792 8593 8843 8963
* 216 8595
* 5333 8598
= 8966 5334
= 8598 1
* 216 216
* 5333 5333
= 8970 1
+ 216 8782
spec 7213 8782 7807
* 1 216
+ 7359 8974
* 51 5333
* 5 5333
+ 8976 8977
= 8978 1
+ 216 8974
+ 5333 8977
= 8981 7212
= 8977 1
+ 52 8577
+ 2118 339
+ 1 339
= 8985 8986
refl 8984
law 8988
subst 8987 52 1 2136 8989
spec 2143 1 2144
subst 8983 8984 8782 8990 8991
refl 8980
law 8993
subst 8982 8974 8782 8992 8994
+ 1 8977
= 8978 8996
= 8976 1
+ 7339 5640
= 8999 1
+ 51 55
+ 51 5640
= 9002 216
refl 9001
law 9004
subst 9003 55 1 5727 9005
+ 1 5640
= 8999 9007
refl 7360
law 9009
subst 9008 7339 51 7354 9010
subst 9000 9001 216 9006 9011
spec 7361 1 7362
subst 8998 7360 216 9012 9013
refl 8975
law 9015
subst 8997 7359 216 9014 9016
subst 8979 8980 8972 8995 9017
spec 5336 216 8961
subst 8971 8975 8972 9018 9019
subst 8971 8972 8784 8973 9020
* 216 193
* 5333 6
= 9023 5334
refl 9022
law 9025
subst 9024 193 216 7830 9026
* 1 6
= 8598 9028
refl 8595
law 9030
subst 9029 193 216 7830 9031
subst 8968 9022 8969 9027 9032
subst 8968 8969 8784 9021 9033
refl 8965
law 9035
subst 8967 8595 8784 9034 9036
* 1 8598
= 8599 9038
refl 8596
law 9040
subst 9039 193 216 7830 9041
subst 8781 8965 8785 9037 9042
subst 8781 8785 8593 8964 9043
refl 8597
law 9045
subst 8780 8596 8593 9044 9046
subst 8602 8762 8603 8779 9047
subst 8602 8603 8594 8761 9048
subst 8601 8597 8594 9049 9046
+ 51 216
+ 51 8782
* 9051 9052
+ 51 5333
+ 51 8786
* 9054 9055
= 9056 1
+ 1 8791
+ 51 9058
+ 9052 9059
+ 5 8793
+ 51 9061
+ 9055 9062
= 9063 1
+ 8782 9059
+ 51 9065
+ 8786 9062
+ 51 9067
= 9068 216
= 9067 1
+ 8577 9059
+ 1 9071
+ 339 9062
+ 5 9073
= 9074 8
= 9073 1
+ 8577 9058
+ 51 9077
+ 339 9061
+ 51 9079
= 9080 216
= 9079 1
spec 8815 8791 8816
subst 9082 8809 8591 8820 9083
refl 9078
law 9085
subst 9081 9077 8591 9084 9086
spec 8651 9058 8658
subst 9076 9078 8619 9087 9088
refl 9072
law 9090
subst 9075 9071 8619 9089 9091
spec 8822 9059 8823
subst 9070 9072 8620 9092 9093
subst 9070 8620 8593 8621 9094
refl 9066
law 9096
subst 9069 9065 8593 9095 9097
+ 9055 1
+ 51 8821
= 9099 9100
spec 7214 8782 7215
spec 9101 9059 9102
subst 9064 9066 8594 9098 9103
* 51 9052
* 216 9052
+ 9105 9106
* 51 9055
* 5333 9055
+ 9108 9109
= 9110 1
+ 9052 9106
+ 9055 9109
= 9113 9099
= 9109 1
+ 1 8587
+ 9052 9116
+ 5 8604
+ 9055 9118
= 9119 1
+ 8782 9116
+ 51 9121
+ 8786 9118
+ 51 9123
= 9124 216
= 9123 1
+ 8577 9116
+ 1 9127
+ 339 9118
+ 5 9129
= 9130 8
spec 8815 8587 8816
refl 9128
law 9133
subst 9131 9127 8791 9132 9134
spec 8822 9116 8823
subst 9126 9128 9058 9135 9136
refl 9122
law 9138
subst 9125 9121 9058 9137 9139
spec 9101 9116 9102
subst 9120 9122 9059 9140 9141
* 1 9052
+ 9105 9143
* 5 9055
+ 9108 9145
= 9146 1
+ 9052 9143
+ 9055 9145
= 9149 9099
= 9145 1
+ 52 8864
+ 2118 8866
= 9153 1
+ 1 8864
+ 5 8866
= 9156 8
refl 9155
law 9158
subst 9157 8864 8587 8873 9159
+ 1 8866
= 9153 9161
refl 9152
law 9163
subst 9162 52 1 2136 9164
subst 9154 9155 9116 9160 9165
spec 2143 8782 2144
subst 9151 9152 9116 9166 9167
refl 9148
law 9169
subst 9150 9143 9116 9168 9170
+ 1 9145
= 9146 9172
= 9108 1
+ 7339 8905
+ 7339 8907
= 9176 1
+ 51 8905
+ 51 8907
= 9179 216
refl 9178
law 9181
subst 9180 8905 8782 8934 9182
= 9176 8938
refl 9175
law 9185
subst 9184 7339 51 7354 9186
subst 9177 9178 9052 9183 9187
spec 7361 8782 7362
subst 9174 9175 9052 9188 9189
refl 9144
law 9191
subst 9173 9105 9052 9190 9192
subst 9147 9148 9117 9171 9193
spec 5336 9052 8961
subst 9115 9144 9117 9194 9195
subst 9115 9117 9059 9142 9196
refl 9112
law 9198
subst 9114 9106 9059 9197 9199
+ 1 9109
= 9110 9201
refl 9107
law 9203
subst 9202 9105 9052 9190 9204
subst 9111 9112 9060 9200 9205
* 9054 1
+ 55 5334
= 9207 9208
spec 5337 216 5338
spec 9209 9052 9210
subst 9057 9107 9060 9206 9211
subst 9057 9060 8594 9104 9212
* 193 1
s 9214
* 9051 9215
* 9054 8584
= 9217 9207
= 8584 1
+ 8782 51
+ 8786 51
= 9221 1
+ 51 8577
+ 1 9223
spec 6656 8577 6658
+ 8577 51
+ 1 9226
+ 339 51
+ 5 9228
= 9229 8
= 8649 8986
spec 15 8577 908
spec 9231 51 9232
refl 9227
law 9234
subst 9230 9226 9223 9233 9235
spec 8822 51 8823
subst 9222 9227 9224 9236 9237
subst 9222 9224 9052 9225 9238
s 8782
= 1 9221
+ 8782 0
s 9242
+ 8786 0
s 9244
= 9245 193
add0 8782
law 9247
refl 9243
law 9249
subst 9246 9242 8782 9248 9250
addS 8782 0
law 9252
subst 9222 9243 9240 9251 9253
refl 9220
law 9255
subst 9241 9220 9240 9254 9256
= 8584 193
= 8583 1
* 216 1
* 5333 5
= 9261 1
+ 55 8577
+ 5640 339
= 9264 8986
refl 9263
law 9266
subst 9265 55 1 5727 9267
spec 5336 1 8961
subst 9262 9263 8782 9268 9269
= 8583 64
refl 9214
law 9272
subst 9271 193 216 7830 9273
subst 9259 9260 8782 9270 9274
refl 9215
law 9276
subst 9258 9214 8782 9275 9277
subst 9219 9240 9220 9257 9278
subst 9219 9220 9052 9239 9279
refl 9216
law 9281
subst 9218 9215 9052 9280 9282
* 1 8584
= 8585 9284
s 193
= 8582 1
+ 216 51
+ 5333 51
= 9289 1
+ 51 7811
+ 51 7779
= 9292 216
refl 9291
law 9294
subst 9293 7811 216 7813 9295
spec 7213 51 7807
subst 9290 9291 9051 9296 9297
s 216
= 1 9289
+ 216 0
s 9301
+ 5333 0
s 9303
= 9304 193
add0 216
law 9306
refl 9302
law 9308
subst 9305 9301 216 9307 9309
addS 216 0
law 9311
subst 9290 9302 9299 9310 9312
refl 9288
law 9314
subst 9300 9288 9299 9313 9315
= 8582 193
refl 9286
law 9318
subst 9317 193 216 7830 9319
subst 9287 9299 9288 9316 9320
subst 9287 9288 9051 9298 9321
* 9286 9215
refl 9323
law 9324
subst 9285 9286 9051 9322 9325
subst 8586 9216 9053 9283 9326
subst 8586 9053 8594 9213 9327
subst 8586 8594 8597 9050 9328
subst 8580 193 5 8581 9329
mp 8573 8574 9330
intro 9331
mp 8570 908 9332
intro 9333
gen 9334
mp 196 8563 9335
intro 9336
dne 9337
intro 9338
gen 9339
mp 347 8561 9340
intro 9341
spec 198 1 908
= 0 1
imp 9344 89
imp 229 9345
spec 189 0 908
spec 9346 1 9347
mp 229 9348 908
subst 843 1 0 908 1171
mp 9344 9349 9350
intro 9351
mp 192 9343 9352
intro 9353
gen 9354
mp 338 9342 9355
intro 9356
imp 316 89
all 9358
= 3731 17
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
imp 616 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
* 193 5
spec 300 9370 908
spec 9369 17 9371
imp 624 89
all 9373
imp 9374 89
spec 9373 1 908
imp 3738 624
* 381 1
+ 9378 5
= 9379 512
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
imp 2596 9384
imp 9385 89
imp 9386 3004
all 9387
= 309 519
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
imp 307 9393
imp 9394 89
= 519 318
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
imp 307 9400
imp 9401 89
imp 9395 9402
all 9403
all 9404
spec 329 112 908
spec 9405 17 9406
spec 9388 5 9407
spec 9377 1 9408
mp 316 9409 908
mp 325 9376 9410
intro 9411
mp 9375 908 9412
intro 9413
gen 9414
mp 9359 9372 9415
intro 9416
dne 9417
gen 9418
gen 9419
gen 9420
mp 336 9357 9421
intro 9422
mp 315 908 3877
intro 9424
dne 9425
mp 307 908 9426
mp 313 908 908
intro 9428
intro 9429
mp 315 908 9430
intro 9431
dne 9432
spec 464 1 908
= 364 1
= 1 3890
subst 9436 309 127 908 3901
subst 9435 309 318 3902 9437
mp 319 9434 9438
intro 9439
mp 466 908 9440
intro 9441
gen 9442
mp 312 9433 9443
intro 9444
dne 9445
mp 322 9427 9446
intro 9447
intro 9448
gen 9449
gen 9450
gen 9451
gen 9452
mp 330 9423 9453
intro 9454
= 289 168
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
imp 287 9460
imp 9461 89
imp 9462 89
all 9463
imp 9464 89
imp 299 9465
all 9466
= 7 168
imp 9468 89
all 9469
imp 9470 89
+ 8564 5
= 9472 0
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
imp 9471 9477
imp 9478 89
imp 9479 89
all 9480
imp 9481 89
ind 299
+ 58 0
= 9484 0
imp 9485 89
all 9486
imp 9487 89
imp 9488 89
imp 220 9489
imp 9490 89
spec 9480 0 908
mp 220 908 7744
* 193 0
+ 9494 0
= 9495 0
spec 9486 0 908
* 6 0
+ 9498 0
= 9499 1
mul0 193
law 9501
add0 9494
law 9503
subst 9500 9494 0 9502 9504
mp 9496 9497 9505
intro 9506
mp 9488 9493 9507
intro 9508
mp 9491 9492 9509
intro 9510
mp 9482 9483 9511
+ 571 5
= 9513 283
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
imp 6825 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
mp 293 908 908
intro 9524
intro 9525
mp 295 908 9526
intro 9527
dne 9528
+ 3942 5
= 9530 561
imp 9531 89
all 9532
imp 9533 89
imp 9534 89
imp 6920 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
= 6 283
imp 9541 89
s 168
+ 9543 1
= 9544 561
imp 9545 89
all 9546
imp 9547 89
+ 571 168
= 9549 283
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
imp 9548 9554
imp 9555 89
spec 9538 6 908
imp 7778 89
+ 801 1
= 9559 5
imp 9560 89
all 9561
imp 9562 89
imp 9558 9563
imp 3029 9564
spec 210 6 908
spec 9565 283 9566
mp 2972 9567 908
mp 9542 9568 908
mp 9548 908 9569
+ 288 6
= 9571 168
spec 9551 1 908
+ 568 168
= 9574 1
s 289
s 3924
= 9577 193
refl 9576
law 9579
subst 9578 289 17 908 9580
addS 288 5
law 9582
subst 9575 9576 168 9581 9583
mp 9572 9573 9584
intro 9585
mp 9553 9570 9586
intro 9587
mp 9556 9557 9588
intro 9589
mp 9540 908 9590
intro 9591
+ 571 0
= 9593 283
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
imp 4708 9598
imp 9599 89
spec 9538 0 908
spec 220 112 908
mp 4708 908 9602
* 283 193
+ 9604 0
= 9605 168
spec 9595 193 908
+ 4373 0
= 9608 1
+ 288 283
= 4213 1
+ 64 1
+ 64 168
= 9612 9613
= 1 561
= 1 168
refl 6
law 9617
subst 9616 6 283 908 9618
refl 283
law 9620
subst 9615 283 6 9619 9621
+ 58 6
refl 9623
law 9624
subst 9614 6 283 9622 9625
subst 9611 9571 168 9584 9626
mulS 283 1
law 9628
add0 9604
law 9630
subst 9609 9604 9610 9629 9631
subst 9609 9610 168 9627 9632
mp 9606 9607 9633
intro 9634
mp 9597 9603 9635
intro 9636
mp 9600 9601 9637
intro 9638
mp 9540 908 9639
intro 9640
mp 9542 9592 9641
intro 9642
dne 9643
mp 9540 908 9644
intro 9645
gen 9646
mp 292 9529 9647
intro 9648
dne 9649
intro 9650
mp 295 908 4102
intro 9652
dne 9653
mp 287 9651 9654
mp 9523 908 9655
intro 9656
gen 9657
mp 298 908 9658
intro 9659
dne 9660
intro 9661
gen 9662
mp 9467 9512 9663
gen 9664
mp 301 9455 9665
intro 9666
= 8 283
imp 9668 89
all 9669
imp 9670 89
imp 9671 268
imp 229 9672
all 9673
imp 9674 272
imp 9675 89
imp 9676 89
imp 229 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
imp 280 9682
all 9683
= 8 0
imp 9685 89
all 9686
imp 9687 89
imp 9688 268
imp 229 9689
all 9690
imp 9691 200
imp 9692 89
imp 9693 89
imp 229 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
ind 280
= 59 168
imp 9701 89
all 9702
imp 9703 89
imp 9688 9704
imp 229 9705
all 9706
imp 102 89
imp 9707 9708
imp 9709 89
imp 9710 89
imp 220 9711
imp 9712 89
spec 9697 193 908
= 216 0
imp 9715 89
all 9716
imp 9717 89
spec 181 0 908
imp 108 229
imp 225 9720
all 9721
spec 125 51 908
spec 9722 1 9723
spec 9721 0 9724
mp 229 9725 908
mp 9688 9726 908
mp 9718 9719 9727
intro 9728
dne 9729
intro 9730
intro 9731
gen 9732
mp 9707 908 9733
mp 102 9734 3713
intro 9735
mp 9710 9493 9736
intro 9737
mp 9713 9714 9738
intro 9739
mp 9699 9700 9740
= 8 561
imp 9742 89
all 9743
imp 9744 89
imp 9745 268
imp 229 9746
all 9747
imp 635 89
imp 9748 9749
imp 9750 89
imp 9751 89
imp 229 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
* 5 168
= 216 9758
imp 9759 89
all 9760
imp 9761 89
* 17 283
= 59 9763
imp 9764 89
all 9765
imp 9766 89
imp 9671 9767
imp 229 9768
all 9769
= 113 9758
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
imp 9770 9775
imp 9776 89
imp 9777 89
imp 9762 9778
imp 9779 89
spec 9755 9028 908
= 216 168
imp 9782 89
all 9783
imp 9784 89
spec 236 1 908
spec 235 6 9786
mp 229 9787 908
spec 220 5 908
mp 9785 9788 9789
mp 9762 908 9790
imp 9616 89
= 70 112
imp 9793 89
all 9794
imp 9795 89
= 70 148
imp 9797 89
all 9798
imp 9799 89
imp 9796 9800
spec 249 1 908
spec 248 5 9802
spec 9801 168 9803
imp 363 416
imp 229 9805
spec 9806 1 908
mp 229 9807 908
spec 251 17 7043
spec 209 168 4480
mp 9671 9810 908
mp 9792 9811 908
mp 287 9809 9812
mp 264 9808 9813
mp 268 9804 9814
mp 9767 908 9815
intro 9816
= 64 9758
spec 9765 5 908
= 891 9763
subst 843 1 168 908 1171
* 1 283
= 288 9822
spec 66 168 908
spec 9823 5 9824
subst 9820 168 1 9821 9825
mp 9818 9819 9826
intro 9827
mp 9767 908 9828
intro 9829
mp 9792 9817 9830
intro 9831
dne 9832
intro 9833
intro 9834
gen 9835
mp 9770 908 9836
= 8 9758
imp 9838 89
all 9839
imp 9840 89
spec 2743 1 2744
spec 4647 9028 9842
mp 121 9843 908
spec 259 1 908
spec 258 6 9845
mp 9785 9846 9789
mp 9841 9844 9847
mp 9774 9837 9848
intro 9849
mp 9777 9791 9850
intro 9851
mp 9780 9781 9852
intro 9853
intro 9854
mp 121 908 908
intro 9856
intro 9857
mp 273 908 9858
intro 9859
dne 9860
mp 121 9855 9861
intro 9862
mp 271 908 908
intro 9864
intro 9865
mp 273 908 9866
intro 9867
dne 9868
mp 271 9863 9869
intro 9870
mp 274 908 908
intro 9872
intro 9873
mp 276 908 9874
intro 9875
dne 9876
mp 274 9871 9877
intro 9878
mp 276 908 2929
intro 9880
dne 9881
mp 229 9879 9882
intro 9883
mp 277 9884 908
mp 9757 908 9885
intro 9886
gen 9887
mp 279 908 9888
intro 9889
dne 9890
intro 9891
gen 9892
mp 9684 9741 9893
gen 9894
mp 282 9667 9895
intro 9896
+ 1068 1
= 9898 69
imp 9899 89
all 9900
imp 9901 89
= 25 1068
imp 9903 89
all 9904
imp 9905 89
= 113 1069
imp 9907 89
all 9908
imp 9909 89
+ 1069 1
= 9911 5
imp 9912 89
all 9913
imp 9914 89
imp 9915 121
imp 9910 9916
spec 4648 2118 4649
spec 9917 59 9918
= 5 2118
spec 4487 2118 4488
= 1 1068
refl 2118
law 9923
subst 9922 2118 5 5200 9924
mp 9920 9921 9925
mp 9906 9919 9926
= 9911 148
imp 9928 89
all 9929
imp 9930 89
imp 229 9931
imp 6851 9932
= 147 1366
imp 9934 89
all 9935
imp 9936 89
imp 108 9937
imp 4700 9938
all 9939
= 913 112
imp 9941 89
all 9942
imp 9943 89
+ 1417 1
= 9945 148
imp 9946 89
all 9947
imp 9948 89
imp 108 9949
imp 9944 9950
all 9951
all 9952
spec 157 5 908
spec 9953 5 9954
spec 9940 51 9955
spec 9933 1 9956
mp 2964 9957 2966
mp 229 9958 908
mp 9902 9927 9959
intro 9960
gen 9961
gen 9962
mp 260 9897 9963
intro 9964
+ 7781 1
= 9966 7779
imp 9967 89
all 9968
imp 9969 89
= 5889 18
imp 9971 89
all 9972
imp 9973 89
imp 9974 4645
all 9975
spec 166 5 908
spec 9976 1 9977
spec 164 51 9978
= 169 7779
imp 9980 89
all 9981
imp 9982 89
= 9966 168
imp 9984 89
all 9985
imp 9986 89
+ 6171 1
= 9988 283
imp 9989 89
all 9990
imp 9991 89
= 9988 5
imp 9993 89
all 9994
imp 9995 89
imp 3029 9996
imp 9992 9997
+ 5345 1
= 9999 17
imp 10000 89
all 10001
imp 10002 89
= 9999 5
imp 10004 89
all 10005
imp 10006 89
imp 108 10007
imp 10003 10008
all 10009
spec 125 7779 908
spec 10010 6 10011
spec 9998 7811 10012
= 7779 6
imp 7783 9996
spec 110 7779 908
spec 10015 6 10016
subst 9616 6 5333 7800 9618
subst 7783 5333 6 10018 7780
mp 10014 10017 10019
mp 9987 10013 10020
= 7 7779
imp 10022 89
all 10023
imp 10024 89
= 665 168
imp 10026 89
all 10027
imp 10028 89
imp 186 3029
imp 10029 10030
spec 3042 193 3043
spec 10031 7811 10032
mp 173 10033 908
= 193 7811
imp 7810 186
spec 110 193 908
spec 10036 7811 10037
subst 7814 7811 216 7813 7828
subst 7810 216 7811 10039 7830
mp 10035 10038 10040
mp 10025 10034 10041
mp 9983 10021 10042
mp 9970 9979 10043
intro 10044
gen 10045
gen 10046
mp 253 9965 10047
intro 10048
= 5671 348
imp 10050 89
all 10051
imp 10052 89
* 112 64
= 10054 69
spec 10051 64 908
* 127 5821
= 10057 1
* 238 5
* 1366 17
= 10060 891
refl 10059
law 10062
subst 10061 238 17 908 10063
= 1 10060
spec 6528 1 6529
spec 6054 5 10066
subst 10065 10059 10054 10067 10063
subst 10058 10059 69 10064 10068
mp 10055 10056 10069
intro 10070
mp 10053 908 10071
intro 10072
gen 10073
mp 241 908 10074
intro 10075
dne 10076
intro 10077
gen 10078
gen 10079
gen 10080
mp 250 10049 10081
intro 10082
+ 7339 1
= 10084 69
imp 10085 89
all 10086
imp 10087 89
= 216 7339
imp 10089 89
all 10090
imp 10091 89
= 10084 5
imp 10093 89
all 10094
imp 10095 89
imp 10096 229
imp 10092 10097
spec 9722 7339 9723
spec 10098 59 10099
= 51 7339
= 51 1
imp 10102 229
spec 110 51 908
spec 10103 7339 10104
= 1 7339
refl 7339
law 10107
subst 10106 7339 51 7354 10108
mp 10101 10105 10109
mp 10092 10100 10110
= 10084 148
imp 10112 89
all 10113
imp 10114 89
imp 229 10115
imp 493 10116
= 4720 1366
imp 10118 89
all 10119
imp 10120 89
imp 108 10121
imp 359 10122
all 10123
spec 4735 5 4736
spec 10124 51 10125
spec 10117 1 10126
mp 225 10127 908
mp 229 10128 908
mp 10088 10111 10129
intro 10130
intro 10131
gen 10132
gen 10133
mp 237 10083 10134
intro 10135
imp 97 220
spec 175 0 908
spec 10137 1 10138
mp 97 10139 6807
gen 10140
mp 221 10136 10141
intro 10142
spec 3042 1 3043
spec 6801 5 10144
spec 3454 1 3455
mp 108 10146 908
mp 187 10147 908
mp 186 10145 10148
mp 204 10149 908
mp 3020 3021 10150
intro 10151
dne 10152
intro 10153
intro 10154
gen 10155
gen 10156
mp 215 10143 10157
intro 10158
mp 192 9343 908
= 562 112
imp 10161 89
all 10162
imp 10163 89
spec 10162 1 908
+ 561 5
= 10166 1
= 1 133
refl 135
law 10169
subst 10168 135 17 908 10170
subst 1444 17 135 10171 1682
= 10166 128
+ 51 2750
+ 112 193
+ 127 6
= 1 10176
= 10176 1
+ 112 216
+ 127 5333
= 10180 1
+ 51 113
+ 51 2534
= 10183 216
spec 5570 1 5571
refl 10182
law 10186
subst 10184 113 2750 10185 10187
+ 127 216
+ 51 128
= 10189 10190
spec 5582 51 5583
spec 10191 1 10192
subst 10181 10182 10174 10188 10193
= 10176 128
refl 10175
law 10196
subst 10195 193 216 7830 10197
subst 10178 10179 10174 10194 10198
subst 10177 10175 10174 10199 10197
+ 5966 1
+ 5316 5
= 10202 1
+ 5316 1
= 10204 10190
spec 7214 112 7215
spec 10205 1 10206
subst 10203 10182 10174 10188 10207
= 10166 13
refl 665
law 10210
subst 10209 283 5966 6189 10211
subst 10167 10201 10174 10208 10212
subst 10167 10174 10175 10200 10213
subst 10173 193 5 8581 10214
subst 10167 135 17 10172 10215
mp 6796 10165 10216
intro 10217
mp 10164 908 10218
intro 10219
gen 10220
mp 196 10160 10221
intro 10222
dne 10223
mp 6799 908 10224
intro 10225
= 112 113
= 1 6175
refl 7786
law 10229
subst 10228 7786 17 8199 10230
subst 10227 0 1 9350 10231
subst 1067 25 5 908 10232
mp 37 908 10233
intro 10234
dne 10235
mp 6799 908 10236
intro 10237
mp 192 10226 10238
intro 10239
dne 10240
mp 6799 908 10241
intro 10242
gen 10243
mp 107 908 10244
intro 10245
dne 10246
intro 10247
intro 10248
gen 10249
gen 10250
mp 211 10159 10251
intro 10252
imp 186 89
= 8 168
imp 10255 89
all 10256
imp 10257 89
imp 10254 10258
all 10259
imp 206 10260
all 10261
imp 97 89
imp 10263 9688
all 10264
ind 206
mp 97 908 6807
intro 10267
dne 10268
intro 10269
gen 10270
mp 10265 10266 10271
= 25 283
imp 10273 89
all 10274
imp 10275 89
spec 175 1 908
spec 174 17 10277
imp 9749 363
spec 10279 1 908
= 562 6
imp 10281 89
all 10282
imp 10283 89
imp 635 10284
spec 175 17 908
spec 10285 1 10286
mp 121 10287 908
subst 3039 193 5 8581 10288
mp 6799 908 10289
intro 10290
mp 272 10280 10291
mp 264 10278 10292
subst 9745 193 5 8581 10293
mp 10276 908 10294
intro 10295
gen 10296
mp 196 10160 10297
intro 10298
dne 10299
mp 10258 908 10300
intro 10301
spec 97 6 908
subst 9671 0 1 9350 10303
mp 10258 908 10304
intro 10305
mp 192 10302 10306
intro 10307
dne 10308
intro 10309
gen 10310
intro 10311
gen 10312
mp 10262 10272 10313
mp 207 10253 10314
intro 10315
= 193 0
imp 10317 89
= 6 193
imp 10319 89
all 10320
imp 10321 89
imp 10318 10322
imp 198 10323
all 10324
= 0 0
imp 10326 89
= 0 193
imp 10328 89
all 10329
imp 10330 89
imp 10327 10331
ind 198
refl 0
law 10334
mp 10326 908 10335
intro 10336
dne 10337
intro 10338
mp 10332 10333 10339
= 193 193
spec 10320 1 908
refl 193
law 10343
mp 10341 10342 10344
intro 10345
intro 10346
intro 10347
gen 10348
mp 10325 10340 10349
mp 199 10316 10350
intro 10351
mp 186 10145 908
spec 110 1 908
spec 109 5 10354
subst 1860 5 1 908 3486
mp 843 10355 10356
mp 204 10353 10357
mp 3020 3021 10358
intro 10359
intro 10360
gen 10361
gen 10362
mp 190 10352 10363
intro 10364
nz 1
law 10366
+ 5 193
= 10368 7784
+ 1 6
= 10370 7816
= 6 0
imp 10371 10372
+ 1 168
= 10374 13
= 168 5
imp 10375 10376
all 10377
spec 46 193 908
spec 10378 0 10379
spec 10373 5 10380
+ 17 6
= 10382 1
= 1 7786
refl 7784
law 10385
subst 10384 7784 5 7790 10386
subst 7762 5 7784 10387 908
+ 17 5333
= 10389 1
+ 17 216
= 10391 7772
spec 5423 51 5424
spec 10392 1 10393
subst 10390 6655 7759 7770 10394
= 10382 25
refl 10368
law 10397
subst 10396 193 216 7830 10398
subst 10383 6654 7759 10395 10399
subst 10383 7759 7 7805 10400
subst 10383 7 7784 10388 10401
mp 10369 10381 10402
mp 10317 10367 10403
mp 89 908 10404
intro 10405
gen 10406
mp 179 908 10407
intro 10408
dne 10409
intro 10410
gen 10411
mp 182 10365 10412
intro 10413
spec 10027 1 908
+ 283 5
= 10416 193
= 1 135
refl 25
law 10419
subst 10418 25 5 908 10420
subst 1860 5 25 10421 3486
= 10416 1
+ 51 42
s 25
s 135
= 1 10426
= 10426 1
+ 42 51
+ 5 112
+ 10430 51
= 10431 1
+ 1 7763
spec 6656 17 6658
+ 1 7781
+ 5 6171
= 10436 8
refl 10435
law 10438
subst 10437 7781 7763 8194 10439
+ 10430 1
= 10441 5421
spec 22 17 5126
spec 10442 51 10443
subst 10432 10435 10433 10440 10444
subst 10432 10433 10424 10434 10445
s 42
= 1 10431
+ 42 0
s 10449
+ 10430 0
s 10451
= 10452 193
add0 42
law 10454
refl 10450
law 10456
subst 10453 10449 42 10455 10457
addS 42 0
law 10459
subst 10432 10450 10447 10458 10460
refl 10429
law 10462
subst 10448 10429 10447 10461 10463
= 10426 193
spec 2751 1 2752
refl 10425
law 10467
subst 10465 25 42 10466 10468
subst 10428 10447 10429 10464 10469
subst 10428 10429 10424 10446 10470
subst 10427 10425 10424 10471 10468
+ 5966 5
= 10473 1
+ 51 135
= 10475 216
refl 7772
law 10477
subst 10476 25 42 10466 10478
= 10201 10182
spec 7214 17 7215
spec 10480 1 10481
subst 10474 7772 10424 10479 10482
= 10416 13
refl 169
law 10485
subst 10484 168 7763 8209 10486
subst 10423 7771 10424 10483 10487
subst 10423 10424 10425 10472 10488
subst 10417 25 5 10422 10489
mp 170 10415 10490
intro 10491
mp 10029 908 10492
intro 10493
gen 10494
mp 107 908 10495
intro 10496
dne 10497
intro 10498
gen 10499
gen 10500
mp 176 10414 10501
intro 10502
spec 130 1 908
+ 113 5
= 10505 18
= 5889 113
= 2534 112
imp 10507 10508
= 2364 8
= 2363 5
imp 10510 10511
all 10512
spec 40 113 908
spec 10513 17 10514
spec 10509 5 10515
+ 2534 17
= 10517 1
+ 1 10430
+ 133 5
= 1 10520
= 10520 1
+ 17 127
+ 10523 5
= 10524 1
+ 5 2750
spec 32 112 5439
+ 17 2534
= 10528 25
refl 5421
law 10530
subst 10529 113 2750 10185 10531
+ 10523 1
+ 17 128
= 10533 10534
spec 5085 112 5086
spec 10535 1 10536
subst 10525 5421 10526 10532 10537
subst 10525 10526 10519 10527 10538
= 10520 13
spec 5570 5 5571
refl 159
law 10542
subst 10540 135 10430 10541 10543
subst 10522 10441 10519 10539 10544
subst 10521 159 10519 10545 10543
+ 2750 5
+ 5 127
+ 10548 17
= 10549 1
+ 1 135
+ 5 133
= 10552 8
refl 10551
law 10554
subst 10553 135 10430 10541 10555
+ 10548 1
= 10557 5591
spec 22 112 5126
spec 10558 5 10559
subst 10550 10551 10519 10556 10560
= 10517 42
refl 10505
law 10563
subst 10562 113 2750 10185 10564
subst 10518 10547 10519 10561 10565
subst 10518 10519 159 10546 10566
subst 10518 159 18 908 10567
mp 10506 10516 10568
mp 114 10504 10569
intro 10570
mp 132 908 10571
intro 10572
gen 10573
mp 162 908 10574
intro 10575
dne 10576
intro 10577
gen 10578
gen 10579
gen 10580
mp 167 10503 10581
intro 10582
* 364 112
+ 10584 1
= 10585 146
imp 10586 89
all 10587
imp 10588 89
* 512 127
+ 10590 1
= 10591 10584
imp 10592 89
all 10593
imp 10594 89
+ 5797 5671
+ 10584 10596
= 10597 146
spec 10593 10596 908
+ 5822 64
+ 10590 10600
= 10601 6312
= 1 4977
refl 475
law 10604
subst 10603 475 127 908 10605
subst 3892 127 475 10606 3894
* 4977 5
+ 5822 10608
+ 10590 10609
* 4977 1
= 10610 10611
= 1 2534
refl 113
law 10614
subst 10613 113 17 908 10615
subst 1444 17 113 10616 1682
= 10610 1
+ 5797 5937
+ 1959 10619
+ 64 10620
* 475 113
* 4977 2534
= 1 10623
= 10623 1
+ 5 364
* 10626 2750
+ 17 512
* 10628 10548
= 10629 1
+ 64 5797
+ 1959 5937
+ 10631 10632
+ 5821 5822
* 127 512
+ 1979 10635
+ 10634 10636
= 10637 1
+ 5797 10632
+ 64 10639
+ 5822 10636
+ 5821 10641
= 10642 5840
+ 5822 1983
+ 1979 7199
= 10644 10645
spec 8253 1959 8254
spec 10646 5937 10647
refl 10640
law 10649
subst 10643 10639 10620 10648 10650
+ 10634 1
+ 5821 7199
= 10652 10653
spec 5957 5797 5958
spec 10654 10632 10655
subst 10638 10640 10621 10651 10656
* 5 2750
* 364 2750
+ 10658 10659
* 17 10548
* 512 10548
+ 10661 10662
= 10663 1
+ 10631 10659
+ 10634 10662
= 10666 10652
= 10662 1
+ 1440 10584
+ 1441 10590
= 10670 1
+ 1959 10584
+ 1979 10590
= 10673 1983
spec 2026 112 2027
refl 10672
law 10676
subst 10674 10584 5937 10675 10677
+ 1 10590
= 10670 10679
refl 10669
law 10681
subst 10680 1440 1959 2028 10682
subst 10671 10672 10632 10678 10683
spec 2103 112 2104
subst 10668 10669 10632 10684 10685
refl 10665
law 10687
subst 10667 10659 10632 10686 10688
+ 1 10662
= 10663 10690
= 10661 1
+ 59 5797
+ 69 5822
= 10694 8073
refl 10693
law 10696
subst 10695 59 64 7259 10697
spec 5191 1 5192
spec 72 112 10699
subst 10692 10693 10631 10698 10700
refl 10660
law 10702
subst 10691 10658 10631 10701 10703
subst 10664 10665 10633 10689 10704
* 10628 1
+ 70 1442
= 10706 10707
* 135 1
+ 238 59
= 10709 10710
all 10711
spec 80 5 908
spec 10712 364 10713
spec 10708 2750 10714
subst 10630 10660 10633 10705 10715
subst 10630 10633 10621 10657 10716
* 10626 113
* 10628 2534
= 10719 10706
refl 10718
law 10721
subst 10720 113 2750 10185 10722
* 1 2534
= 10623 10724
spec 5278 5 5279
refl 10622
law 10727
subst 10725 475 10626 10726 10728
subst 10625 10718 10627 10723 10729
subst 10625 10627 10621 10717 10730
subst 10624 10622 10621 10731 10728
+ 1959 5797
+ 64 10733
+ 5937 10734
+ 1979 5822
+ 5821 10736
+ 10635 10737
= 10738 1
+ 5937 10733
+ 64 10740
+ 10635 10736
+ 5821 10742
= 10743 5840
= 10742 1
+ 5937 5797
+ 1959 10746
+ 10635 5822
+ 1979 10748
= 10749 1983
+ 10635 1
+ 1 10635
= 10751 10752
spec 15 5937 908
spec 10753 5797 10754
refl 10747
law 10756
subst 10750 10746 10619 10755 10757
+ 10635 1983
+ 1979 10751
= 10759 10760
* 364 519
+ 10762 8
+ 10762 1
+ 5 10764
= 10763 10765
all 10766
spec 34 5937 908
spec 10767 1959 10768
spec 10761 5797 10769
subst 10745 10747 10620 10758 10770
refl 10741
law 10772
subst 10744 10740 10620 10771 10773
+ 10635 5840
+ 5821 10751
= 10775 10776
spec 10767 64 10768
spec 10777 10733 10778
subst 10739 10741 10621 10774 10779
* 475 1
+ 5797 10781
+ 5937 10782
+ 10635 10609
= 10784 10751
= 10609 1
+ 64 1959
+ 5797 10787
+ 5821 1979
+ 5822 10789
= 10790 1
+ 5797 1959
+ 64 10792
+ 5822 1979
+ 5821 10794
= 10795 5840
spec 8074 1959 8075
refl 10793
law 10798
subst 10796 10792 10733 10797 10799
+ 5822 5840
= 10801 10653
spec 8253 64 8254
spec 10802 1959 10803
subst 10791 10793 10734 10800 10804
= 10609 7199
= 10608 1
* 10626 1
* 10628 5
= 10809 1
+ 59 1440
+ 69 1441
= 10812 1
+ 64 1440
+ 5821 1441
= 10815 5840
refl 10814
law 10817
subst 10816 1440 1959 2028 10818
= 10812 5659
refl 10811
law 10821
subst 10820 59 64 7259 10822
subst 10813 10814 10787 10819 10823
spec 10708 1 10714
subst 10810 10811 10787 10824 10825
= 10608 64
refl 10781
law 10828
subst 10827 475 10626 10726 10829
subst 10807 10808 10787 10826 10830
refl 10782
law 10832
subst 10806 10781 10787 10831 10833
subst 10786 10788 10734 10805 10834
refl 10783
law 10836
subst 10785 10782 10734 10835 10837
+ 1 10609
= 10610 10839
+ 10584 10782
refl 10841
law 10842
subst 10840 10584 5937 10675 10843
subst 10618 10783 10735 10838 10844
subst 10618 10735 10621 10780 10845
subst 10618 10621 10622 10732 10846
subst 10612 113 17 10617 10847
subst 10602 475 127 10607 10848
mp 10598 10599 10849
intro 10850
mp 10595 908 10851
intro 10852
gen 10853
mp 116 908 10854
intro 10855
dne 10856
mp 10589 908 10857
intro 10858
gen 10859
mp 131 908 10860
intro 10861
dne 10862
intro 10863
intro 10864
gen 10865
gen 10866
gen 10867
gen 10868
mp 158 10583 10869
intro 10870
+ 817 1
= 10872 133
imp 10873 89
all 10874
imp 10875 89
+ 823 1
= 10877 817
imp 10878 89
all 10879
imp 10880 89
+ 817 8
= 10882 133
spec 10879 8 908
+ 823 18
= 10885 2750
+ 4977 1
= 10885 10887
= 10885 1
+ 112 364
+ 5 10890
+ 1 10891
+ 475 113
+ 4977 2534
= 1 10894
= 10894 1
+ 10626 2750
+ 10628 10548
= 10898 1
+ 1 10890
+ 5 10900
spec 32 10890 5439
+ 364 2750
+ 5 10903
+ 512 10548
+ 17 10905
= 10906 25
= 10905 1
+ 1 817
+ 5 823
= 10910 8
spec 5278 112 5279
refl 10909
law 10913
subst 10911 817 10890 10912 10914
+ 519 8
+ 5 959
= 10916 10917
all 10918
spec 34 364 908
spec 10919 1 10920
spec 2159 112 10921
subst 10908 10909 10900 10915 10922
refl 10904
law 10924
subst 10907 10903 10900 10923 10925
+ 10628 1
+ 17 918
= 10927 10928
spec 5085 364 5086
spec 10929 2750 10930
subst 10899 10904 10901 10926 10931
subst 10899 10901 10892 10902 10932
+ 10626 113
+ 10628 2534
= 10935 10927
refl 10934
law 10937
subst 10936 113 2750 10185 10938
+ 1 2534
= 10894 10940
refl 10893
law 10942
subst 10941 475 10626 10726 10943
subst 10896 10934 10897 10939 10944
subst 10896 10897 10892 10933 10945
subst 10895 10893 10892 10946 10943
+ 10890 13
+ 2109 5135
= 10949 1
+ 1 10626
+ 112 10951
+ 5 10628
+ 127 10953
= 10954 1
+ 112 10626
+ 1 10956
+ 127 10628
+ 5 10958
= 10959 8
+ 127 25
= 10961 10534
spec 5582 5 5583
spec 10962 364 10963
refl 10957
law 10965
subst 10960 10956 10891 10964 10966
spec 5592 10626 5593
subst 10955 10957 10892 10967 10968
+ 364 13
+ 112 10970
+ 512 5135
+ 127 10972
= 10973 128
= 10972 1
+ 1 475
+ 5 4977
= 10977 8
refl 10976
law 10979
subst 10978 475 10626 10726 10980
spec 2159 5 10921
subst 10975 10976 10951 10981 10982
refl 10971
law 10984
subst 10974 10970 10951 10983 10985
+ 2109 1
+ 127 918
= 10987 10988
+ 475 1
= 10990 5579
all 10991
spec 23 112 908
spec 10992 364 10993
spec 10989 13 10994
subst 10950 10971 10952 10986 10995
subst 10950 10952 10892 10969 10996
+ 10890 8
+ 2109 18
= 10999 10987
refl 10998
law 11001
subst 11000 8 13 5381 11002
+ 1 18
= 10885 11004
refl 10882
law 11006
subst 11005 817 10890 10912 11007
subst 10889 10998 10948 11003 11008
subst 10889 10948 10892 10997 11009
subst 10889 10892 10893 10947 11010
subst 10888 113 17 10617 11011
subst 10886 475 127 10607 11012
mp 10883 10884 11013
intro 11014
mp 10881 908 11015
intro 11016
gen 11017
mp 116 908 11018
intro 11019
dne 11020
mp 10876 908 11021
intro 11022
gen 11023
mp 131 908 11024
intro 11025
dne 11026
intro 11027
intro 11028
gen 11029
gen 11030
gen 11031
gen 11032
mp 145 10871 11033
intro 11034
= 5590 17
spec 9942 8 908
+ 364 18
= 11038 1
= 11038 13
= 1 2363
subst 11041 2534 112 908 2540
refl 112
law 11043
subst 6998 112 2534 11042 11044
+ 1 10548
+ 2363 5
= 1 11047
= 11047 1
+ 2747 5
= 11050 1
+ 5 3926
spec 32 127 5439
+ 17 475
= 11054 25
spec 5346 1 5347
refl 5591
law 11057
subst 11055 128 3926 11056 11058
+ 2747 1
+ 17 913
= 11060 11061
spec 5085 127 5086
spec 11062 1 11063
subst 11051 5591 11052 11059 11064
subst 11051 11052 11046 11053 11065
= 11047 13
spec 5346 5 5347
refl 5889
law 11069
subst 11067 2534 10548 11068 11070
subst 11049 10557 11046 11066 11071
subst 11048 5889 11046 11072 11070
+ 127 13
+ 364 5135
= 11075 1
+ 5 2363
= 11077 8
refl 10940
law 11079
subst 11078 2534 10548 11068 11080
spec 2160 1 2161
spec 5581 5 11082
subst 11076 10940 11046 11081 11083
= 11038 913
refl 5590
law 11086
subst 11085 8 13 5381 11087
subst 11039 11074 11046 11084 11088
subst 11039 11046 5889 11073 11089
subst 11040 2534 112 11045 11090
subst 11039 113 17 10617 11091
mp 11036 11037 11092
intro 11093
mp 9944 908 11094
intro 11095
gen 11096
mp 116 908 11097
intro 11098
dne 11099
mp 4645 908 11100
intro 11101
gen 11102
mp 116 908 11103
intro 11104
dne 11105
intro 11106
intro 11107
gen 11108
gen 11109
gen 11110
mp 126 11035 11111
intro 11112
= 7784 1
spec 106 0 908
= 7786 1
subst 11116 5 1 908 7790
mp 11114 11115 11117
intro 11118
intro 11119
gen 11120
gen 11121
mp 111 11113 11122
intro 11123
= 7811 193
spec 100 51 908
= 1 6
subst 11127 193 216 7830 10344
subst 7815 216 193 11128 7813
mp 11125 11126 11129
intro 11130
gen 11131
mp 103 11124 11132
intro 11133
spec 95 1 908
spec 3 1 908
mp 3 11135 11136
intro 11137
gen 11138
mp 98 11134 11139
intro 11140
= 7816 1
spec 90 0 908
mp 11142 11143 7820
intro 11144
gen 11145
mp 93 11141 11146
intro 11147
* 69 193
* 5 193
* 17 11150
= 11149 11151
imp 84 11152
all 11153
* 59 0
* 1 0
* 5 11156
= 11155 11157
ind 84
* 69 0
= 11160 1
* 5 0
* 17 0
= 11163 70
= 1 11162
mul0 1
law 11166
refl 11156
law 11168
subst 11165 11156 0 11167 11169
refl 11162
law 11171
subst 11164 0 11156 11170 11172
= 1 11163
mul0 5
law 11175
subst 11174 11162 0 11176 11172
subst 9344 11162 11157 11173 11177
mul0 59
law 11179
subst 11161 0 11157 11178 11180
mp 11158 11159 11181
* 348 6
= 11183 1
+ 82 69
* 348 5
+ 11186 348
= 11187 1
+ 83 69
+ 8503 348
= 11190 1
+ 59 5
* 17 11192
+ 69 17
* 112 11194
= 11195 238
* 17 6
= 1 11197
mulS 5 1
law 11199
refl 11150
law 11201
subst 11198 11150 11192 11200 11202
refl 11193
law 11204
subst 11196 11192 11150 11203 11205
= 1 11195
+ 69 1
* 112 11208
+ 8503 238
= 11209 11210
spec 6022 59 6023
spec 11211 5 11212
subst 11207 11193 11189 11213 11205
subst 11191 11193 11151 11206 11214
= 11187 7564
refl 11185
law 11217
subst 11216 82 83 908 11218
subst 11188 11189 11151 11215 11219
mulS 69 1
law 11221
subst 11184 11185 11151 11220 11222
intro 11223
gen 11224
mp 11154 11182 11225
gen 11226
gen 11227
mp 87 11148 11228
intro 11229
+ 112 17
* 11231 5
= 11232 1
* 1 18
* 5 11231
= 11235 1
+ 891 64
+ 5797 5821
= 11238 1
+ 70 64
+ 148 5821
+ 148 1
= 11241 11242
spec 66 1 908
spec 65 5 11244
refl 11240
law 11246
subst 11243 64 59 11245 11247
+ 1 5821
= 11238 11249
spec 65 17 11244
refl 11237
law 11252
subst 11250 891 70 11251 11253
subst 11239 11240 77 11248 11254
* 5 113
+ 5797 59
= 11256 11257
spec 73 17 2128
spec 11258 5 11259
subst 11236 11237 77 11255 11260
* 11231 1
* 1 11231
= 11262 11263
spec 66 18 908
spec 11264 1 11265
subst 11233 11234 77 11261 11266
gen 11267
gen 11268
gen 11269
mp 81 11230 11270
intro 11271
* 17 10368
* 17 193
+ 69 11274
= 11273 11275
imp 72 11276
all 11277
* 5 7816
+ 59 11162
= 11279 11280
ind 72
* 17 7784
= 11283 1
= 69 1
+ 59 0
+ 69 0
= 11287 11208
refl 11286
law 11289
subst 11288 0 11162 11177 11290
= 1 11287
add0 59
law 11293
subst 11292 11286 59 11294 11290
subst 11285 11286 11280 11291 11295
= 11283 70
refl 11279
law 11298
subst 11297 7816 1 7820 11299
subst 11284 59 11280 11296 11300
mp 11281 11282 11301
* 112 10382
= 11303 1
* 17 9
s 18
* 112 11306
= 11307 1
+ 68 17
* 112 18
+ 11310 112
= 11311 1
+ 71 17
+ 348 148
+ 11314 112
= 11315 1
+ 70 17
+ 69 11317
+ 148 112
+ 348 11319
+ 348 1
= 11320 11321
* 112 6
= 1 11323
mulS 17 1
law 11325
refl 11274
law 11327
subst 11324 11274 11317 11326 11328
refl 11318
law 11330
subst 11322 11317 11274 11329 11331
+ 11314 1
+ 348 11242
= 11333 11334
+ 5792 5
+ 11336 1
+ 5792 8
= 11337 11338
all 11339
spec 23 69 908
spec 11340 70 11341
spec 11335 17 11342
subst 11316 11318 11275 11332 11343
= 11311 2750
refl 11309
law 11346
subst 11345 68 71 908 11347
subst 11312 11313 11275 11344 11348
mulS 17 8
law 11350
subst 11308 11309 11275 11349 11351
= 11303 238
addS 5 1
law 11354
refl 11273
law 11356
subst 11353 10368 9 11355 11357
subst 11304 11305 11275 11352 11358
intro 11359
gen 11360
mp 11278 11302 11361
gen 11362
gen 11363
mp 75 11272 11364
intro 11365
= 11150 9370
imp 65 11367
all 11368
= 11156 48
ind 65
= 11162 1
* 0 5
= 1 11373
spec 49 1 908
refl 48
law 11376
subst 11374 48 0 11375 11377
subst 11372 0 48 11378 11167
mp 11370 11371 11379
= 11197 1
= 11194 1
+ 64 5
* 6 17
= 1 11384
spec 62 1 908
spec 61 5 11386
refl 9370
law 11388
subst 11385 9370 11383 11387 11389
= 11194 42
refl 11192
law 11392
subst 11391 59 64 908 11393
subst 11382 11383 9370 11390 11394
subst 11381 11192 9370 11395 11200
intro 11396
gen 11397
mp 11369 11380 11398
gen 11399
mp 67 11366 11400
intro 11401
* 6 193
+ 11150 193
= 11403 11404
imp 61 11405
all 11406
+ 11156 0
= 9494 11408
ind 61
= 9498 1
+ 11162 0
= 1 11412
add0 11156
law 11414
refl 11408
law 11416
subst 11413 11408 11156 11415 11417
subst 9344 11156 11408 11418 11170
subst 11411 0 11408 11419 9502
mp 11409 11410 11420
* 168 6
= 11422 1
+ 8038 168
= 11424 1
+ 60 6
+ 69 5
+ 11427 168
= 11428 1
+ 60 5
s 11430
+ 11427 17
s 11432
= 11433 1
+ 11192 1
s 11435
+ 11194 5
s 11437
= 11438 1
+ 11192 193
+ 11194 6
= 11441 10370
refl 11440
law 11443
subst 11442 11192 11150 11203 11444
= 1 11441
addS 11192 1
law 11447
subst 11446 11440 11436 11448 11444
subst 11439 11440 11404 11445 11449
= 11433 193
+ 11427 1
+ 11208 5
= 11452 11453
+ 445 1
+ 11321 5
= 11455 11456
all 11457
spec 29 59 908
spec 11458 1 11459
spec 11454 5 11460
refl 11431
law 11462
subst 11451 11430 11435 11461 11463
subst 11434 11436 11404 11450 11464
addS 60 5
law 11466
subst 11429 11431 11404 11465 11467
= 11424 10374
subst 11469 58 60 908 9625
subst 11425 11426 11404 11468 11470
mulS 6 1
law 11472
subst 11423 9623 11404 11471 11473
intro 11474
gen 11475
mp 11407 11421 11476
gen 11477
mp 63 11402 11478
intro 11479
* 51 193
= 11481 193
imp 56 11482
all 11483
* 51 0
= 11485 0
ind 56
mul0 51
law 11488
mp 11486 11487 11489
* 51 6
= 11491 1
+ 55 51
+ 5640 51
= 11494 1
+ 55 0
s 11496
+ 5640 0
s 11498
= 11499 1
s 55
s 5640
= 11502 193
refl 11501
law 11504
subst 11503 55 1 908 11505
= 11499 193
add0 55
law 11508
refl 11497
law 11510
subst 11507 11496 55 11509 11511
subst 11500 11501 193 11506 11512
addS 55 0
law 11514
subst 11495 11497 193 11513 11515
mulS 51 1
law 11517
subst 11492 11493 193 11516 11518
intro 11519
gen 11520
mp 11484 11490 11521
mp 57 11480 11522
intro 11523
= 2118 1
+ 11156 1
+ 11162 5
= 11527 1
= 11527 13
refl 11526
law 11530
subst 11529 11156 0 11167 11531
subst 11528 2 1 11136 11532
mulS 1 0
law 11534
subst 11525 11526 1 11533 11535
gen 11536
mp 54 11524 11537
intro 11538
* 0 193
= 11540 0
imp 49 11541
all 11542
* 0 0
= 11544 0
ind 49
mul0 0
law 11547
mp 11545 11546 11548
* 0 6
= 11550 1
+ 48 0
+ 11373 0
= 11553 1
add0 48
law 11555
subst 11554 48 0 908 11556
mulS 0 1
law 11558
subst 11551 11552 0 11557 11559
intro 11560
gen 11561
mp 11543 11549 11562
mp 50 11539 11563
intro 11564
= 113 25
imp 11566 3923
= 128 8
= 127 5
imp 11568 11569
all 11570
spec 40 17 908
spec 11571 5 11572
spec 11567 1 11573
= 135 1
= 10430 1
spec 14 5 7812
subst 11576 13 8 11577 908
subst 11575 42 8 11578 10466
mp 36 11574 11579
intro 11580
gen 11581
gen 11582
gen 11583
mp 47 11565 11584
intro 11585
+ 17 193
= 11587 10368
imp 11588 37
imp 38 11589
all 11590
= 7784 7816
imp 11592 104
ind 38
subst 11116 7816 1 7820 908
subst 1066 7784 1 11595 10387
intro 11596
mp 11593 11594 11597
= 10425 9
inj 25 8
law 11600
+ 112 6
= 11602 1
subst 11603 10368 9 11355 908
= 1 11602
addS 17 1
law 11606
refl 11587
law 11608
subst 11605 11587 10425 11607 11609
subst 10428 11587 9 11604 11610
mp 11599 11601 11611
mp 36 908 11612
intro 11613
intro 11614
gen 11615
mp 11591 11598 11616
gen 11617
gen 11618
mp 41 11586 11619
intro 11620
+ 112 18
= 11622 1
+ 11231 5
= 11624 1
+ 5135 1
+ 17 112
+ 11627 1
= 11628 5867
spec 5085 17 5086
spec 11629 1 11630
= 11624 13
spec 2751 5 2752
refl 19
law 11634
subst 11632 18 5135 11633 11635
subst 11625 11626 31 11631 11636
= 1 11624
+ 11231 1
= 11639 5866
spec 5891 5 5892
spec 11640 1 11641
subst 11638 19 20 11642 11635
subst 11623 19 31 11637 11643
gen 11644
gen 11645
gen 11646
mp 35 11621 11647
intro 11648
+ 17 13
+ 135 17
= 1 11651
spec 5891 1 5892
spec 5084 5 11653
refl 26
law 11655
subst 11652 26 11650 11654 11656
= 11622 113
refl 20
law 11659
subst 11658 8 13 5381 11660
subst 11623 11650 26 11657 11661
subst 11625 20 26 11662 11642
gen 11663
gen 11664
gen 11665
mp 30 11649 11666
intro 11667
+ 18 193
+ 17 10368
= 11669 11670
imp 21 11671
all 11672
+ 8 0
+ 5 7816
= 11674 11675
ind 21
+ 18 0
= 11678 1
= 18 25
= 1 7784
refl 7816
law 11682
subst 11681 7816 1 7820 11683
refl 8
law 11685
subst 11680 1 7816 11684 11686
add0 8
law 11688
subst 11679 8 11675 11687 11689
mp 11676 11677 11690
+ 11231 6
= 11692 1
s 19
s 11624
= 11695 1
s 20
s 11622
= 11698 1
+ 17 9
+ 112 11306
= 11701 113
= 1 10382
subst 11703 10368 9 11355 10398
refl 11700
law 11705
subst 11702 9 10368 11704 11706
= 1 11701
addS 17 8
law 11709
subst 11708 11700 11697 11710 11706
subst 11699 11700 11670 11707 11711
= 11695 193
refl 11694
law 11714
subst 11713 19 20 908 11715
subst 11696 11697 11670 11712 11716
addS 18 1
law 11718
subst 11693 11694 11670 11717 11719
intro 11720
gen 11721
mp 11673 11691 11722
gen 11723
gen 11724
mp 24 11668 11725
intro 11726
= 10368 7754
imp 14 11728
all 11729
= 7816 2
ind 14
+ 0 5
= 1 11733
refl 2
law 11735
subst 11734 2 1 11136 11736
subst 11114 1 2 11737 7820
mp 11731 11732 11738
= 11306 1
s 13
= 1 7757
spec 11 1 908
spec 10 5 11743
subst 11742 7754 11741 11744 7832
= 11306 193
refl 9
law 11747
subst 11746 8 13 908 11748
subst 11740 11741 7754 11745 11749
subst 10383 9 7754 11750 11355
intro 11751
gen 11752
mp 11730 11739 11753
gen 11754
mp 16 11727 11755
intro 11756
+ 6 193
s 10368
= 11758 11759
imp 10 11760
all 11761
+ 193 0
= 11763 7817
ind 10
+ 6 0
= 11766 1
subst 10319 1 7816 11684 10344
add0 193
law 11769
subst 11767 193 7817 11768 11770
mp 11764 11765 11771
+ 168 6
= 11773 1
s 7
s 7760
= 11776 1
s 9
s 11306
= 11779 193
refl 11778
law 11781
subst 11780 9 10368 11704 11782
= 11776 193
refl 11775
law 11785
subst 11784 7 9 908 11786
subst 11777 11778 11759 11783 11787
addS 6 1
law 11789
subst 11774 11775 11759 11788 11790
intro 11791
gen 11792
mp 11762 11772 11793
gen 11794
mp 12 11757 11795
intro 11796
+ 0 193
= 11798 193
imp 3 11799
all 11800
+ 0 0
= 11802 0
ind 3
add0 0
law 11805
mp 11803 11804 11806
+ 0 6
= 11808 1
s 2
s 11733
= 11811 193
refl 11810
law 11813
subst 11812 2 1 908 11814
addS 0 1
law 11816
subst 11809 11810 193 11815 11817
intro 11818
gen 11819
mp 11801 11807 11820
mp 4 11797 11821"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ 0) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + n11)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (n7 + n9))) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (Nat.succ (n7 + n9))) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = (Nat.succ (n7 + n9)))))) → False)) → False) → (n11 = (n10 * (Nat.succ (n7 + n9))))) → (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (n7 + n9))) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (Nat.succ (n7 + n9))) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = (Nat.succ (n7 + n9)))))) → False)) → False) → False) → (n11 = n10)) → False)) → False))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n11)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (n7 + n9))) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (Nat.succ (n7 + n9))) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = (Nat.succ (n7 + n9)))))) → False)) → False) → (n11 = (n10 * (Nat.succ (n7 + n9))))) → (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (n7 + n9))) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (Nat.succ (n7 + n9))) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = (Nat.succ (n7 + n9)))))) → False)) → False) → False) → (n11 = n10)) → False)) → False))))))) → (n5 = (n8 * n6))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ 0) * n1))) + n8)))) → (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + n11)))) → ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (n7 + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (Nat.succ (n7 + n9)))) → (((n12 = (Nat.succ 0)) → False) → (n12 = (Nat.succ (n7 + n9))))))) → (n11 = (n10 * (Nat.succ (n7 + n9))))) ∧ ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (n7 + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (Nat.succ (n7 + n9)))) → (((n12 = (Nat.succ 0)) → False) → (n12 = (Nat.succ (n7 + n9))))))) → False) → (n11 = n10))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n11)))) → ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (n7 + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (Nat.succ (n7 + n9)))) → (((n12 = (Nat.succ 0)) → False) → (n12 = (Nat.succ (n7 + n9))))))) → (n11 = (n10 * (Nat.succ (n7 + n9))))) ∧ ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (n7 + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (Nat.succ (n7 + n9)))) → (((n12 = (Nat.succ 0)) → False) → (n12 = (Nat.succ (n7 + n9))))))) → False) → (n11 = n10))))))))) → (n5 = (n8 * n6)))))))))))))))))) :=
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
