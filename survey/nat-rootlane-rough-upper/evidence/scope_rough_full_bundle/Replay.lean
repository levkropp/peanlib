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
* 83 26
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 33 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
* 83 4
s 101
= 85 102
imp 103 10
all 104
imp 105 10
v n5
* 2 102
+ 108 83
= 107 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 106 114
imp 115 10
* 1 26
s 117
= 25 118
imp 119 10
all 120
imp 121 10
* 2 118
+ 123 14
= 33 124
imp 125 10
all 126
imp 127 10
imp 128 10
imp 122 129
imp 130 10
* 1 4
s 132
= 32 133
imp 134 10
all 135
imp 136 10
* 2 133
+ 138 6
= 107 139
imp 140 10
all 141
imp 142 10
imp 143 10
imp 137 144
imp 145 10
= 3 26
imp 147 10
all 148
imp 149 10
v n9
* 1 151
s 152
= 25 153
imp 154 10
all 155
imp 156 10
v n10
* 2 153
+ 159 14
= 158 160
imp 161 10
all 162
imp 163 10
imp 164 10
imp 157 165
imp 166 10
* 1 33
s 168
= 32 169
imp 170 10
all 171
imp 172 10
* 2 169
+ 174 6
= 40 175
imp 176 10
all 177
imp 178 10
imp 179 10
imp 173 180
imp 181 10
= 6 82
= 14 82
imp 183 184
+ 83 2
= 186 14
imp 187 10
all 188
imp 189 10
= 32 0
imp 191 10
all 192
imp 193 10
* 14 0
+ 195 2
= 196 6
imp 197 10
imp 194 198
imp 199 10
imp 200 10
all 201
imp 202 10
imp 190 203
imp 204 10
imp 185 205
imp 206 10
* 14 2
= 208 6
imp 209 10
all 210
imp 211 10
* 14 4
s 213
+ 214 2
s 107
s 216
v n11
* 217 218
s 219
= 215 220
imp 221 10
all 222
imp 223 10
v n12
* 2 220
+ 226 213
= 225 227
imp 228 10
all 229
imp 230 10
imp 231 10
imp 224 232
imp 233 10
* 217 151
s 235
= 32 236
imp 237 10
all 238
imp 239 10
* 2 236
+ 241 6
= 158 242
imp 243 10
all 244
imp 245 10
imp 246 10
imp 240 247
imp 248 10
imp 249 10
imp 234 250
imp 251 10
imp 252 10
imp 212 253
imp 254 10
imp 255 10
imp 207 256
imp 257 10
imp 258 10
all 259
imp 260 10
imp 261 10
all 262
imp 263 10
imp 182 264
imp 167 265
imp 150 266
all 267
all 268
all 269
= 6 2
imp 270 271
imp 146 272
imp 131 273
imp 116 274
imp 100 275
all 276
all 277
all 278
all 279
all 280
all 281
all 282
* 83 107
s 284
= 85 285
imp 286 10
all 287
imp 288 10
* 2 285
+ 290 83
= 26 291
imp 292 10
all 293
imp 294 10
imp 295 10
imp 289 296
imp 297 10
* 24 107
s 299
= 32 300
imp 301 10
all 302
imp 303 10
* 2 300
+ 305 6
= 26 306
imp 307 10
all 308
imp 309 10
imp 310 10
imp 304 311
imp 312 10
= 3 107
imp 314 10
all 315
imp 316 10
* 1 40
s 318
= 25 319
imp 320 10
all 321
imp 322 10
* 2 319
+ 324 14
= 151 325
imp 326 10
all 327
imp 328 10
imp 329 10
imp 323 330
imp 331 10
= 32 118
imp 333 10
all 334
imp 335 10
+ 123 6
= 33 337
imp 338 10
all 339
imp 340 10
imp 341 10
imp 336 342
imp 343 10
* 6 14
s 345
+ 346 2
s 1
* 348 40
s 349
= 347 350
imp 351 10
all 352
imp 353 10
* 2 350
+ 355 345
= 151 356
imp 357 10
all 358
imp 359 10
imp 360 10
imp 354 361
imp 362 10
imp 344 363
imp 332 364
imp 317 365
all 366
all 367
all 368
= 25 4
imp 370 10
all 371
imp 372 10
* 6 2
= 374 0
imp 375 10
all 376
imp 377 10
imp 313 378
imp 373 379
all 380
all 381
imp 369 382
imp 313 383
imp 298 384
all 385
all 386
all 387
all 388
all 389
all 390
* 84 2
= 392 6
imp 393 10
all 394
imp 395 10
imp 396 10
= 85 6
imp 398 10
all 399
imp 400 10
s 84
= 32 402
imp 403 10
all 404
imp 405 10
= 374 14
imp 407 10
all 408
imp 409 10
imp 410 10
imp 406 411
imp 401 412
all 413
imp 397 414
all 415
= 85 84
imp 417 10
all 418
imp 419 10
= 32 84
imp 421 10
all 422
imp 423 10
imp 424 411
imp 401 425
all 426
imp 427 10
imp 396 428
imp 429 10
imp 430 10
imp 420 431
imp 432 10
imp 396 433
all 434
* 84 14
+ 436 83
= 32 437
imp 438 10
all 439
imp 440 10
imp 378 10
imp 441 442
imp 401 443
all 444
* 84 6
+ 446 83
* 447 2
= 448 14
imp 449 10
all 450
imp 451 10
imp 452 10
= 392 14
imp 454 10
all 455
imp 456 10
imp 457 10
s 437
s 459
= 32 460
imp 461 10
all 462
imp 463 10
imp 464 442
imp 401 465
all 466
imp 458 467
imp 453 468
imp 445 469
all 470
all 471
= 85 14
imp 473 10
all 474
imp 475 10
* 6 6
= 25 477
imp 478 10
all 479
imp 480 10
= 32 14
imp 482 10
all 483
imp 484 10
imp 485 442
imp 401 486
all 487
= 208 14
imp 489 10
all 490
imp 491 10
imp 194 442
imp 401 493
all 494
imp 495 10
imp 492 496
imp 497 10
imp 498 10
imp 476 499
imp 500 10
imp 488 501
imp 481 502
imp 401 503
imp 476 504
all 505
all 506
imp 488 10
imp 410 508
imp 509 10
imp 510 10
imp 401 511
imp 512 10
= 2 83
imp 514 10
= 2 6
imp 515 516
imp 410 517
all 518
imp 519 10
imp 401 520
imp 521 10
imp 513 522
all 523
all 524
= 2 14
imp 515 526
imp 378 527
all 528
imp 529 10
imp 476 530
imp 531 10
* 348 151
s 533
= 347 534
imp 535 10
all 536
imp 537 10
* 2 534
+ 539 345
= 158 540
imp 541 10
all 542
imp 543 10
imp 544 10
imp 538 545
imp 546 10
imp 182 547
imp 167 548
imp 150 549
all 550
all 551
all 552
= 25 107
imp 554 10
all 555
imp 556 10
* 24 26
s 558
= 32 559
imp 560 10
all 561
imp 562 10
* 2 559
+ 564 6
= 33 565
imp 566 10
all 567
imp 568 10
imp 569 10
imp 563 570
imp 571 10
imp 572 522
imp 557 573
all 574
all 575
= 32 4
imp 577 10
all 578
imp 579 10
* 31 107
s 581
= 3 582
imp 583 10
all 584
imp 585 10
* 2 582
+ 587 0
= 26 588
imp 589 10
all 590
imp 591 10
imp 592 10
imp 586 593
imp 594 10
imp 595 10
imp 580 596
imp 597 10
imp 598 10
all 599
imp 600 10
imp 576 601
imp 553 602
imp 212 603
imp 344 604
imp 100 605
imp 532 606
all 607
all 608
all 609
all 610
all 611
all 612
all 613
imp 614 10
imp 525 615
imp 616 10
imp 617 10
imp 507 618
imp 619 10
imp 620 10
imp 472 621
imp 622 10
imp 623 10
imp 435 624
imp 625 10
imp 626 10
imp 416 627
imp 628 10
imp 629 10
imp 391 630
imp 631 10
imp 632 10
imp 283 633
imp 634 10
imp 635 10
imp 81 636
imp 637 10
= 2 82
imp 639 10
imp 410 194
imp 522 641
all 642
imp 643 10
imp 640 644
imp 645 10
+ 6 2
= 647 14
imp 648 10
all 649
imp 650 10
imp 651 642
all 652
imp 653 10
imp 640 654
imp 655 10
imp 646 656
imp 656 646
imp 658 10
imp 657 659
imp 660 10
all 661
all 662
imp 646 643
imp 643 646
imp 665 10
imp 664 666
imp 667 10
all 668
all 669
imp 646 640
all 671
all 672
imp 183 10
imp 378 580
imp 522 675
all 676
imp 677 10
imp 674 678
imp 679 10
imp 410 580
imp 522 681
all 682
imp 683 10
imp 640 684
imp 685 10
imp 410 686
imp 680 687
all 688
all 689
all 690
= 374 82
imp 692 10
* 0 14
= 374 694
imp 695 10
all 696
imp 697 10
imp 698 580
imp 522 699
all 700
imp 701 10
imp 693 702
imp 703 10
imp 686 704
imp 680 705
all 706
all 707
all 708
= 186 6
imp 710 10
all 711
imp 712 10
imp 485 646
imp 713 714
all 715
all 716
+ 0 2
= 718 14
imp 719 10
all 720
imp 721 10
imp 686 646
imp 722 723
all 724
all 725
all 726
imp 646 10
+ 14 2
= 729 6
imp 730 10
all 731
imp 732 10
imp 640 733
imp 728 734
all 735
all 736
= 0 82
imp 738 10
* 83 6
s 740
= 85 741
imp 742 10
all 743
imp 744 10
* 2 741
+ 746 83
= 14 747
imp 748 10
all 749
imp 750 10
imp 751 10
imp 745 752
imp 753 10
* 6 40
s 755
+ 756 2
s 24
* 758 0
s 759
= 757 760
imp 761 10
all 762
imp 763 10
* 2 760
+ 765 755
= 4 766
imp 767 10
all 768
imp 769 10
imp 770 10
imp 764 771
imp 772 10
imp 64 773
imp 30 774
all 775
all 776
imp 23 10
imp 777 778
imp 779 10
imp 780 10
imp 754 781
imp 782 10
imp 783 10
all 784
imp 785 10
imp 786 10
all 787
imp 788 10
imp 184 10
= 374 4
imp 791 10
all 792
imp 793 10
= 32 107
imp 795 10
all 796
imp 797 10
imp 794 798
imp 522 799
all 800
imp 801 10
imp 790 802
imp 803 10
* 2 14
= 805 82
imp 806 10
= 374 213
imp 808 10
all 809
imp 810 10
= 32 216
imp 812 10
all 813
imp 814 10
imp 811 815
imp 522 816
all 817
imp 818 10
imp 807 819
imp 820 10
imp 804 821
imp 789 822
imp 739 823
all 824
all 825
all 826
all 827
imp 410 514
imp 378 829
all 830
imp 646 831
imp 532 832
all 833
all 834
* 14 6
s 836
+ 837 2
= 838 534
imp 839 10
all 840
imp 841 10
+ 539 836
= 158 843
imp 844 10
all 845
imp 846 10
imp 847 10
imp 842 848
imp 849 10
imp 182 850
imp 167 851
imp 150 852
all 853
all 854
all 855
imp 580 10
imp 713 857
imp 858 10
imp 572 859
imp 557 860
all 861
all 862
imp 863 646
imp 856 864
imp 344 865
imp 100 866
all 867
all 868
all 869
all 870
all 871
all 872
all 873
imp 874 10
imp 835 875
imp 876 10
imp 877 10
imp 828 878
imp 879 10
imp 880 10
imp 737 881
imp 882 10
imp 883 10
imp 727 884
imp 885 10
imp 886 10
imp 717 887
imp 888 10
imp 889 10
imp 709 890
imp 891 10
imp 892 10
imp 691 893
imp 894 10
imp 895 10
imp 673 896
imp 897 10
imp 898 10
imp 670 899
imp 900 10
imp 901 10
imp 663 902
imp 903 10
imp 904 10
imp 638 905
imp 906 10
imp 184 183
= 186 0
imp 909 10
all 910
imp 911 10
+ 694 2
= 913 4
imp 914 10
imp 580 915
imp 916 10
imp 917 10
all 918
imp 919 10
imp 912 920
imp 921 10
imp 908 922
imp 923 10
* 0 2
= 925 5
imp 926 10
all 927
imp 928 10
= 2 31
imp 929 930
imp 929 10
imp 932 516
imp 933 10
imp 931 934
imp 935 10
imp 184 639
* 0 6
+ 938 2
= 939 5
imp 940 10
imp 580 941
imp 942 10
imp 943 10
all 944
imp 945 10
imp 912 946
imp 947 10
imp 937 948
imp 949 10
imp 936 950
imp 924 951
all 952
all 953
all 954
all 955
* 83 33
s 957
= 186 958
imp 959 10
all 960
imp 961 10
* 2 958
+ 963 82
= 40 964
imp 965 10
all 966
imp 967 10
imp 968 10
imp 962 969
imp 970 10
= 186 285
imp 972 10
all 973
imp 974 10
+ 290 82
= 26 976
imp 977 10
all 978
imp 979 10
imp 980 10
imp 975 981
imp 982 10
* 5 33
s 984
= 3 985
imp 986 10
all 987
imp 988 10
* 2 985
+ 990 0
= 40 991
imp 992 10
all 993
imp 994 10
imp 995 10
imp 989 996
imp 997 10
* 5 107
s 999
= 25 1000
imp 1001 10
all 1002
imp 1003 10
* 2 1000
+ 1005 14
= 26 1006
imp 1007 10
all 1008
imp 1009 10
imp 1010 10
imp 1004 1011
imp 1012 10
+ 216 2
= 1014 151
imp 1015 10
all 1016
imp 1017 10
+ 5 2
* 216 225
s 1020
= 1019 1021
imp 1022 10
all 1023
imp 1024 10
v n13
* 2 1021
+ 1027 4
= 1026 1028
imp 1029 10
all 1030
imp 1031 10
imp 1032 10
imp 1025 1033
imp 1034 10
* 216 158
s 1036
= 3 1037
imp 1038 10
all 1039
imp 1040 10
* 2 1037
+ 1042 0
= 218 1043
imp 1044 10
all 1045
imp 1046 10
imp 1047 10
imp 1041 1048
imp 1049 10
* 217 225
s 1051
= 25 1052
imp 1053 10
all 1054
imp 1055 10
* 2 1052
+ 1057 14
= 1026 1058
imp 1059 10
all 1060
imp 1061 10
imp 1062 10
imp 1056 1063
imp 1064 10
* 217 158
s 1066
= 32 1067
imp 1068 10
all 1069
imp 1070 10
* 2 1067
+ 1072 6
= 218 1073
imp 1074 10
all 1075
imp 1076 10
imp 1077 10
imp 1071 1078
imp 1079 10
+ 107 6
= 0 1081
+ 4 2
= 14 1083
= 26 33
= 25 6
imp 1086 10
all 1087
imp 1088 10
imp 1085 1089
imp 1090 10
imp 733 1091
imp 1092 10
imp 1093 10
imp 1084 1094
imp 1095 10
imp 1096 10
imp 1082 1097
imp 1098 10
imp 1099 10
all 1100
imp 1101 10
imp 1102 10
all 1103
imp 1104 10
imp 1080 1105
imp 1065 1106
imp 1050 1107
imp 1035 1108
imp 1018 1109
all 1110
all 1111
all 1112
all 1113
all 1114
= 3 14
imp 1116 10
all 1117
imp 1118 10
imp 580 1119
imp 1120 10
imp 722 1121
imp 1122 10
imp 1115 1123
imp 1013 1124
imp 998 1125
imp 983 1126
imp 971 1127
all 1128
all 1129
all 1130
all 1131
all 1132
all 1133
all 1134
all 1135
imp 1136 10
imp 956 1137
imp 1138 10
imp 1139 10
imp 907 1140
imp 1141 10"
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
= 695 394
imp 747 89
all 748
imp 749 89
* 142 127
+ 751 17
= 752 394
imp 753 89
imp 750 754
imp 755 89
= 7 394
imp 757 89
all 758
imp 759 89
* 142 5
+ 761 1
= 762 394
imp 763 89
imp 760 764
imp 765 89
= 127 5
= 17 1
imp 768 89
imp 767 769
imp 770 89
imp 766 771
imp 756 772
all 773
all 774
all 775
all 776
all 777
all 778
= 17 0
= 5 0
imp 780 781
= 7 142
imp 783 89
all 784
imp 785 89
+ 378 1
= 787 142
imp 788 89
imp 786 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 523 794
imp 795 89
imp 782 796
imp 797 89
imp 780 206
+ 163 1
= 800 142
imp 801 89
imp 786 802
imp 803 89
imp 804 89
all 805
imp 806 89
imp 523 807
imp 808 89
imp 799 809
imp 810 89
imp 811 119
imp 798 812
all 813
all 814
all 815
all 816
+ 69 1
= 818 127
imp 819 89
imp 453 820
imp 821 89
imp 822 798
all 823
all 824
all 825
all 826
= 800 17
imp 828 89
imp 786 829
imp 830 89
imp 831 89
all 832
imp 833 89
imp 523 834
imp 835 89
imp 799 836
imp 837 89
= 70 5
imp 838 839
imp 272 840
all 841
all 842
all 843
s 51
+ 845 1
* 51 542
s 847
= 846 848
imp 849 89
all 850
imp 851 89
* 1 848
+ 853 51
= 549 854
imp 855 89
all 856
imp 857 89
imp 858 89
imp 852 859
imp 860 89
* 51 142
s 862
= 846 863
imp 864 89
all 865
imp 866 89
* 1 863
+ 868 51
= 394 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 867 874
imp 875 89
* 313 542
s 877
= 184 878
imp 879 89
all 880
imp 881 89
* 1 878
+ 883 17
= 549 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 882 889
imp 890 89
= 695 542
imp 892 89
all 893
imp 894 89
v n9
* 313 896
s 897
= 184 898
imp 899 89
all 900
imp 901 89
v n10
* 1 898
+ 904 17
= 903 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 902 910
imp 911 89
* 313 549
s 913
= 7 914
imp 915 89
all 916
imp 917 89
* 1 914
+ 919 5
= 720 920
imp 921 89
all 922
imp 923 89
imp 924 89
imp 918 925
imp 926 89
imp 781 780
* 17 127
+ 929 1
= 930 5
imp 931 89
imp 453 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 255 937
imp 938 89
imp 928 939
imp 940 89
imp 839 89
all 942
imp 943 89
* 17 142
s 945
+ 946 1
s 593
v n11
* 948 949
s 950
= 947 951
imp 952 89
all 953
imp 954 89
v n12
* 1 951
+ 957 945
= 956 958
imp 959 89
all 960
imp 961 89
imp 962 89
imp 955 963
imp 964 89
* 948 896
s 966
= 7 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 5
= 903 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
imp 980 89
imp 965 981
imp 982 89
imp 983 89
imp 944 984
imp 985 89
imp 986 89
imp 941 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 927 995
imp 912 996
imp 895 997
all 998
all 999
all 1000
imp 1001 119
imp 654 1002
imp 891 1003
imp 876 1004
imp 861 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
all 1012
* 51 394
s 1014
= 846 1015
imp 1016 89
all 1017
imp 1018 89
* 1 1015
+ 1020 51
= 542 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1019 1026
imp 1027 89
= 7 411
imp 1029 89
all 1030
imp 1031 89
* 1 411
+ 1033 5
= 542 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1032 1039
imp 1040 89
* 313 720
s 1042
= 184 1043
imp 1044 89
all 1045
imp 1046 89
* 1 1043
+ 1048 17
= 896 1049
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
imp 1047 1054
imp 1055 89
= 7 878
imp 1057 89
all 1058
imp 1059 89
+ 883 5
= 549 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
* 5 17
s 1069
+ 1070 1
s 313
* 1072 720
s 1073
= 1071 1074
imp 1075 89
all 1076
imp 1077 89
* 1 1074
+ 1079 1069
= 896 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1078 1085
imp 1086 89
imp 1068 1087
imp 1056 1088
imp 750 1089
all 1090
all 1091
all 1092
= 184 142
imp 1094 89
all 1095
imp 1096 89
imp 1041 446
imp 1097 1098
all 1099
all 1100
imp 1093 1101
imp 1041 1102
imp 1028 1103
all 1104
all 1105
all 1106
all 1107
all 1108
all 1109
* 845 1
= 1111 5
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
= 846 5
imp 1117 89
all 1118
imp 1119 89
s 845
= 7 1121
imp 1122 89
all 1123
imp 1124 89
imp 298 89
imp 1125 1126
imp 1120 1127
all 1128
imp 1116 1129
all 1130
= 846 845
imp 1132 89
all 1133
imp 1134 89
= 7 845
imp 1136 89
all 1137
imp 1138 89
imp 1139 1126
imp 1120 1140
all 1141
imp 1142 89
imp 1115 1143
imp 1144 89
imp 1145 89
imp 1135 1146
imp 1147 89
imp 1115 1148
all 1149
= 268 5
imp 1151 89
all 1152
imp 1153 89
imp 944 1154
imp 272 1155
all 1156
all 1157
all 1158
imp 201 89
imp 1160 219
all 1161
all 1162
* 845 17
+ 1164 51
= 7 1165
imp 1166 89
all 1167
imp 1168 89
imp 446 89
imp 1169 1170
imp 1120 1171
all 1172
* 845 5
+ 1174 51
* 1175 1
= 1176 17
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
= 1111 17
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
s 1165
s 1187
= 7 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 1170
imp 1120 1193
all 1194
imp 1186 1195
imp 1181 1196
imp 1173 1197
all 1198
all 1199
= 5 51
imp 1201 89
= 1 51
imp 1203 89
= 1 5
imp 1204 1205
imp 298 1206
all 1207
imp 1208 89
imp 1120 1209
imp 1210 89
imp 1211 89
imp 202 1212
imp 1202 1213
imp 944 1214
all 1215
all 1216
= 846 17
imp 1218 89
all 1219
imp 1220 89
imp 201 1212
imp 1221 1222
imp 944 1223
all 1224
all 1225
* 0 0
+ 1227 1
= 1228 0
imp 1229 89
all 1230
imp 1231 89
* 51 51
= 246 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1232 1238
imp 1239 89
s 369
+ 1241 1
* 6 6
= 1242 1243
imp 1244 89
all 1245
imp 1246 89
all 1247
+ 369 1
= 1249 369
imp 1250 89
all 1251
imp 1252 89
imp 1247 89
imp 1253 1254
imp 1255 89
all 1256
= 1249 17
imp 1258 89
all 1259
imp 1260 89
= 184 1243
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1261 1266
imp 1267 89
= 1249 313
imp 1269 89
all 1270
imp 1271 89
+ 1072 1
= 1273 1243
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1268 1283
all 1284
all 1285
imp 1268 89
all 1287
imp 1288 89
all 1289
= 592 127
imp 1291 89
all 1292
imp 1293 89
s 161
+ 1295 1
= 1296 163
imp 1297 89
all 1298
imp 1299 89
imp 123 1300
imp 255 1301
imp 1294 1302
all 1303
all 1304
all 1305
all 1306
= 7 369
imp 1308 89
all 1309
imp 1310 89
imp 1120 1311
all 1312
imp 1268 409
imp 1221 1314
all 1315
all 1316
all 1314
imp 1120 1318
all 1319
imp 1205 89
imp 1321 89
imp 1204 1322
imp 1323 89
imp 1324 89
imp 298 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1212 1330
imp 1120 1331
all 1332
= 48 5
imp 1334 89
all 1335
imp 1336 89
imp 1337 206
all 1338
imp 781 89
imp 207 1340
imp 944 1341
all 1342
all 1343
imp 207 123
imp 944 1345
all 1346
all 1347
imp 409 89
imp 1120 1349
imp 1350 89
imp 1351 89
imp 298 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1212 1357
imp 1120 1358
all 1359
* 17 17
+ 1361 1
= 1362 127
imp 1363 89
all 1364
imp 1365 89
= 1249 127
imp 1367 89
all 1368
imp 1369 89
= 695 1243
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1370 1375
imp 1376 89
imp 1377 123
imp 1366 1378
all 1379
all 1380
all 1381
all 1378
imp 1383 1126
imp 1120 1384
all 1385
imp 1386 89
imp 1120 1387
imp 1388 89
imp 1211 1389
imp 1389 1211
imp 1391 89
imp 1390 1392
imp 1393 89
all 1394
imp 219 1170
imp 1120 1396
all 1397
= 1 17
imp 1204 1399
imp 446 1400
all 1401
imp 1402 89
imp 1221 1403
imp 1404 89
imp 1398 1405
imp 1265 1406
imp 1221 1407
all 1408
all 1409
= 184 369
imp 1411 89
all 1412
imp 1413 89
imp 409 1170
imp 1120 1415
all 1416
imp 1417 1405
imp 1414 1418
imp 1120 1419
imp 1221 1420
all 1421
all 1422
= 70 17
imp 1424 89
all 1425
imp 1426 89
imp 453 1170
imp 1120 1428
all 1429
imp 1430 89
imp 1427 1431
imp 1432 89
imp 1433 89
imp 1221 1434
imp 1435 89
imp 1417 1436
imp 1414 1437
imp 1120 1438
imp 1221 1439
all 1440
all 1441
imp 409 1126
imp 1120 1443
all 1444
imp 1445 89
imp 1120 1446
imp 1447 89
imp 1211 1448
imp 1448 1211
imp 1450 89
imp 1449 1451
imp 1452 89
all 1453
imp 1417 89
imp 298 1455
imp 1456 89
imp 1457 89
imp 1120 1458
imp 1459 89
imp 1460 1211
all 1461
all 1462
imp 298 119
imp 944 1464
all 1465
all 1466
= 59 51
imp 1468 89
all 1469
imp 1470 89
imp 1471 1203
all 1472
imp 1471 89
imp 1211 1474
all 1475
imp 231 89
all 1477
imp 1478 89
imp 1479 206
all 1480
imp 298 298
imp 102 1482
all 1483
imp 1484 89
imp 92 1485
imp 1486 89
imp 1487 89
imp 102 1488
imp 1489 89
all 1490
imp 822 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 259 1497
all 1498
all 1499
= 1 127
imp 780 1501
+ 268 5
= 1503 142
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 453 1508
imp 1509 89
imp 523 1510
imp 1511 89
imp 1502 1512
imp 1513 89
imp 822 1514
all 1515
all 1516
all 1517
all 1518
imp 781 1399
+ 70 5
= 1521 127
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 409 1526
imp 1527 89
imp 255 1528
imp 1529 89
imp 1520 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
all 1535
all 1536
imp 446 298
imp 527 1538
all 1539
imp 1540 89
imp 298 1541
imp 1542 89
imp 1543 89
imp 446 1544
imp 1545 89
imp 527 298
imp 446 1547
all 1548
imp 1549 89
imp 446 1550
imp 1551 89
imp 1552 89
imp 298 1553
imp 1554 89
imp 1546 1555
all 1556
all 1557
all 1558
= 268 18
imp 1560 89
all 1561
imp 1562 89
imp 1563 1154
imp 272 1564
all 1565
all 1566
all 1567
imp 1563 272
imp 1154 1569
all 1570
all 1571
all 1572
+ 17 163
+ 0 268
= 1574 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 944
all 1583
all 1584
* 394 5
+ 142 1586
* 394 1
+ 127 1588
= 1587 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
+ 127 1586
+ 17 1588
= 1597 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
= 1587 1598
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1605 1612
imp 1596 1613
all 1614
all 1615
all 1616
all 1617
+ 127 761
* 142 1
+ 17 1620
= 1619 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
+ 17 761
+ 127 1620
= 1629 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1628 1637
all 1638
all 1639
all 1640
= 1620 127
imp 1642 89
all 1643
imp 1644 89
imp 1628 1605
imp 1645 1646
all 1647
all 1648
all 1649
all 1650
imp 944 1582
all 1652
all 1653
imp 398 298
imp 527 1655
all 1656
imp 1657 89
imp 527 1658
imp 1659 89
imp 1660 89
imp 446 1661
imp 1662 89
imp 446 1655
all 1664
imp 1665 89
imp 527 1666
imp 1667 89
imp 1668 89
imp 298 1669
imp 1670 89
imp 1663 1671
imp 1596 1672
all 1673
all 1674
all 1675
all 1676
imp 781 206
imp 255 1494
imp 1679 89
imp 1678 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
all 1685
all 1686
imp 1514 822
imp 798 1688
imp 523 1689
all 1690
all 1691
all 1692
all 1693
imp 1514 819
imp 798 1695
all 1696
all 1697
all 1698
all 1699
+ 142 268
= 1574 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1532 1708
all 1709
all 1710
all 1711
= 127 0
= 5 17
imp 1713 1714
+ 1620 17
= 1716 127
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 1097 1721
imp 1722 89
imp 389 1723
imp 1724 89
imp 1715 1725
imp 1726 89
imp 398 1547
all 1728
imp 1729 89
imp 446 1730
imp 1731 89
imp 1732 89
imp 527 1733
imp 1734 89
imp 1671 1735
imp 1727 1736
all 1737
all 1738
all 1739
all 1740
imp 1546 89
all 1742
imp 1743 89
imp 405 1744
all 1745
all 1746
all 1747
all 1744
all 1749
* 378 1
= 1751 163
imp 1752 89
all 1753
imp 1754 89
imp 944 1755
all 1756
all 1757
all 1758
imp 780 89
imp 1755 944
imp 1760 1761
all 1762
all 1763
all 1764
= 268 394
imp 1766 89
all 1767
imp 1768 89
= 268 142
imp 1770 89
all 1771
imp 1772 89
= 59 542
imp 1774 89
all 1775
imp 1776 89
imp 398 527
imp 1777 1778
all 1779
imp 1780 89
imp 1773 1781
imp 1782 89
imp 1783 89
imp 1769 1784
imp 1785 89
* 17 394
= 59 1787
imp 1788 89
all 1789
imp 1790 89
= 59 945
imp 1792 89
all 1793
imp 1794 89
= 59 929
imp 1796 89
all 1797
imp 1798 89
imp 1795 1799
imp 1791 1800
imp 1786 1801
all 1802
all 1803
all 1804
all 1805
all 1806
imp 119 944
all 1808
all 1809
imp 298 1203
imp 446 1811
all 1812
= 55 17
imp 1814 89
all 1815
imp 1816 89
imp 298 1471
imp 446 1818
all 1819
imp 1820 89
imp 97 1821
imp 1822 89
imp 1823 89
imp 1817 1824
imp 1825 89
imp 1813 1826
all 1827
all 1828
imp 446 1203
imp 298 1830
all 1831
= 59 378
imp 1833 89
all 1834
imp 1835 89
imp 1836 446
imp 446 1836
imp 1838 89
imp 1837 1839
imp 1840 89
imp 1832 1841
all 1842
all 1843
all 1844
imp 527 1203
imp 298 1846
all 1847
imp 1836 298
imp 298 1836
imp 1850 89
imp 1849 1851
imp 1852 89
imp 1848 1853
all 1854
all 1855
all 1856
= 846 127
imp 1858 89
all 1859
imp 1860 89
imp 1204 1501
imp 527 1862
all 1863
imp 1864 89
imp 1861 1865
imp 1866 89
imp 272 89
imp 1868 1154
imp 276 1869
imp 1869 276
imp 1871 89
imp 1870 1872
imp 1873 89
imp 1867 1874
all 1875
all 1876
all 1877
imp 944 119
imp 1808 89
imp 1879 1880
imp 1881 89
imp 1211 1882
imp 1405 1883
all 1884
all 1885
* 1072 896
s 1887
= 1071 1888
imp 1889 89
all 1890
imp 1891 89
* 1 1888
+ 1893 1069
= 903 1894
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
imp 1892 1899
imp 1900 89
imp 927 1901
imp 912 1902
imp 895 1903
all 1904
all 1905
all 1906
imp 558 1211
imp 541 1908
all 1909
all 1910
* 6 394
s 1912
= 695 1913
imp 1914 89
all 1915
imp 1916 89
* 1 1913
+ 1918 127
= 542 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1917 1924
imp 1925 89
imp 1926 89
imp 786 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1911 1932
imp 1907 1933
imp 944 1934
imp 1068 1935
imp 861 1936
imp 1405 1937
all 1938
all 1939
all 1940
all 1941
all 1942
all 1943
all 1944
imp 1945 89
imp 1463 1946
imp 1947 89
imp 1948 89
imp 1442 1949
imp 1950 89
imp 1951 89
imp 1200 1952
imp 1953 89
imp 1954 89
imp 1150 1955
imp 1956 89
imp 1957 89
imp 1131 1958
imp 1959 89
imp 1960 89
imp 1110 1961
imp 1962 89
imp 1963 89
imp 1013 1964
imp 1965 89
imp 1966 89
imp 746 1967
imp 1968 89
imp 298 453
imp 1211 1970
all 1971
imp 1972 89
imp 207 1973
imp 1974 89
imp 219 1971
all 1976
imp 1977 89
imp 207 1978
imp 1979 89
imp 1975 1980
imp 1980 1975
imp 1982 89
imp 1981 1983
imp 1984 89
all 1985
all 1986
* 51 5
s 1988
= 846 1989
imp 1990 89
all 1991
imp 1992 89
* 1 1989
+ 1994 51
= 17 1995
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
imp 1993 2000
imp 2001 89
= 184 0
imp 2003 89
all 2004
imp 2005 89
* 183 5
s 2007
+ 2008 1
s 183
* 2010 127
s 2011
= 2009 2012
imp 2013 89
all 2014
imp 2015 89
* 1 2012
+ 2017 2007
= 142 2018
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
imp 2016 2023
imp 2024 89
imp 355 2025
imp 2006 2026
all 2027
all 2028
imp 2002 89
imp 2029 2030
imp 2031 89
imp 2032 89
imp 2002 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
* 183 720
s 2042
= 7 2043
imp 2044 89
all 2045
imp 2046 89
* 1 2043
+ 2048 5
= 896 2049
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 2047 2054
imp 2055 89
imp 2056 558
imp 541 2057
all 2058
all 2059
= 184 127
imp 2061 89
all 2062
imp 2063 89
= 394 673
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
imp 671 2069
imp 2070 89
imp 2071 558
imp 2064 2072
imp 2060 2073
all 2074
all 2075
all 2076
all 2077
all 2078
all 2079
all 2080
imp 713 2026
all 2082
all 2083
imp 709 89
imp 2084 2085
imp 2086 89
imp 2087 89
imp 2002 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
s 542
= 184 2097
imp 2098 89
all 2099
imp 2100 89
imp 2101 2026
all 2102
all 2103
* 591 127
s 2105
+ 2106 1
s 591
* 2108 5
s 2109
= 2107 2110
imp 2111 89
all 2112
imp 2113 89
* 1 2110
+ 2115 2105
= 17 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2114 2121
imp 2122 89
imp 2123 89
imp 2104 2124
imp 2125 89
imp 2126 89
imp 2002 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2096 2135
all 2136
all 2137
imp 2096 89
all 2139
imp 2140 89
all 2141
= 59 845
imp 2143 89
all 2144
imp 2145 89
= 1 845
imp 1204 2147
imp 2146 2148
all 2149
imp 2150 89
imp 1135 2151
imp 2152 89
imp 1211 1126
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 1204 2158
all 2159
= 695 1989
imp 2161 89
all 2162
imp 2163 89
+ 1994 127
= 17 2165
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
imp 2164 2170
imp 2171 89
imp 2172 89
imp 2029 2173
imp 2174 89
imp 2175 89
imp 2002 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 1203
all 2185
= 695 2110
imp 2187 89
all 2188
imp 2189 89
+ 2115 127
= 17 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2190 2196
imp 2197 89
imp 2198 89
imp 2104 2199
imp 2200 89
imp 2201 89
imp 2002 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
= 184 549
imp 2211 89
all 2212
imp 2213 89
imp 2214 2026
all 2215
all 2216
* 593 5
s 2218
= 695 2219
imp 2220 89
all 2221
imp 2222 89
* 1 2219
+ 2224 127
= 17 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2223 2230
imp 2231 89
imp 2232 89
imp 2217 2233
imp 2234 89
imp 2235 89
imp 2002 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
* 183 1
= 5 2245
imp 2246 89
imp 2244 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2210 2252
all 2253
all 2254
imp 2096 259
all 2256
all 2257
imp 2096 944
imp 255 2259
all 2260
all 2261
= 592 2219
imp 2263 89
all 2264
imp 2265 89
+ 2224 142
= 17 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2266 2272
imp 2273 89
imp 2274 89
imp 2217 2275
imp 2276 89
imp 2277 89
imp 2002 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2244 119
imp 2286 2287
all 2288
all 2289
all 2290
+ 720 542
= 184 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 2026
all 2297
all 2298
+ 542 142
s 2300
* 2301 5
s 2302
= 695 2303
imp 2304 89
all 2305
imp 2306 89
* 1 2303
+ 2308 127
= 17 2309
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
imp 2307 2314
imp 2315 89
imp 2316 89
imp 2299 2317
imp 2318 89
imp 2319 89
imp 2002 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 1154
all 2329
all 2330
imp 2096 2331
all 2332
all 2333
= 184 720
imp 2335 89
all 2336
imp 2337 89
imp 2338 2026
all 2339
all 2340
* 2097 5
s 2342
= 592 2343
imp 2344 89
all 2345
imp 2346 89
* 1 2343
+ 2348 142
= 17 2349
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
imp 2347 2354
imp 2355 89
imp 2356 89
imp 2341 2357
imp 2358 89
imp 2359 89
imp 2002 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2244 944
imp 2368 2369
all 2370
all 2371
imp 123 2372
all 2373
all 2374
imp 2096 1154
all 2376
imp 123 2377
imp 255 2378
all 2379
all 2380
imp 123 1212
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
all 2386
imp 1975 1972
imp 1972 1975
imp 2389 89
imp 2388 2390
imp 2391 89
all 2392
all 2393
imp 1975 207
all 2395
all 2396
imp 446 786
imp 1211 2398
all 2399
imp 2400 89
imp 1340 2401
imp 2402 89
imp 298 786
imp 1211 2404
all 2405
imp 2406 89
imp 207 2407
imp 2408 89
imp 298 2409
imp 2403 2410
all 2411
all 2412
all 2413
imp 1836 786
imp 1211 2415
all 2416
imp 2417 89
imp 100 2418
imp 2419 89
imp 2409 2420
imp 2403 2421
all 2422
all 2423
all 2424
imp 409 1975
imp 259 2426
all 2427
all 2428
imp 2409 1975
imp 132 2430
all 2431
all 2432
all 2433
imp 1975 89
imp 2435 1345
all 2436
all 2437
* 5 542
s 2439
+ 2440 1
= 2441 2012
imp 2442 89
all 2443
imp 2444 89
+ 2017 2439
= 142 2446
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
imp 2445 2451
imp 2452 89
imp 355 2453
imp 2006 2454
all 2455
all 2456
imp 2457 2173
imp 2458 89
imp 2459 89
imp 2002 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 1203
all 2469
all 2470
* 5 549
s 2472
+ 2473 1
= 2474 2012
imp 2475 89
all 2476
imp 2477 89
+ 2017 2472
= 142 2479
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
imp 2478 2484
imp 2485 89
imp 355 2486
imp 2101 2487
all 2488
all 2489
imp 2490 2199
imp 2491 89
imp 2492 89
imp 2002 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
* 5 720
s 2502
+ 2503 1
= 2504 2012
imp 2505 89
all 2506
imp 2507 89
+ 2017 2502
= 142 2509
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 2508 2514
imp 2515 89
imp 355 2516
imp 2214 2517
all 2518
all 2519
imp 2520 2233
imp 2521 89
imp 2522 89
imp 2002 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
* 1 127
= 5 2532
imp 2533 89
imp 2531 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2501 2539
all 2540
all 2541
all 2542
imp 713 2487
all 2544
all 2545
imp 2546 2085
imp 2547 89
imp 2548 89
imp 2002 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 259
all 2558
all 2559
imp 259 2560
all 2561
imp 713 2517
all 2563
all 2564
imp 2565 2085
imp 2566 89
imp 2567 89
imp 2002 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 1154 1773
imp 2576 2577
all 2578
all 2579
imp 1211 2580
all 2581
all 2582
imp 1713 89
imp 527 760
imp 1211 2585
all 2586
imp 2587 89
imp 1760 2588
imp 2589 89
* 1 17
= 2591 0
imp 2592 89
= 7 593
imp 2594 89
all 2595
imp 2596 89
imp 1795 2597
imp 1211 2598
all 2599
imp 2600 89
imp 2593 2601
imp 2602 89
imp 2590 2603
imp 2576 2604
imp 2584 2605
all 2606
all 2607
all 2608
all 2609
imp 944 89
imp 1813 2611
imp 2611 1813
imp 2613 89
imp 2612 2614
imp 2615 89
imp 1405 2616
all 2617
all 2618
imp 1975 1813
imp 1405 2620
all 2621
all 2622
+ 437 1
= 2624 1888
imp 2625 89
all 2626
imp 2627 89
+ 1893 69
= 903 2629
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
imp 2628 2634
imp 2635 89
imp 927 2636
imp 912 2637
imp 895 2638
all 2639
all 2640
all 2641
imp 786 89
imp 259 2643
imp 2644 89
imp 558 2645
imp 541 2646
all 2647
all 2648
imp 2649 1975
imp 2642 2650
imp 1068 2651
imp 861 2652
all 2653
all 2654
all 2655
all 2656
all 2657
all 2658
all 2659
imp 2660 89
imp 2623 2661
imp 2662 89
imp 2663 89
imp 2610 2664
imp 2665 89
imp 2666 89
imp 2438 2667
imp 2668 89
imp 2669 89
imp 2434 2670
imp 2671 89
imp 2672 89
imp 2429 2673
imp 2674 89
imp 2675 89
imp 2425 2676
imp 2677 89
imp 2678 89
imp 2414 2679
imp 2680 89
imp 2681 89
imp 2397 2682
imp 2683 89
imp 2684 89
imp 2394 2685
imp 2686 89
imp 2687 89
imp 1987 2688
imp 2689 89
imp 2690 89
imp 1969 2691
imp 2692 89
+ 17 142
+ 2694 1586
+ 17 127
+ 2696 1588
= 2695 2697
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2704 1596
all 2705
all 2706
all 2707
all 2708
imp 1596 2704
all 2710
all 2711
all 2712
all 2713
+ 127 17
+ 2715 1620
= 1619 2716
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2723 1154
imp 1154 2723
imp 2725 89
imp 2724 2726
imp 2727 89
all 2728
all 2729
all 2730
+ 2696 1
= 2732 5
imp 2733 89
all 2734
imp 2735 89
imp 201 2736
imp 1628 2737
all 2738
all 2739
all 2740
+ 5 127
= 184 2742
imp 2743 89
all 2744
imp 2745 89
imp 2746 123
imp 1628 2747
all 2748
all 2749
all 2750
imp 453 119
imp 2064 2752
imp 1628 2753
all 2754
all 2755
all 2756
+ 17 268
= 1574 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
all 2765
all 2766
* 0 5
+ 127 2768
+ 17 48
= 2769 2770
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 119
imp 119 2777
imp 2779 89
imp 2778 2780
imp 2781 89
all 2782
all 2783
= 142 0
= 5 127
imp 2785 2786
= 246 394
imp 2788 89
all 2789
imp 2790 89
+ 1588 17
= 2792 142
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
imp 541 2797
imp 2798 89
imp 2791 2799
imp 2800 89
imp 2787 2801
imp 2802 89
imp 2785 1399
+ 1588 5
= 2805 127
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 760 2810
imp 2811 89
imp 2791 2812
imp 2813 89
imp 2804 2814
imp 2815 89
* 542 5
+ 394 2817
* 542 1
+ 142 2819
= 2818 2820
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 119
imp 119 2827
imp 2829 89
imp 2828 2830
imp 2831 89
imp 2816 2832
imp 2803 2833
all 2834
all 2835
all 2836
all 2837
all 2838
imp 780 2786
+ 268 17
= 2841 142
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2064 2846
imp 2847 89
imp 523 2848
imp 2849 89
imp 2840 2850
imp 2851 89
imp 1514 119
imp 2852 2853
all 2854
all 2855
all 2856
all 2857
= 1521 0
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
imp 409 2863
imp 2864 89
imp 255 2865
imp 2866 89
imp 1678 2867
imp 2868 89
imp 2869 206
all 2870
all 2871
= 70 127
imp 2873 89
all 2874
imp 2875 89
imp 206 2876
imp 2876 206
imp 2878 89
imp 2877 2879
imp 2880 89
imp 1532 2881
all 2882
all 2883
all 2884
= 268 591
imp 2886 89
all 2887
imp 2888 89
= 1 6
imp 2889 2890
imp 2889 89
imp 2892 1205
imp 2893 89
imp 2891 2894
imp 2895 89
= 800 591
imp 2897 89
imp 786 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 523 2903
imp 2904 89
imp 799 2905
imp 2906 89
imp 2896 2907
imp 798 2908
all 2909
all 2910
all 2911
all 2912
s 148
+ 2914 1
= 2915 150
imp 2916 89
all 2917
imp 2918 89
imp 123 2919
imp 1294 2920
all 2921
all 2922
all 2923
all 2924
* 51 549
s 2926
= 246 2927
imp 2928 89
all 2929
imp 2930 89
* 1 2927
+ 2932 0
= 720 2933
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
imp 2931 2938
imp 2939 89
= 246 1015
imp 2941 89
all 2942
imp 2943 89
+ 1020 0
= 542 2945
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
imp 2944 2950
imp 2951 89
* 591 549
s 2953
= 695 2954
imp 2955 89
all 2956
imp 2957 89
* 1 2954
+ 2959 127
= 720 2960
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
imp 2958 2965
imp 2966 89
* 591 394
s 2968
= 184 2969
imp 2970 89
all 2971
imp 2972 89
* 1 2969
+ 2974 17
= 542 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 2973 2980
imp 2981 89
+ 593 1
= 2983 896
imp 2984 89
all 2985
imp 2986 89
* 593 956
s 2988
= 592 2989
imp 2990 89
all 2991
imp 2992 89
v n13
* 1 2989
+ 2995 142
= 2994 2996
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
imp 2993 3001
imp 3002 89
* 593 903
s 3004
= 695 3005
imp 3006 89
all 3007
imp 3008 89
* 1 3005
+ 3010 127
= 949 3011
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
imp 3009 3016
imp 3017 89
* 948 956
s 3019
= 184 3020
imp 3021 89
all 3022
imp 3023 89
* 1 3020
+ 3025 17
= 2994 3026
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
imp 3024 3031
imp 3032 89
* 948 903
s 3034
= 7 3035
imp 3036 89
all 3037
imp 3038 89
* 1 3035
+ 3040 5
= 949 3041
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
imp 3039 3046
imp 3047 89
= 127 505
= 17 143
= 542 549
imp 3051 201
imp 3052 89
imp 123 3053
imp 3054 89
imp 3055 89
imp 3050 3056
imp 3057 89
imp 3058 89
imp 3049 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3048 3067
imp 3033 3068
imp 3018 3069
imp 3003 3070
imp 2987 3071
all 3072
all 3073
all 3074
all 3075
all 3076
= 695 17
imp 3078 89
all 3079
imp 3080 89
imp 786 3081
imp 3082 89
imp 132 3083
imp 3084 89
imp 3077 3085
imp 2982 3086
imp 2967 3087
imp 2952 3088
imp 2940 3089
all 3090
all 3091
all 3092
all 3093
all 3094
all 3095
all 3096
all 3097
imp 3098 89
imp 2913 3099
imp 3100 89
hyp
mp 2693 3102 3102
mp 2913 3102 3102
mp 3098 3104 3102
intro 3105
mp 3101 3103 3106
intro 3107
intro 3108
= 143 142
imp 3110 89
all 3111
imp 3112 89
+ 394 1
= 3114 394
imp 3115 89
all 3116
imp 3117 89
* 593 720
s 3119
= 592 3120
imp 3121 89
all 3122
imp 3123 89
* 1 3120
+ 3125 142
= 896 3126
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 3124 3131
imp 3132 89
* 593 542
s 3134
= 7 3135
imp 3136 89
all 3137
imp 3138 89
* 1 3135
+ 3140 5
= 549 3141
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
imp 3139 3146
imp 3147 89
= 592 5
imp 3149 89
all 3150
imp 3151 89
imp 541 3152
imp 3153 89
imp 665 3154
imp 3155 89
imp 3148 3156
imp 3133 3157
imp 3118 3158
+ 542 1
= 3160 542
imp 3161 89
all 3162
imp 3163 89
* 2097 896
s 3165
= 184 3166
imp 3167 89
all 3168
imp 3169 89
* 1 3166
+ 3171 17
= 903 3172
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 3170 3177
imp 3178 89
* 2097 549
s 3180
= 7 3181
imp 3182 89
all 3183
imp 3184 89
* 1 3181
+ 3186 5
= 720 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3185 3192
imp 3193 89
imp 895 201
imp 3195 89
imp 123 3196
imp 3197 89
imp 3194 3198
imp 3179 3199
imp 3164 3200
all 3201
= 128 549
imp 3203 89
all 3204
imp 3205 89
* 313 903
s 3207
= 184 3208
imp 3209 89
all 3210
imp 3211 89
* 1 3208
+ 3213 17
= 949 3214
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
imp 3212 3219
imp 3220 89
= 7 1043
imp 3222 89
all 3223
imp 3224 89
+ 1048 5
= 896 3226
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 3225 3231
imp 3232 89
imp 1294 201
imp 3234 89
imp 123 3235
imp 3236 89
imp 3233 3237
imp 3221 3238
imp 3206 3239
all 3240
all 3241
= 695 549
imp 3243 89
all 3244
imp 3245 89
* 1072 903
s 3247
= 184 3248
imp 3249 89
all 3250
imp 3251 89
* 1 3248
+ 3253 17
= 949 3254
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
imp 3252 3259
imp 3260 89
= 7 1074
imp 3262 89
all 3263
imp 3264 89
+ 1079 5
= 896 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3265 3271
imp 3272 89
= 592 313
imp 3274 89
all 3275
imp 3276 89
imp 3277 201
imp 3278 89
imp 123 3279
imp 3280 89
imp 3273 3281
imp 3261 3282
imp 3246 3283
all 3284
all 3285
imp 3242 3286
all 3287
= 2 542
imp 3289 89
all 3290
imp 3291 89
* 51 896
s 3293
= 184 3294
imp 3295 89
all 3296
imp 3297 89
* 1 3294
+ 3299 17
= 903 3300
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
imp 3298 3305
imp 3306 89
= 7 2927
imp 3308 89
all 3309
imp 3310 89
+ 2932 5
= 720 3312
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
imp 3311 3317
imp 3318 89
= 695 0
imp 3320 89
all 3321
imp 3322 89
imp 3323 201
imp 3324 89
imp 123 3325
imp 3326 89
imp 3319 3327
imp 3307 3328
imp 3292 3329
all 3330
all 3331
ind 3242
imp 768 136
spec 125 5 3102
spec 3334 1 3335
* 51 720
s 3337
= 184 3338
imp 3339 89
all 3340
imp 3341 89
* 1 3338
+ 3343 17
= 896 3344
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
imp 3342 3349
imp 3350 89
= 7 3338
imp 3352 89
all 3353
imp 3354 89
+ 3343 5
= 896 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3355 3361
imp 3362 89
imp 3363 119
imp 3351 3364
= 7 3294
imp 3366 89
all 3367
imp 3368 89
+ 3299 5
= 903 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 3369 3375
imp 3376 89
imp 3377 119
imp 3307 3378
all 3379
= 7 3208
imp 3381 89
all 3382
imp 3383 89
+ 3213 5
= 949 3385
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
imp 3384 3390
imp 3391 89
imp 3392 119
imp 3221 3393
all 3394
all 3395
= 956 492
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
imp 490 3401
imp 3402 89
= 956 647
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 646 3408
imp 3409 89
imp 3410 119
imp 3403 3411
all 3412
all 3413
all 3414
spec 660 549 3102
spec 3415 542 3416
spec 3396 0 3417
spec 3380 1 3418
spec 3365 0 3419
mp 3319 3420 3102
mp 2940 3421 3102
refl 1
law 3423
subst 1205 1 0 3422 3424
= 246 3294
imp 3426 89
all 3427
imp 3428 89
+ 3299 0
= 903 3430
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 3429 3435
imp 3436 89
* 51 903
s 3438
= 695 3439
imp 3440 89
all 3441
imp 3442 89
* 1 3439
+ 3444 127
= 949 3445
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 3443 3450
imp 3451 89
= 7 3439
imp 3453 89
all 3454
imp 3455 89
+ 3444 5
= 949 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 3456 3462
imp 3463 89
imp 3464 768
imp 3452 3465
* 51 949
s 3467
= 184 3468
imp 3469 89
all 3470
imp 3471 89
* 1 3468
+ 3473 17
= 956 3474
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 3472 3479
imp 3480 89
= 7 3468
imp 3482 89
all 3483
imp 3484 89
+ 3473 5
= 956 3486
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
imp 3485 3491
imp 3492 89
imp 3493 119
imp 3481 3494
all 3495
* 313 956
s 3497
= 184 3498
imp 3499 89
all 3500
imp 3501 89
* 1 3498
+ 3503 17
= 2994 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 3502 3509
imp 3510 89
= 7 3498
imp 3512 89
all 3513
imp 3514 89
+ 3503 5
= 2994 3516
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
imp 3515 3521
imp 3522 89
imp 3523 119
imp 3511 3524
all 3525
all 3526
v n14
= 3528 492
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
imp 490 3533
imp 3534 89
= 3528 647
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 646 3540
imp 3541 89
imp 3542 119
imp 3535 3543
all 3544
all 3545
all 3546
spec 660 896 3102
spec 3547 720 3548
spec 3527 0 3549
spec 3496 5 3550
spec 3466 0 3551
mp 3307 3552 3102
mp 3437 3553 3102
subst 768 0 1 3425 3554
mp 119 3336 3555
mp 123 3102 3556
= 695 127
imp 3558 89
all 3559
imp 3560 89
spec 196 17 3102
= 2 127
imp 3563 89
all 3564
imp 3565 89
= 592 0
imp 3567 89
all 3568
imp 3569 89
imp 112 3152
imp 3570 3571
= 2983 17
imp 3573 89
all 3574
imp 3575 89
= 2983 5
imp 3577 89
all 3578
imp 3579 89
imp 123 3580
imp 3576 3581
all 3582
spec 140 183 3102
spec 3583 0 3584
spec 3572 17 3585
mp 3323 3586 3102
spec 112 17 3102
mp 3566 3587 3588
mp 3561 3562 3589
intro 3590
dne 3591
intro 3592
mp 3324 3557 3593
intro 3594
intro 3595
intro 3596
intro 3597
gen 3598
gen 3599
mp 3332 3333 3600
* 591 949
s 3602
= 7 3603
imp 3604 89
all 3605
imp 3606 89
* 1 3603
+ 3608 5
= 956 3609
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
imp 3607 3614
imp 3615 89
imp 3616 89
all 3617
* 183 956
s 3619
= 7 3620
imp 3621 89
all 3622
imp 3623 89
* 1 3620
+ 3625 5
= 2994 3626
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 3624 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
= 3528 348
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 337 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
all 3646
spec 365 903 3102
spec 3647 896 3648
spec 3636 17 3649
= 2983 591
imp 3651 89
all 3652
imp 3653 89
imp 3654 3081
imp 3655 89
imp 132 3656
imp 3657 89
= 7 3005
imp 3659 89
all 3660
imp 3661 89
+ 3010 5
= 949 3663
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
imp 3662 3668
imp 3669 89
imp 3670 89
all 3671
* 183 949
s 3673
= 7 3674
imp 3675 89
all 3676
imp 3677 89
* 1 3674
+ 3679 5
= 956 3680
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 3678 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
= 2994 348
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 337 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
all 3700
spec 365 896 3102
spec 3701 720 3702
spec 3690 127 3703
+ 2097 1
= 3705 593
imp 3706 89
all 3707
imp 3708 89
imp 3709 1294
imp 3710 89
imp 147 3711
imp 3712 89
= 394 150
= 142 25
imp 3715 3056
imp 3716 89
imp 3717 89
imp 3714 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
= 695 3035
imp 3726 89
all 3727
imp 3728 89
+ 3040 127
= 949 3730
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
imp 3729 3735
imp 3736 89
= 592 3020
imp 3738 89
all 3739
imp 3740 89
+ 3025 142
= 2994 3742
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
imp 3741 3747
imp 3748 89
= 184 2989
imp 3750 89
all 3751
imp 3752 89
+ 2995 17
= 2994 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3753 3759
imp 3760 89
= 3705 903
imp 3762 89
all 3763
imp 3764 89
* 2097 2994
s 3766
= 695 3767
imp 3768 89
all 3769
imp 3770 89
* 1 3767
+ 3772 127
= 3528 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 3771 3778
imp 3779 89
* 2097 949
s 3781
= 184 3782
imp 3783 89
all 3784
imp 3785 89
* 1 3782
+ 3787 17
= 956 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 3786 3793
imp 3794 89
s 2097
* 3796 2994
s 3797
= 2983 3798
imp 3799 89
all 3800
imp 3801 89
* 1 3798
+ 3803 394
= 3528 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 3802 3809
imp 3810 89
* 3796 949
s 3812
= 7 3813
imp 3814 89
all 3815
imp 3816 89
* 1 3813
+ 3818 5
= 956 3819
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
imp 3817 3824
imp 3825 89
+ 142 5
= 542 3827
= 17 128
= 549 720
imp 3830 201
imp 3831 89
imp 123 3832
imp 3833 89
imp 3834 89
imp 3829 3835
imp 3836 89
imp 3837 89
imp 3828 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3826 3846
imp 3811 3847
imp 3795 3848
imp 3780 3849
imp 3765 3850
s 549
+ 3852 1
= 3853 949
imp 3854 89
all 3855
imp 3856 89
* 3852 3528
s 3858
= 592 3859
imp 3860 89
all 3861
imp 3862 89
v n15
* 1 3859
+ 3865 142
= 3864 3866
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
imp 3863 3871
imp 3872 89
* 3852 956
s 3874
= 695 3875
imp 3876 89
all 3877
imp 3878 89
* 1 3875
+ 3880 127
= 2994 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 3879 3886
imp 3887 89
s 3852
* 3889 3528
s 3890
= 184 3891
imp 3892 89
all 3893
imp 3894 89
* 1 3891
+ 3896 17
= 3864 3897
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
imp 3895 3902
imp 3903 89
* 3889 956
s 3905
= 7 3906
imp 3907 89
all 3908
imp 3909 89
* 1 3906
+ 3911 5
= 2994 3912
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
imp 3910 3917
imp 3918 89
= 720 896
imp 3920 201
imp 3921 89
imp 123 3922
imp 3923 89
imp 3924 89
imp 3050 3925
imp 3926 89
imp 3927 89
imp 3049 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3919 3936
imp 3904 3937
imp 3888 3938
imp 3873 3939
imp 3857 3940
all 3941
s 720
+ 3943 1
= 3944 956
imp 3945 89
all 3946
imp 3947 89
* 3943 3864
s 3949
= 2983 3950
imp 3951 89
all 3952
imp 3953 89
v n16
* 1 3950
+ 3956 394
= 3955 3957
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
imp 3954 3962
imp 3963 89
* 3943 2994
s 3965
= 695 3966
imp 3967 89
all 3968
imp 3969 89
* 1 3966
+ 3971 127
= 3528 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
imp 3970 3977
imp 3978 89
s 3943
* 3980 3864
s 3981
= 184 3982
imp 3983 89
all 3984
imp 3985 89
* 1 3982
+ 3987 17
= 3955 3988
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 3986 3993
imp 3994 89
* 3980 2994
s 3996
= 7 3997
imp 3998 89
all 3999
imp 4000 89
* 1 3997
+ 4002 5
= 3528 4003
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
imp 4001 4008
imp 4009 89
+ 542 5
= 127 4011
= 896 903
imp 4013 201
imp 4014 89
imp 123 4015
imp 4016 89
imp 4017 89
imp 3050 4018
imp 4019 89
imp 4020 89
imp 4012 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4010 4029
imp 3995 4030
imp 3979 4031
imp 3964 4032
imp 3948 4033
all 4034
all 4035
s 896
+ 4037 1
= 4038 2994
imp 4039 89
all 4040
imp 4041 89
* 4037 3955
s 4043
= 592 4044
imp 4045 89
all 4046
imp 4047 89
v n17
* 1 4044
+ 4050 142
= 4049 4051
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
imp 4048 4056
imp 4057 89
* 4037 3528
s 4059
= 695 4060
imp 4061 89
all 4062
imp 4063 89
* 1 4060
+ 4065 127
= 3864 4066
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 4064 4071
imp 4072 89
s 4037
* 4074 3955
s 4075
= 184 4076
imp 4077 89
all 4078
imp 4079 89
* 1 4076
+ 4081 17
= 4049 4082
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
imp 4080 4087
imp 4088 89
* 4074 3528
s 4090
= 7 4091
imp 4092 89
all 4093
imp 4094 89
* 1 4091
+ 4096 5
= 3864 4097
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
imp 4095 4102
imp 4103 89
= 903 949
imp 4105 201
imp 4106 89
imp 123 4107
imp 4108 89
imp 4109 89
imp 3050 4110
imp 4111 89
imp 4112 89
imp 3049 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4104 4121
imp 4089 4122
imp 4073 4123
imp 4058 4124
imp 4042 4125
all 4126
all 4127
all 4128
= 2983 3528
imp 4130 89
all 4131
imp 4132 89
* 593 4049
s 4134
= 592 4135
imp 4136 89
all 4137
imp 4138 89
v n18
* 1 4135
+ 4141 142
= 4140 4142
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
imp 4139 4147
imp 4148 89
* 593 3864
s 4150
= 695 4151
imp 4152 89
all 4153
imp 4154 89
* 1 4151
+ 4156 127
= 3955 4157
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
imp 4155 4162
imp 4163 89
* 948 4049
s 4165
= 184 4166
imp 4167 89
all 4168
imp 4169 89
* 1 4166
+ 4171 17
= 4140 4172
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
imp 4170 4177
imp 4178 89
* 948 3864
s 4180
= 7 4181
imp 4182 89
all 4183
imp 4184 89
* 1 4181
+ 4186 5
= 3955 4187
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
imp 4185 4192
imp 4193 89
= 542 956
imp 4195 201
imp 4196 89
imp 123 4197
imp 4198 89
imp 4199 89
imp 3050 4200
imp 4201 89
imp 4202 89
imp 3049 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4194 4211
imp 4179 4212
imp 4164 4213
imp 4149 4214
imp 4133 4215
all 4216
all 4217
all 4218
all 4219
spec 4220 142 3102
spec 4129 5 4221
spec 4036 1 4222
spec 3942 127 4223
spec 3851 17 4224
mp 2987 4225 3102
mp 3761 4226 3102
mp 3670 4227 3102
mp 3749 4228 3102
mp 3737 4229 3102
= 3114 142
imp 4231 89
all 4232
imp 4233 89
= 3853 2097
imp 4235 89
all 4236
imp 4237 89
= 2983 142
imp 4239 89
all 4240
imp 4241 89
imp 4238 4242
imp 4243 89
imp 4234 4244
imp 4245 89
= 3160 394
imp 4247 89
all 4248
imp 4249 89
= 3944 3852
imp 4251 89
all 4252
imp 4253 89
= 3705 394
imp 4255 89
all 4256
imp 4257 89
imp 4254 4258
imp 4259 89
imp 4250 4260
imp 4261 89
= 8 542
imp 4263 89
all 4264
imp 4265 89
= 1 542
refl 394
law 4268
subst 4267 394 150 3102 4269
+ 394 127
+ 4271 1
= 4272 5
imp 4273 89
all 4274
imp 4275 89
= 1 394
refl 142
law 4278
subst 4277 142 25 3102 4279
= 4272 3827
imp 4281 89
all 4282
imp 4283 89
imp 136 4284
imp 4234 4285
+ 542 17
+ 4287 1
= 4288 505
imp 4289 89
all 4290
imp 4291 89
imp 123 4292
imp 4250 4293
all 4294
+ 549 1
= 4296 127
imp 4297 89
all 4298
imp 4299 89
+ 549 17
+ 4301 1
= 4302 150
imp 4303 89
all 4304
imp 4305 89
imp 123 4306
imp 4300 4307
all 4308
all 4309
spec 159 127 3102
spec 4310 17 4311
spec 4295 5 4312
spec 4286 1 4313
= 3944 549
imp 4315 89
all 4316
imp 4317 89
imp 4318 1294
imp 4319 89
imp 147 4320
= 4296 949
imp 4322 89
all 4323
imp 4324 89
+ 720 1
= 4326 956
imp 4327 89
all 4328
imp 4329 89
= 7 3966
imp 4331 89
all 4332
imp 4333 89
+ 3971 5
= 3528 4335
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
imp 4334 4340
imp 4341 89
= 3114 5
imp 4343 89
all 4344
imp 4345 89
= 4038 720
imp 4347 89
all 4348
imp 4349 89
imp 4350 3580
imp 4351 89
imp 4346 4352
imp 4353 89
imp 4342 4354
imp 3964 4355
imp 4330 4356
+ 896 1
= 4358 2994
imp 4359 89
all 4360
imp 4361 89
= 184 4044
imp 4363 89
all 4364
imp 4365 89
+ 4050 17
= 4049 4367
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
imp 4366 4372
imp 4373 89
= 7 4060
imp 4375 89
all 4376
imp 4377 89
+ 4065 5
= 3864 4379
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 4378 4384
imp 4385 89
s 903
+ 4387 1
= 4388 896
imp 4389 89
all 4390
imp 4391 89
imp 4392 201
imp 4393 89
imp 123 4394
imp 4395 89
imp 4386 4396
imp 4374 4397
imp 4362 4398
all 4399
spec 4400 127 3102
spec 4357 17 4401
= 4296 3852
imp 4403 89
all 4404
imp 4405 89
= 4326 3943
imp 4407 89
all 4408
imp 4409 89
= 3944 5
imp 4411 89
all 4412
imp 4413 89
= 4326 5
imp 4415 89
all 4416
imp 4417 89
imp 4414 4418
imp 4410 4419
= 4358 17
imp 4421 89
all 4422
imp 4423 89
= 4358 5
imp 4425 89
all 4426
imp 4427 89
imp 123 4428
imp 4424 4429
all 4430
spec 140 542 3102
spec 4431 2097 4432
spec 4420 903 4433
spec 117 542 3102
mp 4406 4434 4435
mp 3857 4436 3102
mp 4325 4402 4437
mp 3873 4438 3102
mp 3888 4439 3102
mp 147 3102 3102
intro 4441
intro 4442
mp 4321 4440 4443
intro 4444
dne 4445
mp 147 4314 4446
mp 123 4447 3102
subst 4276 25 142 4280 4448
subst 4266 150 394 4270 4449
mp 4250 3102 4450
= 7 542
imp 4452 89
all 4453
imp 4454 89
s 4271
+ 4456 1
= 4457 5
imp 4458 89
all 4459
imp 4460 89
= 549 542
imp 4462 89
= 4457 3827
imp 4464 89
all 4465
imp 4466 89
imp 136 4467
imp 4242 4468
s 4287
+ 4470 1
= 4471 505
imp 4472 89
all 4473
imp 4474 89
imp 123 4475
imp 4258 4476
all 4477
= 3853 127
imp 4479 89
all 4480
imp 4481 89
s 4301
+ 4483 1
= 4484 150
imp 4485 89
all 4486
imp 4487 89
imp 123 4488
imp 4482 4489
all 4490
all 4491
spec 2924 127 3102
spec 4492 17 4493
spec 4478 5 4494
spec 4469 1 4495
mp 4319 3102 3102
intro 4497
intro 4498
mp 4321 4440 4499
intro 4500
dne 4501
= 4326 549
imp 4503 89
all 4504
imp 4505 89
= 720 1
imp 4507 89
= 4038 5
imp 4509 89
all 4510
imp 4511 89
imp 4508 4512
imp 4428 4513
spec 225 549 3102
spec 4514 542 4515
= 4038 6
imp 4517 89
all 4518
imp 4519 89
imp 4520 4428
spec 282 549 3102
spec 4521 542 4522
mp 4254 4523 3102
mp 4506 4516 4524
mp 4463 4525 3102
mp 4318 4502 4526
mp 1294 4496 4527
mp 123 4528 3102
mp 2919 3102 4529
intro 4530
= 7 148
imp 4532 89
all 4533
imp 4534 89
= 1 148
+ 1 142
= 143 4537
spec 15 127 3102
spec 4538 5 4539
refl 150
law 4541
subst 4536 150 2742 4540 4542
+ 127 394
s 4544
+ 4545 1
= 4546 5
imp 4547 89
all 4548
imp 4549 89
= 1 150
+ 1 127
= 128 4552
spec 15 17 3102
spec 4553 1 4554
refl 25
law 4556
subst 4551 25 42 4555 4557
= 4546 18
imp 4559 89
all 4560
imp 4561 89
imp 4346 4562
imp 3081 4563
= 2983 127
imp 4565 89
all 4566
imp 4567 89
+ 394 17
s 4569
+ 4570 1
= 4571 150
imp 4572 89
all 4573
imp 4574 89
imp 123 4575
imp 4568 4576
all 4577
all 4578
spec 2924 5 3102
spec 4579 1 4580
spec 2922 127 4581
spec 4564 17 4582
= 1 720
refl 549
law 4585
subst 4584 549 542 3102 4586
mp 3051 3102 4587
mp 201 4583 4588
mp 147 4589 4446
subst 4550 42 25 4558 4590
subst 4535 2742 150 4543 4591
mp 2919 3102 4592
intro 4593
mp 4463 4531 4594
intro 4595
dne 4596
subst 4461 25 142 4280 4597
subst 4455 150 394 4270 4598
intro 4599
mp 4259 4451 4600
intro 4601
intro 4602
mp 3052 3102 3102
intro 4604
intro 4605
mp 3054 3102 4606
intro 4607
dne 4608
mp 3052 4603 4609
intro 4610
mp 123 3102 3102
intro 4612
intro 4613
mp 3054 3102 4614
intro 4615
dne 4616
mp 123 4611 4617
intro 4618
mp 3055 3102 3102
intro 4620
intro 4621
mp 3716 3102 4622
intro 4623
dne 4624
mp 3055 4619 4625
intro 4626
mp 3715 3102 3102
intro 4628
intro 4629
mp 3716 3102 4630
intro 4631
dne 4632
mp 3715 4627 4633
intro 4634
mp 3717 3102 3102
intro 4636
intro 4637
mp 3719 3102 4638
intro 4639
dne 4640
mp 3717 4635 4641
intro 4642
mp 3714 3102 3102
intro 4644
intro 4645
mp 3719 3102 4646
intro 4647
dne 4648
mp 3714 4643 4649
intro 4650
mp 3720 4651 3102
mp 4262 3102 4652
intro 4653
gen 4654
mp 3722 3102 4655
intro 4656
dne 4657
mp 4246 3102 4658
intro 4659
gen 4660
mp 3725 4230 4661
intro 4662
dne 4663
mp 3713 3102 4664
intro 4665
gen 4666
mp 3672 3704 4667
intro 4668
dne 4669
mp 3658 3102 4670
intro 4671
gen 4672
mp 3618 3650 4673
intro 4674
dne 4675
intro 4676
intro 4677
intro 4678
gen 4679
gen 4680
intro 4681
gen 4682
mp 3288 3601 4683
spec 3242 127 4684
spec 3202 17 4685
spec 3159 5 4686
spec 107 127 3102
mp 3113 4687 4688
mp 2967 4689 3102
mp 2982 4690 3102
intro 4691
intro 4692
intro 4693
intro 4694
intro 4695
gen 4696
gen 4697
gen 4698
gen 4699
gen 4700
gen 4701
gen 4702
gen 4703
mp 3098 3109 4704
intro 4705
+ 591 17
+ 4707 1
= 4708 150
imp 4709 89
all 4710
imp 4711 89
= 2915 4707
imp 4713 89
all 4714
imp 4715 89
+ 593 127
= 4457 4717
imp 4718 89
all 4719
imp 4720 89
+ 4717 1
= 4722 5
imp 4723 89
all 4724
imp 4725 89
imp 4726 4461
imp 4721 4727
+ 2301 1
= 4729 17
imp 4730 89
all 4731
imp 4732 89
= 4729 5
imp 4734 89
all 4735
imp 4736 89
imp 123 4737
imp 4733 4738
all 4739
+ 313 5
s 150
spec 140 4742 3102
spec 4740 4741 4743
spec 4728 25 4744
= 4742 4741
= 2914 1
imp 4747 4461
spec 125 4742 3102
spec 4748 4741 4749
= 1 4707
s 143
= 592 4752
spec 11 127 3102
spec 4753 5 4754
refl 4741
law 4756
subst 4751 4741 4742 4755 4757
mp 4746 4750 4758
mp 4716 4745 4759
= 4722 3827
imp 4761 89
all 4762
imp 4763 89
imp 136 4764
imp 4242 4765
+ 2097 17
+ 4767 1
= 4768 505
imp 4769 89
all 4770
imp 4771 89
imp 123 4772
imp 4258 4773
all 4774
+ 3852 17
+ 4776 1
= 4777 150
imp 4778 89
all 4779
imp 4780 89
imp 123 4781
imp 4482 4782
all 4783
all 4784
spec 159 313 3102
spec 4785 17 4786
spec 4775 5 4787
spec 4766 1 4788
mp 1294 4789 3102
mp 123 4790 3102
mp 4712 4760 4791
intro 4792
intro 4793
gen 4794
gen 4795
gen 4796
gen 4797
mp 2925 4706 4798
intro 4799
mp 795 3102 3102
intro 4801
intro 4802
mp 797 3102 4803
intro 4804
dne 4805
= 0 17
imp 4807 89
= 0 1
imp 4809 89
imp 4810 259
imp 112 4811
spec 225 0 3102
spec 4812 17 4813
mp 3566 4814 3588
refl 0
law 4816
subst 206 0 17 3102 4817
mp 780 3102 4818
intro 4819
mp 4808 4815 4820
mp 523 4806 4821
imp 1713 781
= 162 593
imp 4824 89
imp 760 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 389 4830
imp 4831 89
imp 4823 4832
imp 4833 89
= 208 127
imp 4835 89
imp 2785 206
+ 1586 1
= 4838 2097
imp 4839 89
imp 4455 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 2791 4845
imp 4846 89
imp 4837 4847
imp 4848 89
= 1620 593
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
= 5 183
imp 4853 4855
imp 4854 1714
imp 4857 89
imp 4856 4858
mp 4857 3102 3102
intro 4860
intro 4861
mp 4859 3102 4862
intro 4863
dne 4864
= 0 208
imp 259 4810
spec 204 0 3102
spec 4867 208 4868
spec 250 1 3102
mp 250 4869 4870
= 208 0
imp 4872 4853
imp 4853 4872
imp 4874 89
imp 4873 4875
= 208 591
imp 1713 4877
s 6
+ 4879 1
= 4880 142
imp 4881 89
all 4882
imp 4883 89
+ 1620 6
= 4885 593
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 4884 4890
imp 4891 89
imp 389 4892
imp 4893 89
imp 4878 4894
imp 4895 89
= 1 593
imp 2785 4897
= 2805 2097
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 760 4903
imp 4904 89
imp 2791 4905
imp 4906 89
imp 4898 4907
imp 4908 89
= 1588 2097
imp 4910 89
all 4911
imp 4912 89
imp 206 4913
imp 4913 206
imp 4915 89
imp 4914 4916
imp 4917 89
imp 4909 4918
= 1 2097
imp 781 4920
= 1521 3852
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
imp 409 4926
imp 4927 89
imp 255 4928
imp 4929 89
imp 4921 4930
imp 4931 89
= 70 3852
imp 4933 89
all 4934
imp 4935 89
imp 206 4936
imp 4936 206
imp 4938 89
imp 4937 4939
imp 4940 89
imp 4932 4941
all 4942
spec 2884 591 3102
spec 4943 127 4944
spec 4919 208 4945
+ 378 208
= 4947 591
imp 4948 89
imp 4884 4949
imp 4950 89
+ 751 1
= 4952 593
imp 4953 89
imp 760 4954
imp 4955 89
imp 4956 4909
= 394 0
imp 4958 4920
= 246 542
imp 4960 89
all 4961
imp 4962 89
+ 2819 5
= 4964 3852
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 4455 4969
imp 4970 89
imp 4963 4971
imp 4972 89
imp 4959 4973
imp 4974 89
imp 4842 4975
all 4976
= 818 3852
imp 4978 89
imp 453 4979
imp 4980 89
= 1 3852
imp 780 4982
= 1503 3943
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
imp 453 4988
imp 4989 89
imp 523 4990
imp 4991 89
imp 4983 4992
imp 4993 89
imp 4981 4994
all 4995
all 4996
spec 1518 591 3102
spec 4997 127 4998
spec 4977 17 4999
spec 4957 208 5000
= 6 1
imp 5002 89
+ 2010 1
= 5004 5
imp 5005 89
all 5006
imp 5007 89
imp 5003 5008
imp 201 5009
spec 225 208 3102
spec 5010 127 5011
mp 786 5012 3102
mp 4836 5013 3102
mp 4884 3102 5014
+ 751 6
= 5016 1
s 787
+ 751 5
s 5019
= 5020 208
refl 5018
law 5022
subst 5021 787 142 3102 5023
+ 1 929
+ 51 5025
= 1 5020
= 5020 1
+ 5025 51
* 127 142
+ 5 5030
+ 5031 51
= 5032 1
+ 51 929
+ 1 5034
+ 5 246
+ 51 8
= 5036 5037
spec 34 1 3102
spec 33 51 5039
spec 5038 929 5040
+ 929 51
+ 1 5042
+ 5030 51
+ 5 5044
= 5045 8
+ 5030 1
+ 1 5030
= 5047 5048
spec 15 929 3102
spec 5049 51 5050
refl 5043
law 5052
subst 5046 5042 5034 5051 5053
+ 5031 1
+ 5 5047
= 5055 5056
spec 23 1 3102
spec 22 929 5058
spec 5057 51 5059
subst 5033 5043 5035 5054 5060
subst 5033 5035 5026 5041 5061
s 5025
= 1 5032
+ 5025 0
s 5065
+ 5031 0
s 5067
= 5068 208
add0 5025
law 5070
refl 5066
law 5072
subst 5069 5065 5025 5071 5073
addS 5025 0
law 5075
subst 5033 5066 5063 5074 5076
refl 5029
law 5078
subst 5064 5029 5063 5077 5079
= 5019 1
spec 5049 1 5050
= 5019 13
* 1 142
= 1620 5084
spec 66 127 3102
spec 5085 17 5086
refl 787
law 5088
subst 5083 378 929 5087 5089
subst 5081 930 5025 5082 5090
subst 5021 787 5025 5091 5023
subst 5028 5063 5029 5080 5092
subst 5028 5029 5026 5062 5093
subst 5027 5018 5026 5094 5023
+ 929 246
+ 51 5
+ 5030 5097
= 5098 1
+ 51 930
+ 5030 5
+ 51 5101
= 5102 246
refl 5100
law 5104
subst 5103 930 5025 5082 5105
+ 5030 246
+ 51 5047
= 5107 5108
* 142 394
+ 5110 8
+ 5110 1
+ 5 5112
= 5111 5113
all 5114
spec 34 929 3102
spec 5115 51 5116
spec 5109 1 5117
subst 5099 5100 5026 5106 5118
+ 929 208
+ 5030 6
= 5121 5047
+ 1 51
spec 15 1 3102
spec 14 51 5124
+ 5 51
= 1 5126
= 5126 1
+ 1 0
s 5129
+ 5 0
s 5131
= 5132 208
add0 1
law 5134
refl 5130
law 5136
subst 5133 5129 1 5135 5137
addS 1 0
law 5139
subst 5128 5130 208 5138 5140
refl 5123
law 5142
subst 5127 5123 208 5141 5143
subst 5002 5123 246 5125 5144
refl 5120
law 5146
subst 5122 208 246 5145 5147
+ 1 6
= 5016 5149
refl 4947
law 5151
subst 5150 378 929 5087 5152
subst 5017 5120 5096 5148 5153
subst 5017 5096 5026 5119 5154
subst 5017 5026 5018 5095 5155
subst 5017 5018 591 5024 5156
mp 4948 5015 5157
intro 5158
mp 4951 5001 5159
mp 4896 4946 5160
mp 4874 3102 3102
intro 5162
intro 5163
mp 4876 5161 5164
intro 5165
dne 5166
mp 4853 5167 3102
refl 208
law 5169
subst 2890 208 0 5168 5170
mp 4866 4871 5171
intro 5172
dne 5173
intro 5174
mp 4854 4865 5175
refl 5
law 5177
subst 1399 5 17 5176 5178
imp 2785 1713
* 394 142
+ 5181 1
= 5182 2097
imp 5183 89
imp 4455 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 2791 5189
imp 5190 89
imp 5180 5191
imp 5192 89
imp 4956 5193
imp 4958 781
= 7 549
imp 5196 89
all 5197
imp 5198 89
* 542 17
+ 5200 1
= 5201 3852
imp 5202 89
imp 5199 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 4963 5208
imp 5209 89
imp 5195 5210
imp 5211 89
imp 4842 5212
all 5213
= 787 3943
imp 5215 89
imp 786 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 523 5221
imp 5222 89
imp 782 5223
imp 5224 89
imp 4981 5225
all 5226
all 5227
spec 826 591 3102
spec 5228 127 5229
spec 5214 17 5230
spec 5194 208 5231
mp 4951 5232 5159
subst 4849 17 5 5179 5233
mp 4834 3102 5234
intro 5235
mp 4856 3102 3102
intro 5237
intro 5238
mp 4859 3102 5239
intro 5240
dne 5241
* 127 183
= 5243 591
spec 4851 183 3102
* 142 313
= 5246 1
+ 5243 0
= 5248 591
imp 5249 89
imp 389 5250
= 0 127
imp 5252 89
= 2 142
imp 5254 89
all 5255
imp 5256 89
spec 4812 127 4813
spec 112 127 3102
mp 5257 5258 5259
subst 206 0 127 3102 4817
mp 1713 3102 5261
intro 5262
mp 5253 5260 5263
mp 389 3102 5264
+ 5246 0
= 5266 1
+ 378 127
+ 751 142
= 5269 1
= 5269 4952
subst 2890 208 127 3102 5170
refl 5268
law 5273
subst 5271 127 208 5272 5274
subst 5270 4947 591 5157 5275
+ 929 127
= 1 5269
= 5269 4537
subst 5279 378 929 5087 5274
subst 5278 5268 5277 5280 5274
+ 51 17
* 127 5282
+ 51 127
* 142 5284
= 5285 1
+ 127 929
spec 4538 929 4539
* 127 51
+ 5289 378
* 142 51
+ 5291 751
= 5292 1
+ 127 378
+ 142 751
= 5295 143
refl 5294
law 5297
subst 5296 378 929 5087 5298
+ 1 751
= 5292 5300
spec 53 127 3102
refl 5290
law 5303
subst 5301 5289 127 5302 5304
subst 5293 5294 5287 5299 5305
* 142 246
+ 5291 1620
= 5307 5308
* 394 8
+ 1586 1588
= 5310 5311
all 5312
spec 74 127 3102
spec 5313 51 5314
spec 5309 17 5315
subst 5286 5290 5287 5306 5316
subst 5286 5287 5277 5288 5317
= 5246 1620
= 313 1
+ 17 51
spec 4553 51 4554
+ 127 51
= 1 5323
= 5323 1
+ 17 0
s 5326
+ 127 0
s 5328
= 5329 208
add0 17
law 5331
refl 5327
law 5333
subst 5330 5326 17 5332 5334
addS 17 0
law 5336
subst 5325 5327 183 5335 5337
refl 5321
law 5339
subst 5324 5321 183 5338 5340
subst 5320 5321 5282 5322 5341
refl 5243
law 5343
subst 5319 183 5282 5342 5344
subst 5247 5283 5277 5318 5345
subst 5247 5277 5268 5281 5346
subst 5247 5268 591 5276 5347
= 1 5246
subst 5349 5243 5277 5346 5344
+ 5277 0
add0 5277
law 5352
= 5266 5129
refl 5248
law 5355
subst 5354 5243 5277 5346 5356
subst 5267 5351 5277 5353 5357
subst 5267 5277 5243 5350 5358
subst 5267 5243 591 5348 5359
mp 5249 5265 5360
intro 5361
mp 5249 3102 3102
intro 5363
intro 5364
mp 5251 5362 5365
intro 5366
dne 5367
= 1 5266
subst 5369 5248 5277 5358 5356
subst 5247 5277 5248 5370 5346
subst 5247 5248 591 5368 5371
mp 5244 5245 5372
intro 5373
mp 4853 5242 5374
subst 1399 5 183 5375 5178
imp 5251 89
+ 5246 1
= 5378 593
imp 5379 89
imp 760 5380
imp 5381 89
= 313 0
imp 2785 5383
* 394 591
+ 5385 1
= 5386 2097
imp 5387 89
imp 4455 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 2791 5393
imp 5394 89
imp 5384 5395
imp 5396 89
imp 5382 5397
spec 5214 183 5230
spec 5398 0 5399
mp 5377 5400 5362
subst 4849 183 5 5376 5401
mp 4834 3102 5402
intro 5403
mp 4836 5236 5404
intro 5405
dne 5406
intro 5407
mp 788 3102 3102
intro 5409
intro 5410
mp 790 3102 5411
intro 5412
dne 5413
mp 788 5408 5414
intro 5415
mp 786 3102 3102
intro 5417
intro 5418
mp 790 3102 5419
intro 5420
dne 5421
mp 786 5416 5422
intro 5423
mp 791 5424 3102
mp 4834 3102 5425
intro 5426
gen 5427
mp 793 4822 5428
intro 5429
dne 5430
mp 2907 3102 5431
intro 5432
mp 782 3102 3102
intro 5434
intro 5435
mp 797 3102 5436
intro 5437
dne 5438
mp 780 5439 3102
mp 2893 3102 3102
intro 5441
intro 5442
mp 2895 3102 5443
intro 5444
dne 5445
= 0 313
= 246 591
imp 5448 89
all 5449
imp 5450 89
spec 4867 313 4868
spec 250 127 3102
mp 5451 5452 5453
= 1 591
= 48 591
imp 5456 89
all 5457
imp 5458 89
spec 1338 313 3102
= 59 593
imp 5461 89
all 5462
imp 5463 89
subst 5464 17 0 3102 3102
mp 5459 5460 5465
refl 313
law 5467
subst 5455 313 0 5466 5468
mp 5447 5454 5469
intro 5470
dne 5471
intro 5472
mp 2892 5446 5473
subst 119 5 0 5440 5474
intro 5475
mp 799 3102 5476
spec 4867 17 4868
mp 523 5478 3102
refl 17
law 5480
subst 1501 17 0 3102 5481
mp 4807 5479 5482
intro 5483
dne 5484
intro 5485
mp 2904 5477 5486
intro 5487
mp 2907 3102 5488
intro 5489
mp 1760 5433 5490
intro 5491
dne 5492
intro 5493
intro 5494
gen 5495
gen 5496
gen 5497
gen 5498
mp 2913 4800 5499
intro 5500
+ 142 163
= 5502 1575
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
+ 0 1620
= 1629 5510
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 1154
spec 1584 5 3102
spec 5518 17 5519
+ 394 761
= 5521 1621
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
+ 17 1586
= 5529 1589
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
imp 1605 5536
all 5537
spec 1640 5 3102
spec 5538 1 5539
spec 1638 17 5540
+ 394 1620
= 1629 5542
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 1514 5549
= 1 142
imp 781 5551
= 1521 394
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
imp 409 5557
imp 5558 89
imp 255 5559
imp 5560 89
imp 5552 5561
imp 5562 89
+ 542 268
= 1574 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 5563 5571
all 5572
spec 1711 17 3102
spec 5573 5 5574
spec 5550 1 5575
mp 1532 5576 3102
mp 1708 5541 5577
subst 5528 1 0 3102 5578
mp 5509 5520 5579
intro 5580
mp 2877 3102 5581
= 1503 0
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
imp 453 5587
imp 5588 89
imp 523 5589
imp 5590 89
imp 799 5591
imp 5592 89
imp 5593 89
all 5594
imp 2869 89
all 5596
imp 5597 89
spec 1536 0 3102
spec 5598 5 5599
imp 1713 206
+ 1620 5
= 5602 0
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 786 5607
imp 5608 89
imp 389 5609
imp 5610 89
imp 5601 5611
imp 5612 89
imp 5613 206
spec 2871 17 3102
spec 5614 1 5615
mp 5593 5616 3102
= 5521 5510
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 5624 119
imp 119 5624
imp 5626 89
imp 5625 5627
= 17 142
imp 1713 5629
= 695 142
imp 5631 89
all 5632
imp 5633 89
+ 1620 127
= 5635 394
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
imp 5634 5640
imp 5641 89
imp 389 5642
imp 5643 89
imp 5630 5644
imp 5645 89
+ 542 1586
+ 0 1588
= 5647 5648
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 768
imp 768 5655
imp 5657 89
imp 5656 5658
imp 5659 89
imp 5613 5660
imp 5646 5661
= 5 394
imp 2785 5663
= 2792 542
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 541 5669
imp 5670 89
imp 2791 5671
imp 5672 89
imp 5664 5673
imp 5674 89
= 2805 0
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 760 5680
imp 5681 89
imp 2791 5682
imp 5683 89
imp 4837 5684
imp 5685 89
+ 549 2817
+ 0 2819
= 5687 5688
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 119
imp 119 5695
imp 5697 89
imp 5696 5698
imp 5699 89
imp 5686 5700
imp 5675 5701
all 5702
= 5 542
imp 4958 5704
+ 2819 17
= 5706 549
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
imp 713 5711
imp 5712 89
imp 4963 5713
imp 5714 89
imp 5705 5715
imp 5716 89
imp 4958 1399
= 4964 127
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
imp 4455 5723
imp 5724 89
imp 4963 5725
imp 5726 89
imp 5718 5727
imp 5728 89
* 549 5
+ 720 5730
* 549 1
+ 142 5732
= 5731 5733
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 119
imp 119 5740
imp 5742 89
imp 5741 5743
imp 5744 89
imp 5729 5745
imp 5717 5746
all 5747
all 5748
= 542 0
imp 5750 2786
= 246 549
imp 5752 89
all 5753
imp 5754 89
+ 5732 17
= 5756 142
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
imp 2214 5761
imp 5762 89
imp 5755 5763
imp 5764 89
imp 5751 5765
imp 5766 89
imp 5750 1399
+ 5732 5
= 5769 127
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
imp 5199 5774
imp 5775 89
imp 5755 5776
imp 5777 89
imp 5768 5778
imp 5779 89
* 720 5
+ 394 5781
* 720 1
+ 142 5783
= 5782 5784
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5791 119
imp 119 5791
imp 5793 89
imp 5792 5794
imp 5795 89
imp 5780 5796
imp 5767 5797
all 5798
all 5799
all 5800
spec 2838 17 3102
spec 5801 127 5802
spec 5749 0 5803
spec 5703 5 5804
spec 5662 1 5805
mp 2852 5806 3102
mp 5593 5807 3102
mp 5625 3102 3102
intro 5809
intro 5810
mp 5628 5808 5811
intro 5812
dne 5813
= 1620 5
imp 5815 89
all 5816
imp 5817 89
= 5529 5648
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5818 5825
spec 1653 17 3102
spec 5826 127 5827
mp 1773 5828 3102
mp 5624 5814 5829
subst 768 1 0 5617 5830
mp 781 3102 5831
intro 5832
gen 5833
mp 5595 5600 5834
intro 5835
dne 5836
intro 5837
mp 2878 5582 5838
intro 5839
intro 5840
gen 5841
gen 5842
gen 5843
mp 2885 5501 5844
intro 5845
= 0 0
imp 781 5847
+ 70 0
= 5849 0
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 255 5854
imp 5855 89
imp 255 5856
imp 5857 89
imp 5848 5858
imp 5859 89
= 2841 0
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
imp 2064 5865
imp 5866 89
imp 523 5867
imp 5868 89
imp 782 5869
imp 5870 89
imp 5593 119
imp 5871 5872
= 1716 0
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
imp 1097 5878
imp 5879 89
imp 389 5880
imp 5881 89
imp 4823 5882
imp 5883 89
imp 5613 119
imp 5884 5885
all 5886
all 5873
all 5888
spec 2857 0 3102
spec 5889 5 5890
spec 5887 1 5891
spec 5873 0 5892
mp 2869 5893 3102
intro 4817
mp 5848 3102 5895
mp 255 3102 3102
* 5 0
+ 5898 0
= 5899 0
spec 5851 0 3102
* 17 0
+ 5902 0
= 5903 1
+ 0 0
add0 0
law 5906
= 5903 5129
mul0 5
law 5909
refl 5899
law 5911
subst 5908 5898 0 5910 5912
subst 5904 5905 0 5907 5913
mp 5900 5901 5914
intro 5915
mp 5853 5897 5916
intro 5917
intro 5918
mp 5857 5896 5919
intro 5920
mp 5860 5894 5921
intro 5922
gen 5923
gen 5924
mp 2872 5846 5925
intro 5926
imp 5634 2843
imp 5928 89
= 1716 394
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
imp 1097 5934
imp 5935 89
= 127 17
imp 750 5931
imp 5938 89
imp 5937 89
imp 119 5940
= 592 394
imp 5942 89
all 5943
imp 5944 89
+ 761 127
= 5946 394
imp 5947 89
imp 5945 5948
imp 5949 89
= 2983 542
imp 5951 89
all 5952
imp 5953 89
* 394 17
+ 5955 142
= 5956 542
imp 5957 89
imp 5954 5958
imp 5959 89
= 4838 542
imp 5961 89
imp 4455 5962
imp 5963 89
= 142 1
imp 5965 89
imp 37 5966
imp 5967 89
imp 5964 5968
imp 5960 5969
= 3705 549
imp 5971 89
all 5972
imp 5973 89
* 542 127
+ 5975 394
= 5976 549
imp 5977 89
imp 5974 5978
imp 5979 89
+ 2817 1
= 5981 549
imp 5982 89
imp 5199 5983
imp 5984 89
= 394 1
imp 5986 89
imp 767 5987
imp 5988 89
imp 5985 5989
imp 5980 5990
all 5991
= 695 720
imp 5993 89
all 5994
imp 5995 89
* 549 142
+ 5997 17
= 5998 720
imp 5999 89
imp 5996 6000
imp 6001 89
= 7 720
imp 6003 89
all 6004
imp 6005 89
+ 5730 1
= 6007 720
imp 6008 89
imp 6006 6009
imp 6010 89
= 142 5
imp 6012 769
imp 6013 89
imp 6011 6014
imp 6002 6015
all 6016
all 6017
= 695 896
imp 6019 89
all 6020
imp 6021 89
* 720 127
+ 6023 17
= 6024 896
imp 6025 89
imp 6022 6026
imp 6027 89
= 7 896
imp 6029 89
all 6030
imp 6031 89
+ 5781 1
= 6033 896
imp 6034 89
imp 6032 6035
imp 6036 89
imp 6037 771
imp 6028 6038
all 6039
all 6040
all 6041
= 752 903
imp 6043 89
imp 750 6044
imp 6045 89
= 762 903
imp 6047 89
imp 760 6048
imp 6049 89
imp 6050 771
imp 6046 6051
all 6052
all 6053
all 6054
all 6055
spec 778 394 3102
spec 6056 142 6057
spec 6042 5 6058
spec 6018 127 6059
spec 5992 1 6060
spec 5970 17 6061
mp 5950 6062 3102
mp 5939 6063 3102
mp 5937 3102 3102
intro 6065
intro 6066
mp 5941 6064 6067
intro 6068
dne 6069
intro 6070
mp 750 3102 3102
mp 5930 6072 3102
intro 6073
mp 5939 6071 6074
mp 5937 3102 6075
intro 6076
gen 6077
mp 5932 3102 6078
intro 6079
dne 6080
intro 6081
mp 5933 3102 3102
intro 6083
intro 6084
mp 5935 3102 6085
intro 6086
dne 6087
mp 5933 6082 6088
intro 6089
mp 1097 3102 3102
intro 6091
intro 6092
mp 5935 3102 6093
intro 6094
dne 6095
mp 1097 6090 6096
intro 6097
= 5 142
imp 1713 6099
imp 389 5936
imp 6101 89
imp 6100 6102
mp 6101 3102 3102
intro 6104
intro 6105
mp 6103 3102 6106
intro 6107
dne 6108
mp 389 6109 5264
mp 5936 6098 6110
intro 6111
mp 5634 3102 3102
mp 2842 6113 3102
intro 6114
mp 5929 6112 6115
mp 37 3102 6116
intro 6117
gen 6118
mp 2844 3102 6119
intro 6120
dne 6121
intro 6122
mp 2845 3102 3102
intro 6124
intro 6125
mp 2847 3102 6126
intro 6127
dne 6128
mp 2845 6123 6129
intro 6130
mp 2064 3102 3102
intro 6132
intro 6133
mp 2847 3102 6134
intro 6135
dne 6136
mp 2064 6131 6137
intro 6138
mp 2849 3102 3102
intro 6140
intro 6141
mp 2851 3102 6142
intro 6143
dne 6144
mp 523 6145 4821
mp 2848 6139 6146
mp 119 3102 6147
intro 6148
mp 1502 3102 3102
intro 6150
intro 6151
mp 1513 3102 6152
intro 6153
dne 6154
mp 780 6155 3102
subst 1205 1 127 6156 3424
mp 2840 3102 3102
intro 6158
intro 6159
mp 2851 3102 6160
intro 6161
dne 6162
mp 780 6163 3102
subst 768 127 1 6157 6164
mp 119 3102 6165
intro 6166
mp 1760 6149 6167
intro 6168
dne 6169
intro 6170
intro 6171
gen 6172
gen 6173
gen 6174
gen 6175
mp 2858 5927 6176
intro 6177
imp 2785 89
+ 127 2817
+ 17 2819
= 6180 6181
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
+ 142 5730
+ 17 5732
= 6189 6190
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 4455 768
imp 895 6198
imp 6197 6199
+ 127 5781
+ 17 5783
= 6201 6202
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
imp 5199 119
imp 2214 6210
imp 6209 6211
all 6212
spec 2756 142 3102
spec 6213 5 6214
spec 6200 1 6215
= 2818 6181
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
+ 394 2819
= 6180 6224
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
+ 542 5732
= 6189 6232
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
+ 542 5730
= 6240 6190
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6247 6197
imp 6239 6248
+ 127 5783
= 5782 6250
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
= 5782 6202
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6209 6264
imp 6257 6265
all 6266
* 896 5
+ 142 6268
* 896 1
+ 127 6270
= 6269 6271
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
+ 127 6268
+ 17 6270
= 6279 6280
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
= 6269 6280
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
imp 6287 6294
imp 6278 6295
all 6296
all 6297
spec 1617 142 3102
spec 6298 5 6299
spec 6267 127 6300
spec 6249 1 6301
imp 4958 5551
= 4964 394
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
imp 4455 6308
imp 6309 89
imp 4963 6310
imp 6311 89
imp 6303 6312
imp 6313 89
+ 17 5730
= 6315 6232
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6314 6322
imp 781 4277
= 1521 542
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
imp 409 6329
imp 6330 89
imp 255 6331
imp 6332 89
imp 6324 6333
imp 6334 89
+ 549 268
= 1574 6336
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
imp 6335 6343
all 6344
spec 1711 127 3102
spec 6345 142 6346
spec 6323 5 6347
mp 2803 6348 3102
mp 6231 6302 6349
+ 142 2817
= 6351 6181
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
+ 394 5732
= 6240 6359
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
+ 394 5730
= 6367 6190
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 6247
imp 6366 6375
+ 549 5781
= 6377 6250
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
= 6377 6202
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6209 6391
imp 6384 6392
all 6393
spec 6298 127 6299
spec 6394 17 6395
spec 6376 1 6396
mp 2827 6397 3102
+ 17 2817
= 6399 2820
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
+ 127 5730
= 6407 6190
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
+ 127 5732
= 6315 6415
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6414 6422
+ 17 5781
= 6424 6250
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6209 6431
all 6432
spec 1640 142 3102
spec 6433 1 6434
spec 6423 17 6435
imp 4958 1501
= 4964 142
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 4455 6442
imp 6443 89
imp 4963 6444
imp 6445 89
imp 6437 6446
imp 6447 89
= 6315 6359
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6448 6455
spec 5573 142 5574
spec 6456 1 6457
mp 2816 6458 3102
mp 6406 6436 6459
mp 6358 6398 6460
mp 6223 6350 6461
mp 6188 6216 6462
mp 2800 3102 3102
intro 6464
intro 6465
mp 2802 3102 6466
intro 6467
dne 6468
= 0 142
imp 6470 89
= 2 394
imp 6472 89
all 6473
imp 6474 89
spec 4812 142 4813
spec 112 142 3102
mp 6475 6476 6477
subst 206 0 142 3102 4817
mp 2785 3102 6479
intro 6480
mp 6471 6478 6481
mp 2791 6469 6482
mp 541 3102 3102
intro 6484
intro 6485
mp 2798 6483 6486
intro 6487
dne 6488
mp 541 6463 6489
mp 2813 3102 3102
intro 6491
intro 6492
mp 2815 3102 6493
intro 6494
dne 6495
mp 2791 6496 6482
mp 760 3102 3102
intro 6498
intro 6499
mp 2811 6497 6500
intro 6501
dne 6502
mp 760 6490 6503
mp 119 3102 6504
intro 6505
mp 2804 3102 3102
intro 6507
intro 6508
mp 2815 3102 6509
intro 6510
dne 6511
mp 2785 6512 3102
subst 1205 1 17 6513 3424
+ 394 2768
+ 142 48
= 6515 6516
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6523 5937
imp 5937 6523
imp 6525 89
imp 6524 6526
+ 542 2768
= 6528 2770
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 6535 5965
imp 5965 6535
imp 6537 89
imp 6536 6538
imp 6539 89
spec 2783 127 3102
spec 6540 17 6541
mp 6524 3102 3102
intro 6543
intro 6544
mp 6527 6542 6545
intro 6546
dne 6547
+ 542 69
+ 394 70
= 6549 6550
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
subst 6557 142 0 3102 3102
mp 6523 6548 6558
subst 5965 17 1 6514 6559
mp 2787 3102 3102
intro 6561
intro 6562
mp 2802 3102 6563
intro 6564
dne 6565
mp 2785 6566 3102
subst 768 127 1 6560 6567
mp 119 3102 6568
intro 6569
mp 6179 6506 6570
intro 6571
dne 6572
intro 6573
mp 2828 3102 6574
= 6180 2820
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
+ 127 2819
= 2818 6583
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
= 6240 5733
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6197 6247
imp 6597 6598
spec 6394 5 6395
spec 6599 17 6600
= 6315 5733
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 6197 6608
spec 6433 5 6434
spec 6609 127 6610
mp 6231 6611 6349
mp 6590 6601 6612
subst 1399 5 1 3102 5178
subst 6455 1 5 6614 6459
mp 6582 6613 6615
intro 6616
mp 2829 6575 6617
intro 6618
intro 6619
intro 6620
gen 6621
gen 6622
gen 6623
gen 6624
gen 6625
mp 2839 6178 6626
intro 6627
* 0 17
+ 142 6629
= 6630 1
= 2769 1
= 2769 128
spec 49 1 3102
refl 2770
law 6635
subst 6633 48 0 6634 6636
subst 6632 5326 17 5332 6637
subst 6631 2770 17 6638 3102
= 1 6630
add0 127
law 6641
= 6630 143
spec 49 5 3102
refl 2769
law 6645
subst 6643 2768 0 6644 6646
subst 6631 5328 127 6642 6647
subst 6640 2769 127 6648 6646
subst 5965 2769 17 6639 6649
mp 5937 3102 6650
intro 6651
gen 6652
mp 2773 3102 6653
intro 6654
dne 6655
mp 37 3102 6656
intro 6657
gen 6658
mp 2776 3102 6659
intro 6660
dne 6661
intro 6662
mp 2778 3102 6663
+ 142 2768
= 6665 2770
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
+ 17 2768
= 6673 2770
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
spec 2766 0 3102
spec 6680 5 6681
subst 6672 5 1 3102 6682
intro 6683
mp 2779 6664 6684
intro 6685
gen 6686
gen 6687
mp 2784 6628 6688
intro 6689
+ 5 5902
+ 5 70
= 6691 6692
imp 6693 89
all 6694
imp 6695 89
spec 2763 0 3102
+ 1 5898
= 6698 6698
spec 6694 0 3102
refl 6698
law 6701
mp 6699 6700 6702
intro 6703
mp 6696 6697 6704
intro 6705
gen 6706
gen 6707
mp 2767 6690 6708
intro 6709
imp 294 768
imp 136 6711
spec 229 5 3102
spec 6712 1 6713
+ 5 142
= 695 6715
imp 6716 89
all 6717
imp 6718 89
imp 6719 136
imp 1612 6720
+ 5 394
= 184 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 123
imp 6188 6727
all 6728
spec 2750 17 3102
spec 6729 5 6730
spec 6721 1 6731
mp 1628 6732 3102
= 128 2742
imp 6734 89
all 6735
imp 6736 89
= 695 5
imp 6738 89
all 6739
imp 6740 89
imp 665 6741
imp 5634 6742
= 592 17
imp 6744 89
all 6745
imp 6746 89
imp 123 3152
imp 6747 6748
all 6749
spec 140 6 3102
spec 6750 17 6751
spec 6743 42 6752
mp 2064 6753 3102
= 25 42
spec 6735 1 3102
mp 6755 6756 4555
intro 6757
mp 6737 6754 6758
mp 2746 6733 6759
mp 123 6714 6760
= 7 2696
imp 6762 89
all 6763
imp 6764 89
= 184 6715
imp 6766 89
all 6767
imp 6768 89
imp 6769 123
imp 1605 6770
spec 6729 1 6730
spec 6771 5 6772
+ 142 1588
= 5529 6774
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 1612 6781
= 6399 6583
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 6188 6789
all 6790
spec 1640 17 3102
spec 6791 5 6792
spec 6782 1 6793
mp 1628 6794 3102
mp 1637 6773 6795
= 128 2696
imp 6797 89
all 6798
imp 6799 89
imp 665 201
imp 1097 6801
+ 5 17
imp 123 6741
imp 3081 6804
all 6805
spec 140 208 3102
spec 6806 17 6807
spec 6802 6803 6808
mp 453 6809 3102
= 18 6803
spec 6798 5 3102
spec 4553 5 4554
mp 6811 6812 6813
intro 6814
mp 6800 6810 6815
mp 6765 6796 6816
mp 219 6761 6817
intro 6818
intro 6819
intro 6820
gen 6821
gen 6822
gen 6823
mp 2757 6710 6824
intro 6825
= 184 17
imp 6827 89
all 6828
imp 6829 89
spec 196 5 3102
+ 2742 1
= 6832 17
imp 6833 89
all 6834
imp 6835 89
= 695 2694
imp 6837 89
all 6838
imp 6839 89
+ 2694 1
= 6841 5
imp 6842 89
all 6843
imp 6844 89
imp 6845 6741
imp 6840 6846
spec 6750 42 6751
spec 6847 5 6848
mp 2746 6849 3102
imp 201 6845
imp 1605 6851
+ 17 394
+ 6853 1
= 6854 5
imp 6855 89
all 6856
imp 6857 89
imp 201 6858
imp 6188 6859
all 6860
spec 2740 17 3102
spec 6861 1 6862
spec 6852 5 6863
mp 1637 6864 6795
imp 302 453
spec 589 5 3102
spec 6866 1 6867
mp 215 6868 3102
mp 409 6865 6869
mp 6836 6850 6870
mp 6830 6831 6871
intro 6872
dne 6873
intro 6874
intro 6875
gen 6876
gen 6877
gen 6878
mp 2751 6826 6879
intro 6880
= 25 183
imp 6882 89
all 6883
imp 6884 89
= 128 313
imp 6886 89
all 6887
imp 6888 89
imp 6741 136
imp 6889 6890
= 143 17
imp 6892 89
all 6893
imp 6894 89
imp 123 665
imp 6895 6896
all 6897
spec 140 5 3102
spec 6898 6 6899
spec 6891 1 6900
spec 117 5 3102
mp 6885 6901 6902
mp 201 6903 3102
+ 127 142
+ 6905 1
= 6906 17
imp 6907 89
all 6908
imp 6909 89
= 174 17
imp 6911 89
all 6912
imp 6913 89
= 6906 150
imp 6915 89
all 6916
imp 6917 89
+ 142 394
+ 6919 1
= 6920 148
imp 6921 89
all 6922
imp 6923 89
= 149 5
imp 6925 89
all 6926
imp 6927 89
= 6920 5
imp 6929 89
all 6930
imp 6931 89
imp 6928 6932
imp 6924 6933
+ 394 542
+ 6935 1
= 6936 17
imp 6937 89
all 6938
imp 6939 89
= 6936 5
imp 6941 89
all 6942
imp 6943 89
imp 123 6944
imp 6940 6945
all 6946
spec 140 2696 3102
spec 6947 25 6948
spec 6934 5 6949
= 128 127
imp 6951 89
all 6952
imp 6953 89
= 6920 3827
imp 6955 89
all 6956
imp 6957 89
imp 4346 6958
imp 3113 6959
+ 4569 1
= 6961 505
imp 6962 89
all 6963
imp 6964 89
imp 123 6965
imp 3118 6966
all 6967
= 3160 127
imp 6969 89
all 6970
imp 6971 89
= 4288 150
imp 6973 89
all 6974
imp 6975 89
imp 123 6976
imp 6972 6977
all 6978
all 6979
spec 159 17 3102
spec 6980 17 6981
spec 6968 127 6982
spec 6960 1 6983
spec 107 17 3102
mp 6954 6984 6985
= 1588 5
imp 6987 89
all 6988
imp 6989 89
imp 207 4346
imp 6990 6991
spec 1347 127 3102
spec 6992 1 6993
+ 148 1588
= 1587 6995
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
imp 7002 5818
imp 5818 7002
imp 7004 89
imp 7003 7005
+ 4569 2819
= 2818 7007
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 7014 6990
imp 6990 7014
imp 7016 89
imp 7015 7017
imp 7018 89
+ 2715 5732
= 6407 7020
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
= 2819 5
imp 7028 89
all 7029
imp 7030 89
imp 7027 7031
imp 7031 7027
imp 7033 89
imp 7032 7034
imp 7035 89
all 7036
spec 2730 127 3102
spec 7037 17 7038
spec 7019 1 7039
mp 7003 3102 3102
intro 7041
intro 7042
mp 7006 7040 7043
intro 7044
dne 7045
subst 4551 25 5 3102 4557
subst 6223 5 25 7047 3102
mp 7002 7046 7048
mp 5818 6994 7049
mp 207 7050 3102
mp 665 6986 7051
mp 6918 6950 7052
= 150 1
imp 7054 6928
spec 125 25 3102
spec 7055 5 7056
mp 120 7057 3102
mp 6914 7053 7058
intro 7059
= 127 1
imp 7061 89
imp 3152 7062
spec 204 17 3102
spec 7063 5 7064
mp 3081 7065 3102
= 5328 1
= 5328 128
subst 1205 1 0 3102 3424
refl 5326
law 7070
subst 7068 0 1 7069 7071
subst 7067 25 5 3102 7072
= 1 5328
subst 7074 5326 17 5332 7071
subst 7061 5326 5 7073 7075
mp 37 7066 7076
intro 7077
mp 207 7060 7078
mp 6910 3102 7079
intro 7080
gen 7081
mp 122 6904 7082
intro 7083
dne 7084
intro 7085
intro 7086
gen 7087
gen 7088
gen 7089
mp 2741 6881 7090
intro 7091
imp 5825 5818
spec 1584 17 3102
spec 7093 1 7094
+ 2715 761
+ 5328 1620
= 7096 7097
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
all 7102
imp 7103 89
+ 2696 1586
+ 5326 1588
= 7105 7106
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
= 1597 5648
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 7113 7120
+ 2694 2817
+ 2696 2819
= 7122 7123
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
= 6351 6583
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
imp 7130 7137
all 7138
+ 2694 5730
+ 2696 5732
= 7140 7141
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
= 6189 6415
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
imp 7148 7155
all 7156
all 7157
spec 2708 17 3102
spec 7158 1 7159
spec 7139 0 7160
spec 7121 5 7161
+ 142 127
+ 7163 1586
= 7164 1598
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
= 1 5326
add0 5
law 7173
refl 5131
law 7175
subst 7172 5131 5 7174 7176
refl 8
law 7178
spec 6782 8 6793
mp 2723 7180 3102
subst 6781 8 8 7179 7181
subst 7171 5 5131 7177 7182
mp 7104 7162 7183
mp 5517 7095 7184
intro 7185
mp 2724 3102 7186
= 7096 1630
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
+ 7163 1588
= 5529 7195
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 7171 7202
spec 6791 8 6792
spec 7203 5 7204
+ 142 0
+ 7206 1588
= 5529 7207
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
imp 7120 7113
imp 7137 7130
all 7216
imp 7155 7148
all 7218
all 7219
spec 2713 17 3102
spec 7220 1 7221
spec 7217 0 7222
spec 7215 5 7223
spec 5826 1 5827
mp 1154 7225 3102
mp 5517 7224 7226
subst 7214 8 8 7179 7227
subst 7171 5131 5 7174 7228
mp 7194 7205 7229
intro 7230
mp 2725 7187 7231
intro 7232
gen 7233
gen 7234
gen 7235
mp 2731 7092 7236
intro 7237
+ 4544 2817
+ 6905 2819
= 7239 7240
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
+ 142 542
+ 7248 5730
+ 6919 5732
= 7249 7250
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
+ 4544 5200
= 7258 7240
imp 7259 89
all 7260
imp 7261 89
spec 7255 5 3102
spec 7260 1 3102
= 7258 1
+ 17 1587
+ 394 5200
+ 127 7267
= 7268 1
+ 17 1589
+ 127 6351
= 7271 1
* 1 394
+ 7273 2696
+ 6905 2817
= 1 7275
= 7275 1
+ 2696 7273
+ 6905 2439
= 7279 1
+ 7273 127
+ 17 7281
+ 2439 1
+ 127 7283
+ 2439 128
= 7284 7285
+ 142 8
+ 5 143
= 7287 7288
all 7289
spec 34 17 3102
spec 7290 7273 7291
spec 7286 127 7292
+ 127 7273
+ 17 7294
+ 142 2439
+ 127 7296
= 7297 128
spec 4538 7273 4539
refl 7295
law 7300
subst 7298 7294 7281 7299 7301
+ 127 143
= 6906 7303
+ 3827 1
= 7305 7287
all 7306
spec 23 17 3102
spec 7307 127 7308
spec 7304 7273 7309
subst 7280 7295 7282 7302 7310
subst 7280 7282 7274 7293 7311
= 7275 6906
* 1 542
= 2819 7314
spec 66 394 3102
spec 7315 1 7316
refl 2697
law 7318
subst 7313 1588 7273 7317 7319
subst 7277 7278 7274 7312 7320
subst 7276 2697 7274 7321 7319
= 7271 128
= 6351 1
= 6351 143
refl 1589
law 7326
subst 7325 1588 7273 7317 7327
subst 7324 7294 7281 7299 7328
refl 7270
law 7330
subst 7323 1589 7281 7329 7331
subst 7272 7282 7274 7293 7332
subst 7272 7274 2697 7322 7333
= 7268 128
refl 7266
law 7336
subst 7335 1587 1589 3102 7337
subst 7269 7270 2697 7334 7338
* 5 394
+ 7340 2694
= 1 7268
+ 7340 142
+ 17 7343
* 17 542
+ 7345 1
+ 127 7346
+ 7345 128
= 7347 7348
spec 7290 7340 7291
spec 7349 142 7350
= 7267 1
+ 142 7340
+ 1 394
= 3114 7354
spec 15 142 3102
spec 7355 7340 7356
= 7267 3114
spec 7315 5 7316
refl 1587
law 7360
subst 7358 1586 7340 7359 7361
subst 7352 7353 7343 7357 7362
subst 7335 1587 7343 7363 7337
subst 7269 7344 7341 7351 7364
subst 7342 7266 7341 7365 7337
+ 2694 7340
+ 4544 7345
= 7368 1
+ 17 7353
+ 394 7345
+ 127 7371
= 7372 128
refl 7370
law 7374
subst 7373 7353 7343 7357 7375
+ 4544 1
+ 127 3114
= 7377 7378
spec 7307 142 7308
spec 7379 7340 7380
subst 7369 7370 7344 7376 7381
subst 7369 7344 7341 7351 7382
= 7258 7377
refl 2695
law 7385
subst 7384 1586 7340 7359 7386
subst 7265 7367 7341 7383 7387
subst 7265 7341 7266 7366 7388
subst 7265 7266 2697 7339 7389
mp 2698 7264 7390
intro 7391
mp 7262 7263 7392
intro 7393
mp 7257 3102 7394
intro 7395
gen 7396
mp 1592 3102 7397
intro 7398
dne 7399
mp 7247 3102 7400
intro 7401
gen 7402
mp 1595 3102 7403
intro 7404
dne 7405
intro 7406
gen 7407
gen 7408
gen 7409
gen 7410
mp 2714 7238 7411
intro 7412
= 7267 2820
imp 7414 89
all 7415
imp 7416 89
spec 6364 5 3102
spec 7415 1 3102
= 7266 7270
+ 1 7267
+ 1 6351
= 7421 7422
= 7267 6351
imp 7423 7424
* 549 127
+ 542 7426
+ 1 7427
= 7428 13
= 7427 5
imp 7429 7430
all 7431
spec 46 1587 3102
spec 7432 1589 7433
spec 7425 17 7434
= 1 7271
subst 7436 7270 7274 7333 7331
subst 7277 7274 7270 7437 7321
subst 7265 2697 7270 7438 3102
= 1 7258
subst 7440 2695 7341 7388 7386
subst 7269 7341 2695 7441 7365
subst 7269 2695 7270 7439 7442
mp 7420 7435 7443
mp 1590 7419 7444
intro 7445
mp 7417 7418 7446
intro 7447
mp 6366 3102 7448
intro 7449
gen 7450
mp 2700 3102 7451
intro 7452
dne 7453
mp 2827 3102 7454
intro 7455
gen 7456
mp 2703 3102 7457
intro 7458
dne 7459
intro 7460
gen 7461
gen 7462
gen 7463
gen 7464
mp 2709 7413 7465
intro 7466
mp 1969 3102 3102
mp 1987 3102 3102
mp 2394 3102 3102
mp 2397 3102 3102
mp 2414 3102 3102
mp 2425 3102 3102
mp 2429 3102 3102
mp 2434 3102 3102
mp 2438 3102 3102
mp 2610 3102 3102
mp 2623 3102 3102
mp 2660 7478 3102
intro 7479
mp 2663 7477 7480
intro 7481
mp 2666 7476 7482
intro 7483
mp 2669 7475 7484
intro 7485
mp 2672 7474 7486
intro 7487
mp 2675 7473 7488
intro 7489
mp 2678 7472 7490
intro 7491
mp 2681 7471 7492
intro 7493
mp 2684 7470 7494
intro 7495
mp 2687 7469 7496
intro 7497
mp 2690 7468 7498
intro 7499
mp 2693 7467 7500
intro 7501
= 7 2954
imp 7503 89
all 7504
imp 7505 89
+ 2959 5
= 720 7507
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
imp 7506 7512
imp 7513 89
imp 7514 2409
imp 3113 7515
= 25 394
imp 7517 89
all 7518
imp 7519 89
imp 298 760
imp 1211 7521
all 7522
imp 7523 89
imp 207 7524
imp 7525 89
imp 2056 7526
imp 7520 7527
all 7528
* 2010 720
s 7530
= 7 7531
imp 7532 89
all 7533
imp 7534 89
* 1 7531
+ 7536 5
= 896 7537
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 7535 7542
imp 7543 89
imp 7544 7526
imp 541 7545
all 7546
imp 7529 7547
all 7548
imp 3319 2409
imp 5257 7550
all 7551
ind 7529
= 846 2927
imp 7554 89
all 7555
imp 7556 89
+ 2932 51
= 720 7558
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
imp 7557 7563
imp 7564 89
spec 3365 51 3419
mp 3319 7566 3102
mp 7565 7567 3102
subst 1205 1 51 7568 3424
imp 1471 786
imp 1211 7570
all 7571
= 51 0
imp 7573 89
= 0 51
= 246 51
imp 7576 89
all 7577
imp 7578 89
spec 4867 51 4868
spec 250 0 3102
mp 7579 7580 7581
refl 51
law 7583
subst 1203 51 0 3102 7584
mp 7575 7582 7585
intro 7586
mp 7574 3102 7587
= 51 1
imp 7589 89
imp 1120 7590
spec 204 51 3102
spec 7591 1 7592
mp 1120 3102 3102
intro 7594
intro 7595
mp 1210 3102 7596
intro 7597
dne 7598
mp 1120 7593 7599
subst 1205 1 51 3102 3424
mp 7589 7600 7601
intro 7602
spec 1472 1 3102
mp 1471 7604 3102
mp 1203 7603 7605
intro 7606
dne 7607
intro 7608
intro 7609
gen 7610
mp 7572 7588 7611
intro 7612
subst 7526 51 1 7569 7613
intro 7614
intro 7615
gen 7616
mp 7552 7553 7617
= 7 898
imp 7619 89
all 7620
imp 7621 89
+ 904 5
= 903 7623
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
imp 7622 7628
imp 7629 89
imp 7630 89
all 7631
* 183 903
s 7633
= 7 7634
imp 7635 89
all 7636
imp 7637 89
* 1 7634
+ 7639 5
= 949 7640
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
imp 7638 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
= 956 348
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
imp 337 7655
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
all 7660
spec 365 720 3102
spec 7661 549 7662
spec 7650 5 7663
imp 446 4455
imp 1211 7665
all 7666
imp 7667 89
imp 1340 7668
imp 7669 89
* 591 720
s 7671
= 7 7672
imp 7673 89
all 7674
imp 7675 89
* 1 7672
+ 7677 5
= 896 7678
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
imp 7676 7683
imp 7684 89
imp 7685 89
all 7686
* 183 896
s 7688
= 7 7689
imp 7690 89
all 7691
imp 7692 89
* 1 7689
+ 7694 5
= 903 7695
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
imp 7693 7700
imp 7701 89
imp 7702 89
all 7703
imp 7704 89
= 949 348
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
imp 337 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
all 7715
spec 365 549 3102
spec 7716 542 7717
spec 7705 17 7718
imp 527 5199
imp 1211 7720
all 7721
imp 7722 89
imp 1760 7723
imp 7724 89
imp 298 6006
imp 1211 7726
all 7727
imp 7728 89
imp 207 7729
imp 7730 89
* 2108 903
s 7732
= 695 7733
imp 7734 89
all 7735
imp 7736 89
* 1 7733
+ 7738 127
= 949 7739
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
imp 7737 7744
imp 7745 89
= 2624 7733
imp 7747 89
all 7748
imp 7749 89
+ 7738 69
= 949 7751
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
imp 7750 7756
imp 7757 89
s 378
+ 7759 1
= 7760 951
imp 7761 89
all 7762
imp 7763 89
+ 957 378
= 956 7765
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
imp 7764 7770
imp 7771 89
= 7 951
imp 7773 89
all 7774
imp 7775 89
+ 957 5
= 956 7777
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
imp 7776 7782
imp 7783 89
= 69 1
imp 7784 7785
imp 7772 7786
* 3796 956
s 7788
= 184 7789
imp 7790 89
all 7791
imp 7792 89
* 1 7789
+ 7794 17
= 2994 7795
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
imp 7793 7800
imp 7801 89
= 7 7789
imp 7803 89
all 7804
imp 7805 89
+ 7794 5
= 2994 7807
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
imp 7806 7812
imp 7813 89
imp 7814 119
imp 7802 7815
all 7816
* 313 2994
s 7818
= 184 7819
imp 7820 89
all 7821
imp 7822 89
* 1 7819
+ 7824 17
= 3528 7825
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
imp 7823 7830
imp 7831 89
= 7 7819
imp 7833 89
all 7834
imp 7835 89
+ 7824 5
= 3528 7837
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
imp 7836 7842
imp 7843 89
imp 7844 119
imp 7832 7845
all 7846
all 7847
= 3864 492
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
imp 490 7853
imp 7854 89
= 3864 647
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
imp 646 7860
imp 7861 89
imp 7862 119
imp 7855 7863
all 7864
all 7865
all 7866
spec 660 903 3102
spec 7867 896 7868
spec 7848 313 7869
spec 7817 59 7870
spec 7787 17 7871
* 591 903
s 7873
= 184 7874
imp 7875 89
all 7876
imp 7877 89
* 1 7874
+ 7879 17
= 949 7880
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
imp 7878 7885
imp 7886 89
= 592 549
imp 7888 89
all 7889
imp 7890 89
= 2983 720
imp 7892 89
all 7893
imp 7894 89
* 593 949
s 7896
= 695 7897
imp 7898 89
all 7899
imp 7900 89
* 1 7897
+ 7902 127
= 956 7903
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
imp 7901 7908
imp 7909 89
* 593 896
s 7911
= 7 7912
imp 7913 89
all 7914
imp 7915 89
* 1 7912
+ 7917 5
= 903 7918
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
imp 7916 7923
imp 7924 89
s 163
+ 7926 1
= 7927 951
imp 7928 89
all 7929
imp 7930 89
+ 957 163
= 956 7932
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
imp 7931 7937
imp 7938 89
imp 7925 7939
imp 7910 7940
imp 7895 7941
= 3705 896
imp 7943 89
all 7944
imp 7945 89
* 2097 956
s 7947
= 184 7948
imp 7949 89
all 7950
imp 7951 89
* 1 7948
+ 7953 17
= 2994 7954
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
imp 7952 7959
imp 7960 89
* 2097 903
s 7962
= 7 7963
imp 7964 89
all 7965
imp 7966 89
* 1 7963
+ 7968 5
= 949 7969
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
imp 7967 7974
imp 7975 89
= 2624 7789
imp 7977 89
all 7978
imp 7979 89
+ 7794 69
= 2994 7981
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
imp 7980 7986
imp 7987 89
imp 7976 7988
imp 7961 7989
imp 7946 7990
all 7991
= 695 903
imp 7993 89
all 7994
imp 7995 89
* 313 949
s 7997
= 7 7998
imp 7999 89
all 8000
imp 8001 89
* 1 7998
+ 8003 5
= 956 8004
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
imp 8002 8009
imp 8010 89
* 1072 2994
s 8012
= 2624 8013
imp 8014 89
all 8015
imp 8016 89
* 1 8013
+ 8018 69
= 3528 8019
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
imp 8017 8024
imp 8025 89
imp 8011 8026
imp 7832 8027
imp 7996 8028
all 8029
all 8030
spec 8031 127 3102
spec 7992 5 8032
spec 7942 1 8033
mp 7891 8034 3102
mp 7887 8035 3102
mp 7685 8036 3102
mp 7758 7872 8037
mp 7746 8038 3102
imp 298 5199
imp 1211 8040
all 8041
imp 8042 89
imp 207 8043
imp 8044 89
imp 446 5199
imp 1211 8046
all 8047
imp 8048 89
imp 1340 8049
imp 8050 89
imp 527 6006
imp 1211 8052
all 8053
imp 8054 89
imp 1760 8055
imp 8056 89
= 70 0
imp 8058 89
= 59 161
imp 8060 89
all 8061
imp 8062 89
imp 8063 6006
imp 1211 8064
all 8065
imp 8066 89
imp 8059 8067
imp 8068 89
imp 7731 8069
imp 8057 8070
imp 446 6032
imp 1211 8072
all 8073
imp 8074 89
imp 1340 8075
imp 8076 89
imp 298 6032
imp 1211 8078
all 8079
imp 8080 89
imp 207 8081
imp 8082 89
imp 1836 6032
imp 1211 8084
all 8085
imp 8086 89
imp 100 8087
imp 8088 89
imp 8083 8089
imp 8077 8090
all 8091
spec 2424 394 3102
spec 8092 5 8093
spec 8071 1 8094
= 143 549
imp 8096 89
all 8097
imp 8098 89
= 3114 720
imp 8100 89
all 8101
imp 8102 89
= 7 7897
imp 8104 89
all 8105
imp 8106 89
+ 7902 5
= 956 8108
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
imp 8107 8113
imp 8114 89
imp 8115 7731
imp 8103 8116
spec 8117 5 3102
= 143 591
imp 8119 89
all 8120
imp 8121 89
= 3114 593
imp 8123 89
all 8124
imp 8125 89
imp 3580 4346
imp 8126 8127
= 3160 17
imp 8129 89
all 8130
imp 8131 89
= 3160 5
imp 8133 89
all 8134
imp 8135 89
imp 123 8136
imp 8132 8137
all 8138
spec 140 127 3102
spec 8139 313 8140
spec 8128 542 8141
spec 117 127 3102
mp 8122 8142 8143
mp 7891 8144 3102
mp 8099 8118 8145
mp 7887 8146 3102
mp 8051 8095 8147
imp 5199 7731
imp 259 8149
spec 2428 394 3102
spec 8150 1 8151
imp 4455 89
imp 259 8153
imp 5199 89
imp 259 8155
imp 8156 89
imp 7925 8157
imp 7895 8158
= 184 896
imp 8160 89
all 8161
imp 8162 89
imp 6006 89
imp 259 8164
imp 8165 89
imp 7647 8166
imp 8163 8167
all 8168
spec 8169 127 3102
spec 8159 1 8170
mp 7891 8171 3102
mp 7685 8172 3102
mp 259 3102 3102
intro 8174
intro 8175
mp 8154 8173 8176
intro 8177
dne 8178
mp 259 8152 8179
mp 4455 3102 3102
intro 8181
intro 8182
mp 8154 8173 8183
intro 8184
dne 8185
mp 4455 8180 8186
mp 8045 8148 8187
subst 7731 59 17 8039 8188
mp 7725 3102 8189
intro 8190
gen 8191
mp 7687 7719 8192
intro 8193
dne 8194
mp 7670 3102 8195
intro 8196
gen 8197
mp 7632 7664 8198
intro 8199
dne 8200
intro 8201
intro 8202
gen 8203
intro 8204
gen 8205
mp 7549 7618 8206
spec 7529 17 8207
spec 7516 1 8208
mp 6954 8209 6985
mp 1068 8210 3102
intro 8211
intro 8212
intro 8213
intro 8214
gen 8215
gen 8216
gen 8217
gen 8218
gen 8219
gen 8220
gen 8221
mp 2660 7502 8222
intro 8223
imp 527 1811
all 8225
imp 1154 89
imp 8226 8227
imp 8227 8226
imp 8229 89
imp 8228 8230
imp 8231 89
imp 1867 8232
spec 2618 5 3102
spec 8233 1 8234
mp 1405 8235 3102
mp 2613 3102 3102
intro 8237
intro 8238
mp 2615 8236 8239
intro 8240
dne 8241
= 25 17
imp 8243 89
all 8244
imp 8245 89
imp 136 6741
imp 3561 8247
spec 6750 5 6751
spec 8248 5 8249
mp 1972 3102 3102
intro 8251
intro 8252
mp 1974 3102 8253
intro 8254
dne 8255
spec 1971 5 8256
mp 1405 8257 3102
mp 944 8258 3102
mp 6830 8250 8259
spec 107 5 3102
mp 8246 8260 8261
mp 6830 6831 8262
intro 8263
mp 2611 8242 8264
intro 8265
intro 8266
gen 8267
gen 8268
mp 2623 8224 8269
intro 8270
= 51 5
spec 7591 5 7592
mp 1221 3102 3102
intro 8274
intro 8275
mp 1404 3102 8276
intro 8277
dne 8278
mp 1221 8273 8279
subst 1399 5 51 3102 5178
mp 8272 8280 8281
intro 8282
spec 1812 5 3102
spec 92 5 3102
mp 1427 8284 8285
mp 944 8286 3102
mp 1201 8283 8287
intro 8288
intro 8289
mp 2612 3102 8290
mp 1864 3102 3102
intro 8292
intro 8293
mp 1866 3102 8294
intro 8295
dne 8296
spec 1863 1 8297
mp 446 8298 3102
mp 1204 8299 3102
subst 446 1 17 8300 3102
mp 272 3102 8301
intro 8302
dne 8303
intro 8304
intro 8305
gen 8306
intro 8307
mp 2613 8291 8308
intro 8309
intro 8310
gen 8311
gen 8312
mp 2619 8271 8313
intro 8314
= 0 2591
* 5 127
= 246 8317
imp 8318 89
all 8319
imp 8320 89
spec 4867 2591 4868
spec 266 1 3102
spec 265 17 8323
* 5 896
s 8325
+ 8326 1
= 8327 2012
imp 8328 89
all 8329
imp 8330 89
+ 2017 8325
= 142 8332
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
imp 8331 8337
imp 8338 89
imp 355 8339
imp 2214 8340
all 8341
all 8342
imp 8343 2233
imp 8344 89
imp 8345 89
imp 2002 8346
imp 8347 89
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
all 8352
imp 8353 89
imp 8354 259
* 5 903
s 8356
+ 8357 1
= 8358 2012
imp 8359 89
all 8360
imp 8361 89
+ 2017 8356
= 142 8363
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
imp 8362 8368
imp 8369 89
imp 355 8370
imp 713 8371
all 8372
all 8373
imp 8374 2085
imp 8375 89
imp 8376 89
imp 2002 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
imp 8385 259
all 8386
spec 2561 127 3102
mp 389 8388 5264
spec 8387 5 8389
spec 8355 1 8390
mp 2576 8391 3102
mp 259 8324 8392
mp 1760 3102 3102
intro 8394
intro 8395
mp 2589 3102 8396
intro 8397
dne 8398
mp 780 8399 4818
intro 8400
mp 4808 4815 8401
mp 523 8393 8402
mp 8321 8322 8403
= 1 8317
refl 2591
law 8406
subst 8405 2591 0 3102 8407
mp 8316 8404 8408
intro 8409
mp 2593 3102 8410
imp 8136 201
imp 713 8412
spec 6806 142 6807
spec 8413 591 8414
imp 398 4455
imp 1211 8416
all 8417
imp 8418 89
imp 2584 8419
mp 8418 3102 3102
intro 8421
intro 8422
mp 8420 3102 8423
intro 8424
dne 8425
spec 8417 1 8426
mp 1211 8427 3102
imp 1126 527
imp 1795 8429
imp 8429 1795
imp 8431 89
imp 8430 8432
= 70 163
imp 8434 89
all 8435
imp 8436 89
imp 2876 89
imp 8438 944
imp 8437 8439
imp 8439 8437
imp 8441 89
imp 8440 8442
imp 8443 89
imp 1405 8444
spec 1877 1 3102
spec 1876 5 8446
spec 8445 127 8447
mp 1211 8448 3102
mp 8430 3102 3102
intro 8450
intro 8451
mp 8433 8449 8452
intro 8453
dne 8454
mp 1795 8455 3102
mp 1126 8456 3102
mp 527 8428 8457
mp 760 8415 8458
spec 117 142 3102
mp 8126 8459 8460
mp 2597 3102 8461
intro 8462
= 2983 593
imp 8464 89
all 8465
imp 8466 89
= 3705 5
imp 8468 89
all 8469
imp 8470 89
imp 8471 201
imp 2101 8472
spec 6806 591 6807
spec 8473 591 8474
= 8 394
imp 8476 89
all 8477
imp 8478 89
spec 190 1 3102
spec 189 142 8480
spec 1347 1 3102
spec 1346 142 8482
imp 8343 2275
imp 8484 89
imp 8485 89
imp 2002 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 2338 8371
all 8495
all 8496
= 695 2343
imp 8498 89
all 8499
imp 8500 89
+ 2348 127
= 17 8502
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
imp 8501 8507
imp 8508 89
imp 8509 89
imp 8497 8510
imp 8511 89
imp 8512 89
imp 2002 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
= 70 542
imp 8522 89
all 8523
imp 8524 89
imp 944 8525
imp 8521 8526
* 5 949
s 8528
+ 8529 1
= 8530 2012
imp 8531 89
all 8532
imp 8533 89
+ 2017 8528
= 142 8535
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
imp 8534 8540
imp 8541 89
imp 355 8542
imp 713 8543
all 8544
all 8545
imp 8546 2085
imp 8547 89
imp 8548 89
imp 2002 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
= 268 549
imp 8558 89
all 8559
imp 8560 89
imp 1154 8561
imp 8557 8562
all 8563
* 5 956
s 8565
+ 8566 1
= 8567 2012
imp 8568 89
all 8569
imp 8570 89
+ 2017 8565
= 142 8572
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
imp 8571 8577
imp 8578 89
imp 355 8579
imp 713 8580
all 8581
all 8582
imp 8583 2085
imp 8584 89
imp 8585 89
imp 2002 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
= 268 720
imp 8595 89
all 8596
imp 8597 89
imp 1154 8598
imp 8594 8599
all 8600
all 8601
imp 1211 8602
spec 2582 142 3102
spec 8603 1 8604
mp 1211 8605 3102
spec 8564 17 8606
spec 8527 5 8607
mp 8494 8608 3102
mp 298 8609 3102
mp 398 8483 8610
mp 6179 8611 3102
mp 8479 8481 8612
mp 2597 8475 8613
spec 107 591 3102
mp 8467 8614 8615
mp 2597 3102 8616
intro 8617
mp 1126 8463 8618
intro 8619
dne 8620
intro 8621
intro 8622
gen 8623
mp 2600 8411 8624
intro 8625
intro 8626
intro 8627
intro 8628
gen 8629
gen 8630
gen 8631
gen 8632
mp 2610 8315 8633
intro 8634
imp 2101 2517
all 8636
all 8637
imp 8638 2199
imp 8639 89
imp 8640 89
imp 2002 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 8649 2577
all 8650
imp 2579 8651
all 8652
imp 2006 2487
all 8654
all 8655
imp 8656 2173
imp 8657 89
imp 8658 89
imp 2002 8659
imp 8660 89
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 944 2876
imp 8667 8668
all 8669
ind 2579
= 70 51
imp 8672 89
all 8673
imp 8674 89
spec 1472 5 3102
imp 2006 2517
all 8677
all 8678
imp 8679 2173
imp 8680 89
imp 8681 89
imp 2002 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 8690 1203
spec 2470 17 3102
spec 8691 1 8692
mp 8667 8693 3102
subst 1154 1 51 8694 3102
mp 8675 8676 8695
mp 1201 8283 8696
intro 8697
dne 8698
intro 8699
intro 8700
gen 8701
mp 8670 8671 8702
= 5 5084
imp 8704 89
imp 8354 8705
imp 8706 89
imp 8707 89
all 8708
= 184 3852
imp 8710 89
all 8711
imp 8712 89
imp 8713 8340
all 8714
all 8715
* 948 5
s 8717
= 695 8718
imp 8719 89
all 8720
imp 8721 89
* 1 8718
+ 8723 127
= 17 8724
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
imp 8722 8729
imp 8730 89
imp 8731 89
imp 8716 8732
imp 8733 89
imp 8734 89
imp 2002 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
= 5 7273
imp 8744 89
imp 8521 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
imp 8743 8750
imp 2101 8371
all 8752
all 8753
imp 8754 2199
imp 8755 89
imp 8756 89
imp 2002 8757
imp 8758 89
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 2214 8543
all 8766
all 8767
imp 8768 2233
imp 8769 89
imp 8770 89
imp 2002 8771
imp 8772 89
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
= 5 7314
imp 8780 89
imp 8779 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 8765 8786
all 8787
spec 2542 127 3102
spec 8788 5 8789
spec 8751 1 8790
mp 8649 8791 3102
= 1620 394
imp 8793 89
all 8794
imp 8795 89
imp 5818 89
= 1620 7340
imp 8798 89
all 8799
imp 8800 89
imp 8797 8796
imp 8801 8802
imp 8802 8801
imp 8804 89
imp 8803 8805
= 846 142
imp 8807 89
all 8808
imp 8809 89
imp 1204 5551
imp 398 8811
all 8812
imp 8813 89
imp 8810 8814
imp 8815 89
= 846 394
imp 8817 89
all 8818
imp 8819 89
imp 1204 4277
imp 1777 8821
all 8822
imp 8823 89
imp 8820 8824
imp 8825 89
= 1588 69
imp 8827 89
all 8828
imp 8829 89
= 1588 17
imp 8831 89
all 8832
imp 8833 89
imp 8834 89
imp 8835 6990
imp 8830 8836
imp 8836 8830
imp 8838 89
imp 8837 8839
imp 8840 89
imp 8826 8841
= 846 542
imp 8843 89
all 8844
imp 8845 89
= 59 549
imp 8847 89
all 8848
imp 8849 89
imp 1204 4267
imp 8850 8851
all 8852
imp 8853 89
imp 8846 8854
imp 8855 89
= 2819 69
imp 8857 89
all 8858
imp 8859 89
= 2819 17
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
imp 8865 7031
imp 8860 8866
imp 8866 8860
imp 8868 89
imp 8867 8869
imp 8870 89
imp 8856 8871
all 8872
spec 1877 127 3102
spec 8873 1 8874
spec 8842 142 8875
mp 8816 8876 3102
mp 8803 3102 3102
intro 8878
intro 8879
mp 8806 8877 8880
intro 8881
dne 8882
subst 6990 5 5084 3102 3102
mp 8801 8883 8884
mp 8797 8885 3102
mp 8796 3102 8886
intro 8887
= 1588 542
imp 8889 89
all 8890
imp 8891 89
imp 6990 8892
imp 8521 8893
spec 8894 1 3102
mp 8354 8895 3102
mp 5818 8896 3102
mp 8796 3102 8897
intro 8898
mp 8797 8888 8899
intro 8900
dne 8901
intro 8902
mp 8704 3102 3102
intro 8904
intro 8905
mp 8706 3102 8906
intro 8907
dne 8908
mp 8704 8903 8909
intro 8910
mp 8354 3102 3102
intro 8912
intro 8913
mp 8706 3102 8914
intro 8915
dne 8916
mp 8354 8911 8917
intro 8918
mp 8707 8919 3102
mp 8796 3102 8920
intro 8921
gen 8922
mp 8709 8792 8923
intro 8924
dne 8925
intro 8926
intro 8927
gen 8928
intro 8929
gen 8930
mp 8653 8703 8931
intro 8932
gen 8933
gen 8934
mp 2583 8635 8935
intro 8936
imp 2501 259
all 8938
imp 2559 8939
all 8940
imp 2468 259
all 8942
ind 2559
imp 8667 1203
spec 2470 5 3102
spec 8945 1 8946
mp 2468 8947 3102
subst 1205 1 51 8948 3424
spec 107 51 3102
subst 259 51 1 8949 8950
intro 8951
gen 8952
mp 8943 8944 8953
imp 8713 2517
all 8955
all 8956
imp 8957 8732
imp 8958 89
imp 8959 89
imp 2002 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 2338 8340
all 8969
all 8970
imp 8971 8510
imp 8972 89
imp 8973 89
imp 2002 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
imp 8982 8705
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
imp 8968 8987
imp 2101 8340
all 8989
all 8990
imp 8991 2199
imp 8992 89
imp 8993 89
imp 2002 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
imp 2214 8371
all 9003
all 9004
imp 9005 2233
imp 9006 89
imp 9007 89
imp 2002 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
imp 9016 8745
imp 9017 89
imp 9018 89
all 9019
imp 9020 89
imp 9002 9021
all 9022
spec 2542 17 3102
spec 9023 5 9024
spec 8988 1 9025
mp 2501 9026 3102
mp 2533 3102 3102
intro 9028
intro 9029
mp 2535 3102 9030
intro 9031
dne 9032
subst 1399 5 2532 9033 5178
spec 265 127 8323
imp 8982 259
spec 9036 1 3102
mp 2531 3102 3102
intro 9038
intro 9039
mp 2535 3102 9040
intro 9041
dne 9042
mp 2531 9037 9043
mp 259 9035 9044
mp 389 9045 3102
subst 259 2532 5 9034 9046
mp 255 3102 9047
intro 9048
gen 9049
mp 2538 9027 9050
intro 9051
dne 9052
intro 9053
gen 9054
intro 9055
gen 9056
mp 8941 8954 9057
intro 9058
gen 9059
mp 2562 8937 9060
intro 9061
= 17 5084
imp 9063 89
imp 8982 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
imp 8163 8371
all 9070
all 9071
* 3852 5
s 9073
= 695 9074
imp 9075 89
all 9076
imp 9077 89
* 1 9074
+ 9079 127
= 17 9080
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
imp 9078 9085
imp 9086 89
imp 9087 89
imp 9072 9088
imp 9089 89
imp 9090 89
imp 2002 9091
imp 9092 89
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
= 127 7273
imp 9100 89
imp 9099 9101
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
* 593 17
s 9107
= 7 9108
imp 9109 89
all 9110
imp 9111 89
* 1 9108
+ 9113 5
= 127 9114
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
imp 9112 9119
imp 9120 89
imp 9121 89
all 9122
= 394 348
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
imp 337 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
all 9133
spec 365 5 3102
spec 9134 1 9135
spec 363 127 9136
= 184 903
imp 9138 89
all 9139
imp 9140 89
imp 9141 8543
all 9142
all 9143
* 3943 5
s 9145
= 695 9146
imp 9147 89
all 9148
imp 9149 89
* 1 9146
+ 9151 127
= 17 9152
imp 9153 89
all 9154
imp 9155 89
imp 9156 89
imp 9150 9157
imp 9158 89
imp 9159 89
imp 9144 9160
imp 9161 89
imp 9162 89
imp 2002 9163
imp 9164 89
imp 9165 89
all 9166
imp 9167 89
imp 9168 89
all 9169
imp 9170 89
= 142 7314
imp 9172 89
imp 9171 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
spec 9176 1 3102
= 142 1995
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
imp 1993 9184
imp 9185 89
= 542 348
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
imp 337 9191
imp 9192 89
= 542 8332
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
imp 8331 9198
imp 9199 89
imp 9193 9200
imp 2338 9201
all 9202
all 9203
= 184 2343
imp 9205 89
all 9206
imp 9207 89
+ 2348 17
= 142 9209
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
imp 9208 9214
imp 9215 89
imp 9216 89
imp 9204 9217
imp 9218 89
imp 9219 89
imp 9186 9220
imp 9221 89
imp 9222 89
all 9223
imp 9224 89
spec 9097 17 3102
* 51 17
s 9227
= 846 9228
imp 9229 89
all 9230
imp 9231 89
* 1 9228
+ 9233 51
= 127 9234
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
imp 9232 9239
imp 9240 89
* 2010 142
s 9242
= 2504 9243
imp 9244 89
all 9245
imp 9246 89
* 1 9243
+ 9248 2502
= 394 9249
imp 9250 89
all 9251
imp 9252 89
imp 9253 89
imp 9247 9254
imp 9255 89
imp 2071 9256
imp 2214 9257
all 9258
all 9259
imp 9260 9122
imp 9261 89
imp 9262 89
imp 9241 9263
imp 9264 89
spec 9223 5 3102
mp 9241 3102 3102
= 695 3943
imp 9268 89
all 9269
imp 9270 89
= 7 414
imp 9272 89
all 9273
imp 9274 89
* 1 414
+ 9276 5
= 542 9277
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
imp 9275 9282
imp 9283 89
* 1072 394
s 9285
= 8327 9286
imp 9287 89
all 9288
imp 9289 89
* 1 9286
+ 9291 8325
= 542 9292
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
imp 9290 9297
imp 9298 89
imp 9284 9299
imp 9271 9300
= 184 4037
imp 9302 89
all 9303
imp 9304 89
* 2010 542
s 9306
= 8358 9307
imp 9308 89
all 9309
imp 9310 89
* 1 9307
+ 9312 8356
= 549 9313
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
imp 9311 9318
imp 9319 89
imp 558 9320
imp 9305 9321
all 9322
spec 9323 5 3102
spec 9301 1 9324
imp 4418 6741
imp 5996 9326
spec 6750 542 6751
spec 9327 2097 9328
mp 2214 9329 3102
mp 4406 9330 4435
mp 8713 9325 9331
mp 2071 9332 3102
intro 9333
intro 9334
gen 9335
gen 9336
mp 9260 3102 9337
mp 9121 9338 3102
intro 9339
mp 9262 9267 9340
intro 9341
mp 9265 9266 9342
intro 9343
mp 9225 9226 9344
intro 9345
mp 9099 3102 9346
* 948 17
s 9348
= 2441 9349
imp 9350 89
all 9351
imp 9352 89
* 1 9349
+ 9354 2439
= 127 9355
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
imp 9353 9360
imp 9361 89
= 592 9349
imp 9363 89
all 9364
imp 9365 89
+ 9354 142
= 127 9367
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
imp 9366 9372
imp 9373 89
* 3796 127
s 9375
= 2983 9376
imp 9377 89
all 9378
imp 9379 89
* 1 9376
+ 9381 394
= 142 9382
imp 9383 89
all 9384
imp 9385 89
imp 9386 89
imp 9380 9387
imp 9388 89
= 7 9376
imp 9390 89
all 9391
imp 9392 89
+ 9381 5
= 142 9394
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
imp 9393 9399
imp 9400 89
imp 9401 5965
imp 9389 9402
* 3889 142
s 9404
= 184 9405
imp 9406 89
all 9407
imp 9408 89
* 1 9405
+ 9410 17
= 394 9411
imp 9412 89
all 9413
imp 9414 89
imp 9415 89
imp 9409 9416
imp 9417 89
= 7 9405
imp 9419 89
all 9420
imp 9421 89
+ 9410 5
= 394 9423
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
imp 9422 9428
imp 9429 89
imp 9430 119
imp 9418 9431
all 9432
= 184 414
imp 9434 89
all 9435
imp 9436 89
+ 9276 17
= 542 9438
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
imp 9437 9443
imp 9444 89
imp 9284 119
imp 9445 9446
all 9447
all 9448
= 549 492
imp 9450 89
all 9451
imp 9452 89
imp 9453 89
imp 490 9454
imp 9455 89
= 549 647
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
imp 646 9461
imp 9462 89
imp 9463 119
imp 9456 9464
all 9465
all 9466
all 9467
spec 660 17 3102
spec 9468 5 9469
spec 9449 591 9470
spec 9433 127 9471
spec 9403 7273 9472
mp 9374 9473 3102
= 3705 2097
imp 9475 89
all 9476
imp 9477 89
* 2097 127
s 9479
= 7 9480
imp 9481 89
all 9482
imp 9483 89
* 1 9480
+ 9485 5
= 142 9486
imp 9487 89
all 9488
imp 9489 89
imp 9490 89
imp 9484 9491
imp 9492 89
= 2474 9376
imp 9494 89
all 9495
imp 9496 89
+ 9381 2472
= 142 9498
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
imp 9497 9503
imp 9504 89
imp 9493 9505
imp 9478 9506
imp 8713 9257
all 9508
spec 9509 142 3102
spec 9507 1 9510
mp 8467 9511 8615
mp 9121 9512 3102
mp 9362 9474 9513
mp 9100 9347 9514
intro 9515
mp 9103 9179 9516
intro 9517
mp 9178 3102 9518
intro 9519
gen 9520
mp 9123 9137 9521
intro 9522
dne 9523
intro 9524
mp 2198 3102 3102
intro 9526
intro 9527
mp 2491 3102 9528
intro 9529
dne 9530
mp 2198 9525 9531
intro 9532
mp 2490 3102 3102
intro 9534
intro 9535
mp 2491 3102 9536
intro 9537
dne 9538
mp 2490 9533 9539
intro 9540
mp 2492 3102 3102
intro 9542
intro 9543
mp 2494 3102 9544
intro 9545
dne 9546
mp 2492 9541 9547
intro 9548
mp 2002 3102 3102
intro 9550
intro 9551
mp 2494 3102 9552
intro 9553
dne 9554
mp 2002 9549 9555
intro 9556
mp 2495 9557 3102
mp 9106 3102 9558
intro 9559
gen 9560
mp 2497 3102 9561
intro 9562
dne 9563
mp 9069 3102 9564
intro 9565
gen 9566
mp 2500 3102 9567
intro 9568
dne 9569
intro 9570
gen 9571
gen 9572
gen 9573
mp 2543 9062 9574
intro 9575
= 17 51
= 592 9228
imp 9578 89
all 9579
imp 9580 89
+ 9233 142
= 127 9582
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
imp 9581 9587
imp 9588 89
= 7 9228
imp 9590 89
all 9591
imp 9592 89
+ 9233 5
= 127 9594
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
imp 9593 9599
imp 9600 89
imp 9601 7061
imp 9589 9602
* 51 127
s 9604
= 184 9605
imp 9606 89
all 9607
imp 9608 89
* 1 9605
+ 9610 17
= 142 9611
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
imp 9609 9616
imp 9617 89
= 7 9605
imp 9619 89
all 9620
imp 9621 89
+ 9610 5
= 142 9623
imp 9624 89
all 9625
imp 9626 89
imp 9627 89
imp 9622 9628
imp 9629 89
imp 9630 119
imp 9618 9631
all 9632
= 542 492
imp 9634 89
all 9635
imp 9636 89
imp 9637 89
imp 490 9638
imp 9639 89
= 542 647
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
imp 646 9645
imp 9646 89
imp 9647 119
imp 9640 9648
all 9649
all 9650
all 9651
spec 660 5 3102
spec 9652 1 9653
spec 658 0 9654
spec 9633 17 9655
spec 9603 51 9656
mp 2172 9657 3102
mp 2002 9658 3102
intro 9659
mp 2172 3102 3102
intro 9661
intro 9662
mp 2458 3102 9663
intro 9664
dne 9665
mp 2172 9660 9666
intro 9667
mp 2457 3102 3102
intro 9669
intro 9670
mp 2458 3102 9671
intro 9672
dne 9673
mp 2457 9668 9674
intro 9675
mp 2459 3102 3102
intro 9677
intro 9678
mp 2461 3102 9679
intro 9680
dne 9681
mp 2459 9676 9682
intro 9683
mp 2461 3102 9552
intro 9685
dne 9686
mp 2002 9684 9687
intro 9688
mp 2462 9689 3102
mp 9577 3102 9690
intro 9691
gen 9692
mp 2464 3102 9693
intro 9694
dne 9695
mp 1201 3102 9696
intro 9697
gen 9698
mp 2467 3102 9699
intro 9700
dne 9701
intro 9702
gen 9703
gen 9704
mp 2471 9576 9705
intro 9706
imp 453 2409
imp 259 9708
spec 2428 5 3102
spec 9709 1 9710
spec 4812 1 4813
spec 112 1 3102
mp 112 9712 9713
subst 206 0 1 3102 4817
mp 206 3102 9715
intro 9716
mp 4810 9714 9717
mp 259 9711 9718
mp 409 9719 6869
mp 1975 3102 9720
intro 9721
dne 9722
intro 9723
intro 9724
gen 9725
gen 9726
mp 2438 9707 9727
intro 9728
mp 207 3102 3102
intro 9730
intro 9731
mp 2408 3102 9732
intro 9733
dne 9734
mp 207 3102 9735
imp 4346 201
imp 541 9737
spec 6806 127 6807
spec 9738 17 9739
imp 446 760
imp 1211 9741
all 9742
imp 9743 89
imp 1340 9744
mp 9743 3102 3102
intro 9746
intro 9747
mp 9745 3102 9748
intro 9749
dne 9750
spec 9742 1 9751
mp 1211 9752 3102
mp 298 9753 3102
mp 786 9740 9754
mp 147 9755 3102
intro 9756
intro 9757
gen 9758
mp 1972 9736 9759
intro 9760
intro 9761
intro 9762
gen 9763
gen 9764
gen 9765
mp 2434 9729 9766
intro 9767
spec 4867 1 4868
mp 259 9769 3102
mp 4809 9770 7069
intro 9771
mp 207 3102 9772
= 7 183
imp 9774 89
all 9775
imp 9776 89
imp 6741 201
imp 616 9778
spec 6806 6 6807
spec 9779 17 9780
spec 189 5 8480
spec 1346 5 8482
mp 298 9783 3102
= 0 5
spec 4867 5 4868
mp 255 9786 3102
subst 1399 5 0 3102 5178
mp 9785 9787 9788
intro 9789
mp 1340 9784 9790
mp 219 9782 9791
mp 9777 9781 9792
mp 2064 9793 3102
intro 9794
intro 9795
gen 9796
mp 1972 9773 9797
intro 9798
intro 9799
intro 9800
gen 9801
gen 9802
mp 2429 9768 9803
intro 9804
= 0 59
spec 4867 59 4868
= 246 163
imp 9808 89
all 9809
imp 9810 89
imp 259 9811
imp 523 9812
spec 266 5 3102
spec 9813 1 9814
imp 9785 89
= 2 17
imp 9817 89
all 9818
imp 9819 89
spec 4812 5 4813
spec 112 5 3102
mp 9820 9821 9822
mp 1340 3102 3102
intro 9824
intro 9825
mp 2402 3102 9826
intro 9827
dne 9828
subst 206 0 5 3102 4817
mp 781 9829 9830
intro 9831
mp 9816 9823 9832
mp 255 9815 9833
mp 206 9735 9715
intro 9835
mp 4810 9714 9836
mp 259 9834 9837
mp 263 9807 9838
= 1 69
refl 59
law 9841
subst 9840 59 0 3102 9842
mp 9806 9839 9843
intro 9844
mp 100 3102 9845
imp 1170 298
imp 1836 9847
imp 9847 1836
imp 9849 89
imp 9848 9850
= 70 761
imp 9852 89
all 9853
imp 9854 89
= 70 142
imp 9856 89
all 9857
imp 9858 89
imp 9859 89
imp 9860 944
imp 9855 9861
imp 9861 9855
imp 9863 89
imp 9862 9864
imp 9865 89
imp 1405 9866
spec 1876 17 8446
spec 9867 5 9868
mp 1211 9869 3102
mp 9848 3102 3102
intro 9871
intro 9872
mp 9851 9870 9873
intro 9874
dne 9875
mp 1836 9876 3102
mp 1170 9877 3102
mp 298 9753 9878
mp 786 3102 9879
intro 9880
mp 2587 3102 3102
intro 9882
intro 9883
mp 2589 3102 9884
intro 9885
dne 9886
spec 2586 1 9887
mp 1211 9888 3102
mp 446 9889 3102
mp 786 3102 9890
intro 9891
mp 1170 9881 9892
intro 9893
dne 9894
intro 9895
intro 9896
gen 9897
mp 2417 9846 9898
intro 9899
intro 9900
intro 9901
gen 9902
gen 9903
gen 9904
mp 2425 9805 9905
intro 9906
spec 1343 1 3102
spec 1342 5 9908
mp 298 9909 3102
mp 1340 9910 9829
mp 207 3102 9911
imp 1154 944
imp 2876 9913
spec 1158 1 3102
spec 1157 5 9915
spec 9914 17 9916
mp 298 9917 3102
mp 2876 9918 3102
mp 446 9889 9919
intro 9920
intro 9921
gen 9922
mp 2406 9912 9923
intro 9924
intro 9925
intro 9926
gen 9927
gen 9928
gen 9929
mp 2414 9907 9930
intro 9931
mp 1974 3102 9732
intro 9933
dne 9934
intro 9935
gen 9936
gen 9937
mp 2397 9932 9938
intro 9939
intro 8256
mp 2388 3102 9941
imp 136 1212
imp 9943 89
imp 9944 89
all 9945
spec 2386 5 3102
spec 196 1 3102
spec 6802 1 6808
spec 2399 1 3102
mp 1211 9950 3102
spec 102 1 3102
subst 944 0 5 9788 9952
mp 298 9951 9953
mp 453 9949 9954
mp 136 9955 3102
mp 195 9948 9956
intro 9957
mp 1211 3102 3102
intro 9959
intro 9960
mp 9943 3102 9961
intro 9962
dne 9963
mp 1211 9958 9964
intro 9965
mp 136 3102 3102
intro 9967
intro 9968
mp 9943 3102 9969
intro 9970
dne 9971
mp 136 9966 9972
intro 9973
mp 9944 9974 3102
mp 89 3102 9975
intro 9976
gen 9977
mp 9946 9947 9978
intro 9979
dne 9980
intro 9981
mp 207 3102 9982
mp 1972 9983 3102
intro 9984
intro 9985
mp 2389 9942 9986
intro 9987
gen 9988
gen 9989
mp 2394 9940 9990
intro 9991
spec 2141 1 3102
imp 9946 89
= 59 5321
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
imp 1211 9999
imp 10000 89
imp 10001 89
all 10002
= 5123 51
imp 10004 89
spec 2159 5123 3102
imp 2244 259
spec 2257 5 3102
spec 10007 1 10008
mp 2096 10009 3102
mp 259 9769 10010
mp 4809 10011 7069
intro 10012
+ 0 51
= 5123 10014
= 8 2
imp 10016 781
spec 40 1 3102
spec 39 0 10018
spec 10017 51 10019
= 1 10014
spec 3 51 3102
refl 10014
law 10023
subst 10021 10014 51 10022 10024
subst 5128 51 10014 10025 3102
mp 10015 10020 10026
mp 206 10013 10027
intro 10028
mp 10005 10006 10029
imp 665 1212
imp 10031 89
imp 10032 89
all 10033
imp 10034 89
spec 10033 1 3102
imp 294 89
spec 221 1 3102
spec 220 17 10038
spec 1475 1 3102
mp 1211 10040 3102
= 70 150
imp 10042 89
all 10043
imp 10044 89
imp 10045 944
imp 2876 10046
spec 1567 1 3102
spec 1566 5 10048
spec 10047 51 10049
imp 2341 8510
imp 10051 89
imp 10052 89
imp 2002 10053
imp 10054 89
imp 10055 89
all 10056
imp 10057 89
imp 10058 89
all 10059
imp 10060 89
imp 10061 944
spec 2380 1 3102
spec 2379 17 10063
= 246 845
imp 10065 89
all 10066
imp 10067 89
imp 1120 259
imp 10068 10069
imp 123 259
imp 255 10071
all 10072
spec 140 51 3102
spec 10073 845 10074
spec 10070 1 10075
spec 117 51 3102
mp 10068 10076 10077
mp 1120 10078 7599
mp 259 10064 10079
mp 294 10080 3102
spec 10062 5 10081
mp 2286 10082 3102
mp 298 10050 10083
mp 9998 10084 3102
mp 1471 10041 10085
intro 10086
mp 10037 10039 10087
mp 136 3102 10088
mp 1211 10089 3102
intro 10090
mp 9944 10036 10091
intro 10092
intro 10093
mp 9998 3102 3102
intro 10095
intro 10096
mp 10000 3102 10097
intro 10098
dne 10099
mp 9998 10094 10100
intro 10101
mp 10000 3102 9961
intro 10103
dne 10104
mp 1211 10102 10105
intro 10106
mp 10001 10107 3102
mp 10035 3102 10108
intro 10109
gen 10110
mp 10003 10030 10111
intro 10112
dne 10113
mp 9994 3102 10114
intro 10115
gen 10116
mp 2140 9993 10117
intro 10118
dne 10119
gen 10120
mp 2387 9992 10121
intro 10122
imp 10061 89
all 10124
spec 2141 17 3102
= 1620 17
imp 10127 89
all 10128
imp 10129 89
imp 944 6990
imp 8834 10131
imp 944 7031
imp 8864 10133
all 10134
spec 1158 127 3102
spec 10135 1 10136
spec 10132 5 10137
imp 8163 2026
all 10139
all 10140
imp 10141 9088
imp 10142 89
imp 10143 89
imp 2002 10144
imp 10145 89
imp 10146 89
all 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
imp 10152 6990
imp 2791 10153
spec 2261 127 3102
spec 10154 1 10155
mp 389 10156 3102
mp 10061 10157 3102
mp 5818 10138 10158
= 592 9074
imp 10160 89
all 10161
imp 10162 89
+ 9079 142
= 17 10164
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
imp 10163 10169
imp 10170 89
imp 10171 89
imp 10141 10172
imp 10173 89
imp 10174 89
imp 2002 10175
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
imp 10183 10062
imp 9141 2026
all 10185
all 10186
= 592 9146
imp 10188 89
all 10189
imp 10190 89
+ 9151 142
= 17 10192
imp 10193 89
all 10194
imp 10195 89
imp 10196 89
imp 10191 10197
imp 10198 89
imp 10199 89
imp 10187 10200
imp 10201 89
imp 10202 89
imp 2002 10203
imp 10204 89
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
all 10209
imp 10210 89
imp 10152 944
imp 10211 10212
all 10213
= 184 949
imp 10215 89
all 10216
imp 10217 89
imp 10218 2026
all 10219
all 10220
* 4037 5
s 10222
= 592 10223
imp 10224 89
all 10225
imp 10226 89
* 1 10223
+ 10228 142
= 17 10229
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
imp 10227 10234
imp 10235 89
imp 10236 89
imp 10221 10237
imp 10238 89
imp 10239 89
imp 2002 10240
imp 10241 89
imp 10242 89
all 10243
imp 10244 89
imp 10245 89
all 10246
imp 10247 89
imp 10248 2369
all 10249
all 10250
imp 4346 10251
spec 2374 127 3102
spec 10252 17 10253
mp 147 10254 3102
spec 10214 1 10255
spec 10184 5 10256
mp 10061 10257 3102
mp 2286 10258 3102
mp 298 10159 10259
mp 10130 3102 10260
intro 10261
gen 10262
mp 10125 10126 10263
intro 10264
dne 10265
intro 10266
gen 10267
intro 10268
intro 10269
gen 10270
gen 10271
mp 2381 10123 10272
intro 10273
+ 896 394
= 184 10275
imp 10276 89
all 10277
imp 10278 89
imp 10279 2026
all 10280
all 10281
+ 549 127
s 10283
* 10284 5
s 10285
= 592 10286
imp 10287 89
all 10288
imp 10289 89
* 1 10286
+ 10291 142
= 17 10292
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
imp 10290 10297
imp 10298 89
imp 10299 89
imp 10282 10300
imp 10301 89
imp 10302 89
imp 2002 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
+ 903 542
= 184 10312
imp 10313 89
all 10314
imp 10315 89
imp 10316 2026
all 10317
all 10318
+ 720 142
s 10320
* 10321 5
s 10322
= 695 10323
imp 10324 89
all 10325
imp 10326 89
* 1 10323
+ 10328 127
= 17 10329
imp 10330 89
all 10331
imp 10332 89
imp 10333 89
imp 10327 10334
imp 10335 89
imp 10336 89
imp 10319 10337
imp 10338 89
imp 10339 89
imp 2002 10340
imp 10341 89
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
all 10346
imp 10347 89
imp 10348 5818
+ 949 542
= 184 10350
imp 10351 89
all 10352
imp 10353 89
imp 10354 2026
all 10355
all 10356
+ 896 142
s 10358
* 10359 5
s 10360
= 695 10361
imp 10362 89
all 10363
imp 10364 89
* 1 10361
+ 10366 127
= 17 10367
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
imp 10365 10372
imp 10373 89
imp 10374 89
imp 10357 10375
imp 10376 89
imp 10377 89
imp 2002 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
imp 10386 6990
all 10387
= 2983 9074
imp 10389 89
all 10390
imp 10391 89
+ 9079 394
= 17 10393
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
imp 10392 10398
imp 10399 89
imp 10400 89
imp 10141 10401
imp 10402 89
imp 10403 89
imp 2002 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
all 10410
imp 10411 89
imp 10187 9160
imp 10413 89
imp 10414 89
imp 2002 10415
imp 10416 89
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
all 10421
imp 10422 89
+ 956 542
= 184 10424
imp 10425 89
all 10426
imp 10427 89
imp 10428 2026
all 10429
all 10430
+ 903 142
s 10432
* 10433 5
s 10434
= 695 10435
imp 10436 89
all 10437
imp 10438 89
* 1 10435
+ 10440 127
= 17 10441
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
imp 10439 10446
imp 10447 89
imp 10448 89
imp 10431 10449
imp 10450 89
imp 10451 89
imp 2002 10452
imp 10453 89
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
all 10458
imp 10459 89
imp 10460 1154
all 10461
all 10462
imp 10423 10463
spec 2333 142 3102
spec 10464 17 10465
mp 10412 10466 3102
spec 10388 1 10467
spec 10349 5 10468
imp 541 2026
all 10470
all 10471
* 313 5
s 10473
= 2983 10474
imp 10475 89
all 10476
imp 10477 89
* 1 10474
+ 10479 394
= 17 10480
imp 10481 89
all 10482
imp 10483 89
imp 10484 89
imp 10478 10485
imp 10486 89
imp 10487 89
imp 10472 10488
imp 10489 89
imp 10490 89
imp 2002 10491
imp 10492 89
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
= 1 505
refl 143
law 10501
subst 10500 143 127 3102 10502
subst 10499 127 143 10503 3102
mp 10311 10469 10504
mp 272 3102 10505
intro 10506
gen 10507
mp 146 3102 10508
intro 10509
dne 10510
intro 10511
intro 10512
gen 10513
gen 10514
intro 10515
gen 10516
gen 10517
mp 2375 10274 10518
intro 10519
+ 720 2097
= 184 10521
imp 10522 89
all 10523
imp 10524 89
imp 10525 2026
all 10526
all 10527
+ 542 591
s 10529
* 10530 5
s 10531
= 695 10532
imp 10533 89
all 10534
imp 10535 89
* 1 10532
+ 10537 127
= 17 10538
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
imp 10536 10543
imp 10544 89
imp 10545 89
imp 10528 10546
imp 10547 89
imp 10548 89
imp 2002 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
imp 10557 1154
all 10558
imp 2330 10559
all 10560
+ 549 0
= 184 10562
imp 10563 89
all 10564
imp 10565 89
imp 10566 2026
all 10567
all 10568
+ 394 0
s 10570
* 10571 5
s 10572
= 695 10573
imp 10574 89
all 10575
imp 10576 89
* 1 10573
+ 10578 127
= 17 10579
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
imp 10577 10584
imp 10585 89
imp 10586 89
imp 10569 10587
imp 10588 89
imp 10589 89
imp 2002 10590
imp 10591 89
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
all 10596
imp 10597 89
imp 10598 944
all 10599
ind 2330
imp 768 1154
spec 1809 5 3102
spec 10602 1 10603
= 2983 2343
imp 10605 89
all 10606
imp 10607 89
+ 2348 394
= 17 10609
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
imp 10608 10614
imp 10615 89
imp 10616 89
imp 2341 10617
imp 10618 89
imp 10619 89
imp 2002 10620
imp 10621 89
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
all 10626
imp 10627 89
imp 10061 768
imp 10628 10629
imp 10152 119
imp 10183 10631
all 10632
spec 2290 17 3102
spec 10633 5 10634
spec 10630 1 10635
mp 2286 10636 3102
= 592 10474
imp 10638 89
all 10639
imp 10640 89
+ 10479 142
= 17 10642
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
imp 10641 10647
imp 10648 89
imp 10649 89
imp 10472 10650
imp 10651 89
imp 10652 89
imp 2002 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
imp 10658 89
all 10659
imp 10660 89
subst 10661 5326 17 5332 3102
mp 2244 10637 10662
mp 119 10604 10663
intro 10664
gen 10665
mp 10600 10601 10666
+ 896 549
= 184 10668
imp 10669 89
all 10670
imp 10671 89
imp 10672 2026
all 10673
all 10674
+ 549 394
s 10676
* 10677 5
s 10678
= 695 10679
imp 10680 89
all 10681
imp 10682 89
* 1 10679
+ 10684 127
= 17 10685
imp 10686 89
all 10687
imp 10688 89
imp 10689 89
imp 10683 10690
imp 10691 89
imp 10692 89
imp 10675 10693
imp 10694 89
imp 10695 89
imp 2002 10696
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
* 2914 1
= 5 10705
imp 10706 89
imp 10704 10707
imp 10708 89
imp 10709 89
all 10710
s 2292
= 184 10712
imp 10713 89
all 10714
imp 10715 89
imp 10716 2026
all 10717
all 10718
s 2301
* 10720 5
s 10721
= 695 10722
imp 10723 89
all 10724
imp 10725 89
* 1 10722
+ 10727 127
= 17 10728
imp 10729 89
all 10730
imp 10731 89
imp 10732 89
imp 10726 10733
imp 10734 89
imp 10735 89
imp 10719 10736
imp 10737 89
imp 10738 89
imp 2002 10739
imp 10740 89
imp 10741 89
all 10742
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
s 10668
= 184 10748
imp 10749 89
all 10750
imp 10751 89
imp 10752 2026
all 10753
all 10754
s 10677
* 10756 5
s 10757
= 695 10758
imp 10759 89
all 10760
imp 10761 89
* 1 10758
+ 10763 127
= 17 10764
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
imp 10762 10769
imp 10770 89
imp 10771 89
imp 10755 10772
imp 10773 89
imp 10774 89
imp 2002 10775
imp 10776 89
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
+ 903 720
= 184 10784
imp 10785 89
all 10786
imp 10787 89
imp 10788 2026
all 10789
all 10790
* 10712 5
s 10792
= 695 10793
imp 10794 89
all 10795
imp 10796 89
* 1 10793
+ 10798 127
= 17 10799
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
imp 10797 10804
imp 10805 89
imp 10806 89
imp 10791 10807
imp 10808 89
imp 10809 89
imp 2002 10810
imp 10811 89
imp 10812 89
all 10813
imp 10814 89
imp 10815 89
all 10816
imp 10817 89
* 4456 1
= 5 10819
imp 10820 89
imp 10818 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 10783 10826
spec 2254 150 3102
spec 10827 1 10828
+ 127 6
+ 142 183
= 10831 1
+ 51 2742
= 1 2914
+ 2742 51
+ 2694 51
= 10836 1
+ 5 5284
+ 17 246
+ 51 25
= 10839 10840
+ 127 8
+ 5 128
= 10842 10843
all 10844
spec 34 5 3102
spec 10845 51 10846
spec 10841 127 10847
+ 5 5323
+ 142 51
+ 17 10850
= 10851 25
spec 4538 51 4539
refl 10849
law 10854
subst 10852 5323 5284 10853 10855
+ 17 143
= 6841 10857
= 174 10842
all 10859
spec 23 5 3102
spec 10860 127 10861
spec 10858 51 10862
subst 10837 10849 10838 10856 10863
subst 10837 10838 10833 10848 10864
s 2742
= 1 10836
+ 2742 0
s 10868
+ 2694 0
s 10870
= 10871 208
add0 2742
law 10873
refl 10869
law 10875
subst 10872 10868 2742 10874 10876
addS 2742 0
law 10878
subst 10837 10869 10866 10877 10879
refl 10835
law 10881
subst 10867 10835 10866 10880 10882
= 2914 208
refl 4742
law 10885
subst 10884 150 2742 4540 10886
subst 4747 10866 10835 10883 10887
subst 4747 10835 10833 10865 10888
subst 10834 4742 10833 10889 10886
+ 127 5097
+ 142 5282
= 10892 1
+ 51 150
+ 51 148
= 10895 246
refl 10894
law 10897
subst 10896 150 2742 4540 10898
+ 142 246
+ 51 143
= 10900 10901
+ 394 8
+ 5 3114
= 10903 10904
all 10905
spec 34 127 3102
spec 10906 51 10907
spec 10902 5 10908
subst 10893 10894 10833 10899 10909
= 10831 143
= 183 1
spec 15 5 3102
spec 6755 51 10913
= 1 5321
= 5321 1
= 5327 208
refl 5132
law 10918
subst 10917 5131 5 7174 10919
addS 5 0
law 10921
subst 10916 5132 6 10920 10922
refl 5126
law 10924
subst 10915 5126 6 10923 10925
subst 10912 5126 5097 10914 10926
refl 10830
law 10928
subst 10911 6 5097 10927 10929
subst 10832 10891 10833 10910 10930
subst 10832 10833 4742 10890 10931
subst 10661 10830 4742 10932 3102
mp 10747 10829 10933
subst 1399 5 10705 3102 5178
* 1 2914
* 5 4456
= 10937 1
+ 2591 5084
+ 1 10939
* 4456 5
= 1 10941
= 10941 1
+ 51 2694
* 10944 1
+ 51 4544
* 10946 5
= 10947 1
* 2694 1
+ 55 10949
* 4544 5
+ 1988 10951
= 10952 1
+ 1 10949
+ 5 10951
= 10955 8
= 10951 1
+ 70 1620
+ 163 1586
= 10959 1
+ 2591 1620
+ 8317 1586
+ 8317 1
= 10962 10963
= 1588 7273
spec 66 142 3102
spec 10965 1 10966
refl 10961
law 10968
subst 10964 1620 5084 10967 10969
+ 1 1586
= 10959 10971
= 268 2532
spec 66 17 3102
spec 10973 1 10974
refl 10958
law 10976
subst 10972 70 2591 10975 10977
subst 10960 10961 10939 10970 10978
* 4544 1
+ 268 1588
= 10980 10981
* 3827 1
+ 1620 59
= 10983 10984
all 10985
spec 80 17 3102
spec 10986 142 10987
spec 10982 1 10988
subst 10957 10958 10939 10979 10989
refl 10954
law 10991
subst 10956 10949 10939 10990 10992
+ 1 10951
= 10952 10994
spec 56 1 3102
refl 10950
law 10997
subst 10995 55 1 10996 10998
subst 10953 10954 10940 10993 10999
* 10946 1
+ 55 10980
= 11001 11002
* 5097 1
+ 55 59
= 11004 11005
all 11006
spec 80 51 3102
spec 11007 2694 11008
spec 11003 1 11009
subst 10948 10950 10940 11000 11010
= 10941 64
= 4456 1
+ 4544 51
= 11014 1
+ 51 142
+ 17 11016
+ 127 246
+ 51 128
= 11018 11019
spec 7290 51 7291
spec 11020 142 11021
+ 394 51
+ 127 11023
= 11024 128
spec 7355 51 7356
refl 10851
law 11027
subst 11025 10850 11016 11026 11028
spec 7379 51 7380
subst 11015 10851 11017 11029 11030
subst 11015 11017 10944 11022 11031
s 2694
= 1 11014
+ 4544 0
s 11035
= 11036 208
add0 2694
law 11038
refl 10871
law 11040
subst 11037 10870 2694 11039 11041
addS 2694 0
law 11043
subst 11015 10871 11033 11042 11044
refl 10836
law 11046
subst 11034 10836 11033 11045 11047
= 4456 208
spec 7355 17 7356
refl 2914
law 11051
subst 11049 148 2694 11050 11052
subst 11013 11033 10836 11048 11053
subst 11013 10836 10944 11032 11054
refl 10705
law 11056
subst 11012 2914 10944 11055 11057
subst 10943 10945 10940 11011 11058
subst 10942 10705 10940 11059 11057
* 1 10944
* 5 10946
= 11062 1
* 1 2694
+ 52 11064
* 5 51
* 5 4544
+ 11066 11067
= 11068 1
+ 1 11064
+ 5 11067
= 11071 8
* 5 128
+ 8317 59
= 11073 11074
spec 74 1 3102
spec 73 17 11076
spec 11075 142 11077
refl 11070
law 11079
subst 11072 11064 10939 11078 11080
+ 1 11067
= 11068 11082
spec 53 1 3102
refl 11065
law 11085
subst 11083 52 1 11084 11086
subst 11069 11070 10940 11081 11087
* 5 246
+ 11066 59
= 11089 11090
spec 73 51 11076
spec 11091 2694 11092
subst 11063 11065 10940 11088 11093
= 10937 59
refl 10936
law 11096
subst 11095 2914 10944 11055 11097
subst 10938 11061 10940 11094 11098
subst 10938 10940 10705 11060 11099
imp 8834 8830
imp 8864 8860
all 11102
spec 279 127 3102
spec 11103 1 11104
spec 11101 2914 11105
imp 10818 6990
spec 11107 1 3102
mp 10704 11108 3102
mp 5818 11106 11109
subst 6990 10936 10705 11100 11110
subst 6990 10705 5 10935 11111
intro 11112
mp 10706 3102 3102
intro 11114
intro 11115
mp 10708 3102 11116
intro 11117
dne 11118
mp 10706 11113 11119
intro 11120
mp 10704 3102 3102
intro 11122
intro 11123
mp 10708 3102 11124
intro 11125
dne 11126
mp 10704 11121 11127
intro 11128
mp 10709 11129 3102
mp 10130 3102 11130
intro 11131
gen 11132
mp 10711 10934 11133
intro 11134
dne 11135
intro 11136
gen 11137
intro 11138
gen 11139
mp 10561 10667 11140
intro 11141
gen 11142
gen 11143
mp 2334 10520 11144
intro 11145
imp 8713 2026
all 11147
all 11148
= 592 8718
imp 11150 89
all 11151
imp 11152 89
+ 8723 142
= 17 11154
imp 11155 89
all 11156
imp 11157 89
imp 11158 89
imp 11153 11159
imp 11160 89
imp 11161 89
imp 11149 11162
imp 11163 89
imp 11164 89
imp 2002 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 11149 8732
imp 11174 89
imp 11175 89
imp 2002 11176
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
all 11182
imp 11183 89
imp 11184 119
imp 11173 11185
all 11186
all 11187
imp 2290 11188
all 11189
= 592 1989
imp 11191 89
all 11192
imp 11193 89
+ 1994 142
= 17 11195
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
imp 11194 11200
imp 11201 89
imp 11202 89
imp 2029 11203
imp 11204 89
imp 11205 89
imp 2002 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 2184 119
imp 11214 11215
all 11216
all 11217
ind 2290
spec 2185 1 3102
mp 2184 11220 3102
subst 1205 1 51 11221 3424
spec 2185 5 3102
mp 11214 11223 3102
subst 768 51 1 11222 11224
intro 11225
intro 11226
gen 11227
gen 11228
mp 11218 11219 11229
= 17 318
imp 11231 89
imp 10061 11232
imp 11233 89
imp 11234 89
all 11235
= 184 3943
imp 11237 89
all 11238
imp 11239 89
imp 11240 2026
all 11241
all 11242
* 3796 5
s 11244
= 695 11245
imp 11246 89
all 11247
imp 11248 89
* 1 11245
+ 11250 127
= 17 11251
imp 11252 89
all 11253
imp 11254 89
imp 11255 89
imp 11249 11256
imp 11257 89
imp 11258 89
imp 11243 11259
imp 11260 89
imp 11261 89
imp 2002 11262
imp 11263 89
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
all 11268
imp 11269 89
= 5 601
imp 11271 89
imp 10152 11272
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
imp 11270 11277
spec 2254 17 3102
spec 11278 5 11279
mp 11173 11280 3102
= 17 601
imp 11282 89
imp 10152 11283
imp 11284 89
imp 11285 89
all 11286
= 592 11245
imp 11288 89
all 11289
imp 11290 89
+ 11250 142
= 17 11292
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
imp 11291 11297
imp 11298 89
imp 11299 89
imp 11243 11300
imp 11301 89
imp 11302 89
imp 2002 11303
imp 11304 89
imp 11305 89
all 11306
imp 11307 89
imp 11308 89
all 11309
imp 11310 89
imp 9305 2026
all 11312
all 11313
* 3889 5
s 11315
= 695 11316
imp 11317 89
all 11318
imp 11319 89
* 1 11316
+ 11321 127
= 17 11322
imp 11323 89
all 11324
imp 11325 89
imp 11326 89
imp 11320 11327
imp 11328 89
imp 11329 89
imp 11314 11330
imp 11331 89
imp 11332 89
imp 2002 11333
imp 11334 89
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
all 11339
imp 11340 89
* 593 1
= 5 11342
imp 11343 89
imp 10423 11344
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
imp 11341 11349
spec 2254 127 3102
spec 11350 5 11351
mp 11311 11352 3102
= 9107 1
mp 11282 3102 3102
intro 11355
intro 11356
mp 11284 3102 11357
intro 11358
dne 11359
subst 1501 17 601 11360 5481
= 9107 11342
= 2983 9146
imp 11363 89
all 11364
imp 11365 89
+ 9151 394
= 17 11367
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
imp 11366 11372
imp 11373 89
imp 11374 89
imp 10187 11375
imp 11376 89
imp 11377 89
imp 2002 11378
imp 11379 89
imp 11380 89
all 11381
imp 11382 89
imp 11383 89
all 11384
imp 11385 89
imp 10423 768
imp 11386 11387
= 695 10223
imp 11389 89
all 11390
imp 11391 89
+ 10228 127
= 17 11393
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
imp 11392 11398
imp 11399 89
imp 11400 89
imp 10221 11401
imp 11402 89
imp 11403 89
imp 2002 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
all 11410
imp 11411 89
imp 11412 119
imp 10248 11413
all 11414
spec 11415 5 3102
spec 11388 1 11416
= 127 598
imp 11418 89
imp 10183 11419
mp 10183 3102 3102
intro 11421
intro 11422
mp 11420 3102 11423
intro 11424
dne 11425
mp 10183 11417 11426
mp 10152 3102 3102
intro 11428
intro 11429
mp 11284 3102 11430
intro 11431
dne 11432
mp 10152 11427 11433
refl 598
law 11435
subst 11362 5 1 11434 11436
subst 11354 601 17 11361 11437
mp 11418 3102 3102
intro 11439
intro 11440
mp 11420 3102 11441
intro 11442
dne 11443
subst 5965 598 17 11438 11444
mp 5937 3102 11445
intro 11446
gen 11447
mp 11287 11353 11448
intro 11449
dne 11450
mp 37 3102 11451
intro 11452
gen 11453
mp 11236 11281 11454
intro 11455
dne 11456
intro 11457
intro 11458
gen 11459
gen 11460
intro 11461
gen 11462
mp 11190 11230 11463
mp 2291 11146 11464
intro 11465
= 17 208
imp 11467 89
all 11468
spec 367 5 3102
mp 255 11470 3102
= 17 58
imp 11472 89
imp 2096 11473
imp 11474 89
imp 11475 89
all 11476
= 184 593
imp 11478 89
all 11479
imp 11480 89
imp 11481 2026
all 11482
all 11483
* 1072 5
s 11485
= 592 11486
imp 11487 89
all 11488
imp 11489 89
* 1 11486
+ 11491 142
= 17 11492
imp 11493 89
all 11494
imp 11495 89
imp 11496 89
imp 11490 11497
imp 11498 89
imp 11499 89
imp 11484 11500
imp 11501 89
imp 11502 89
imp 2002 11503
imp 11504 89
imp 11505 89
all 11506
imp 11507 89
imp 11508 89
all 11509
imp 11510 89
spec 2254 1 3102
spec 2253 5 11512
subst 10499 17 208 3102 3102
mp 11511 11513 11514
spec 1643 1 3102
= 761 1
subst 1501 17 58 3102 5481
= 761 64
refl 268
law 11520
subst 11519 127 6 3102 11521
subst 11517 58 17 11518 11522
mp 269 11516 11523
intro 11524
intro 11525
mp 11472 3102 3102
intro 11527
intro 11528
mp 11474 3102 11529
intro 11530
dne 11531
mp 11472 11526 11532
intro 11533
mp 2096 3102 3102
intro 11535
intro 11536
mp 11474 3102 11537
intro 11538
dne 11539
mp 2096 11534 11540
intro 11541
mp 11475 11542 3102
mp 1645 3102 11543
intro 11544
gen 11545
mp 11477 11515 11546
intro 11547
dne 11548
mp 272 3102 11549
intro 11550
gen 11551
mp 11469 11471 11552
intro 11553
dne 11554
intro 11555
intro 11556
gen 11557
gen 11558
mp 2262 11466 11559
intro 11560
imp 2210 259
all 11562
imp 2257 11563
all 11564
imp 2184 259
all 11566
ind 2257
subst 259 51 1 11222 7581
intro 11569
gen 11570
mp 11567 11568 11571
= 5 318
imp 11573 89
imp 10061 11574
imp 11575 89
imp 11576 89
all 11577
imp 11578 89
imp 11184 11579
spec 2254 5 3102
spec 11580 1 11581
mp 2210 11582 3102
subst 1399 5 2245 3102 5178
= 246 313
imp 11585 89
all 11586
imp 11587 89
= 246 598
imp 11589 89
all 11590
imp 11591 89
imp 259 11592
imp 5451 11593
spec 266 183 3102
spec 11594 1 11595
spec 250 17 3102
mp 11588 11596 11597
imp 10061 259
spec 11599 1 3102
mp 2244 11600 3102
mp 259 11598 11601
subst 259 2245 5 11584 11602
intro 11603
mp 2246 3102 3102
intro 11605
intro 11606
mp 2248 3102 11607
intro 11608
dne 11609
mp 2246 11604 11610
intro 11611
mp 2244 3102 3102
intro 11613
intro 11614
mp 2248 3102 11615
intro 11616
dne 11617
mp 2244 11612 11618
intro 11619
mp 2249 11620 3102
mp 255 3102 11621
intro 11622
gen 11623
mp 2251 11583 11624
intro 11625
dne 11626
intro 11627
gen 11628
intro 11629
gen 11630
mp 11565 11572 11631
mp 2258 11561 11632
intro 11633
imp 11236 89
= 127 601
imp 11636 89
imp 10152 11637
imp 11638 89
imp 11639 89
all 11640
imp 11641 89
= 142 11342
imp 11643 89
imp 10423 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
spec 11647 1 3102
= 542 2018
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
imp 2016 11655
imp 11656 89
imp 9193 11657
imp 2338 11658
all 11659
all 11660
imp 11661 9217
imp 11662 89
imp 11663 89
imp 9186 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
spec 10150 17 3102
= 2009 9243
imp 11671 89
all 11672
imp 11673 89
+ 9248 2007
= 394 11675
imp 11676 89
all 11677
imp 11678 89
imp 11679 89
imp 11674 11680
imp 11681 89
imp 2071 11682
imp 2214 11683
all 11684
all 11685
imp 11686 9122
imp 11687 89
imp 11688 89
imp 9241 11689
imp 11690 89
spec 11667 5 3102
+ 10474 1
= 11693 9286
imp 11694 89
all 11695
imp 11696 89
+ 9291 10473
= 542 11698
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
imp 11697 11703
imp 11704 89
imp 9284 11705
imp 9271 11706
= 2009 9307
imp 11708 89
all 11709
imp 11710 89
+ 9312 2007
= 549 11712
imp 11713 89
all 11714
imp 11715 89
imp 11716 89
imp 11711 11717
imp 11718 89
imp 558 11719
imp 9305 11720
all 11721
spec 11722 5 3102
spec 11707 1 11723
mp 8713 11724 9331
mp 2071 11725 3102
intro 11726
intro 11727
gen 11728
gen 11729
mp 11686 3102 11730
mp 9121 11731 3102
intro 11732
mp 11688 9267 11733
intro 11734
mp 11691 11692 11735
intro 11736
mp 11669 11670 11737
intro 11738
mp 10152 3102 11739
+ 2219 1
= 11741 9349
imp 11742 89
all 11743
imp 11744 89
+ 9354 2218
= 127 11746
imp 11747 89
all 11748
imp 11749 89
imp 11750 89
imp 11745 11751
imp 11752 89
spec 9403 601 9472
mp 9374 11754 3102
+ 2343 1
= 11756 9376
imp 11757 89
all 11758
imp 11759 89
+ 9381 2342
= 142 11761
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
imp 11760 11766
imp 11767 89
imp 9493 11768
imp 9478 11769
imp 8713 11683
all 11771
spec 11772 142 3102
spec 11770 1 11773
mp 8467 11774 8615
mp 9121 11775 3102
mp 11753 11755 11776
mp 11636 11740 11777
intro 11778
mp 11639 11650 11779
intro 11780
mp 11649 3102 11781
intro 11782
gen 11783
mp 9123 9137 11784
intro 11785
dne 11786
intro 11787
mp 2200 3102 9528
intro 11789
dne 11790
mp 2198 11788 11791
intro 11792
mp 2104 3102 3102
intro 11794
intro 11795
mp 2200 3102 11796
intro 11797
dne 11798
mp 2104 11793 11799
intro 11800
mp 2201 3102 3102
intro 11802
intro 11803
mp 2203 3102 11804
intro 11805
dne 11806
mp 2201 11801 11807
intro 11808
mp 2203 3102 9552
intro 11810
dne 11811
mp 2002 11809 11812
intro 11813
mp 2204 11814 3102
mp 11642 3102 11815
intro 11816
gen 11817
mp 2206 3102 11818
intro 11819
dne 11820
mp 11635 3102 11821
intro 11822
gen 11823
mp 2209 3102 11824
intro 11825
dne 11826
intro 11827
gen 11828
gen 11829
mp 2255 11634 11830
intro 11831
mp 2174 3102 9663
intro 11833
dne 11834
mp 2172 9660 11835
intro 11836
mp 2029 3102 3102
intro 11838
intro 11839
mp 2174 3102 11840
intro 11841
dne 11842
mp 2029 11837 11843
intro 11844
mp 2175 3102 3102
intro 11846
intro 11847
mp 2177 3102 11848
intro 11849
dne 11850
mp 2175 11845 11851
intro 11852
mp 2177 3102 9552
intro 11854
dne 11855
mp 2002 11853 11856
intro 11857
mp 2178 11858 3102
mp 9577 3102 11859
intro 11860
gen 11861
mp 2180 3102 11862
intro 11863
dne 11864
mp 1201 3102 11865
intro 11866
gen 11867
mp 2183 3102 11868
intro 11869
dne 11870
intro 11871
gen 11872
mp 2186 11832 11873
intro 11874
imp 409 2159
all 11876
all 11877
= 7 6
imp 11879 89
all 11880
imp 11881 89
imp 9777 2159
spec 11877 208 3102
spec 11883 1 11884
spec 107 208 3102
mp 11882 11885 11886
gen 11887
intro 11888
all 11883
imp 11877 11890
all 11891
= 7 0
imp 11893 89
all 11894
imp 11895 89
imp 11896 2159
all 11897
ind 11877
imp 112 201
imp 2006 11900
spec 6806 0 6807
spec 11901 1 11902
mp 11896 11903 3102
mp 112 11904 9713
mp 195 9948 11905
intro 11906
dne 11907
intro 11908
gen 11909
mp 11898 11899 11910
spec 1359 1 3102
imp 7590 1120
imp 259 11913
spec 225 51 3102
spec 11914 1 11915
mp 259 11916 9718
subst 1203 51 1 3102 7584
mp 1203 3102 11918
intro 11919
mp 7590 11917 11920
mp 1120 11912 11921
mp 1212 11922 3102
imp 1211 1170
imp 11924 89
imp 11925 89
all 11926
imp 11927 89
imp 453 2159
spec 11929 1 3102
mp 409 11930 3102
mp 1120 7593 3102
mp 7589 11932 7601
intro 11933
mp 1204 11931 11934
imp 527 89
imp 1211 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
spec 11939 1 3102
mp 446 9959 9919
intro 11943
mp 11925 11942 11944
intro 11945
intro 11946
mp 298 3102 3102
intro 11948
intro 11949
mp 2154 3102 11950
intro 11951
dne 11952
mp 298 11947 11953
intro 11954
mp 2154 3102 9961
intro 11956
dne 11957
mp 1211 11955 11958
intro 11959
mp 2155 11960 3102
mp 11941 3102 11961
intro 11962
gen 11963
mp 2157 11935 11964
intro 11965
dne 11966
intro 11967
mp 409 3102 3102
intro 11969
intro 11970
mp 1350 3102 11971
intro 11972
dne 11973
mp 409 11968 11974
intro 11975
mp 1350 3102 7596
intro 11977
dne 11978
mp 1120 11976 11979
intro 11980
mp 1351 3102 3102
intro 11982
intro 11983
mp 1353 3102 11984
intro 11985
dne 11986
mp 1351 11981 11987
intro 11988
mp 1353 3102 11950
intro 11990
dne 11991
mp 298 11989 11992
intro 11993
mp 1354 11994 3102
mp 11928 3102 11995
intro 11996
gen 11997
mp 1356 11923 11998
intro 11999
dne 12000
mp 2158 3102 12001
intro 12002
imp 92 89
imp 1211 12004
imp 12005 89
spec 2156 1 3102
spec 92 1 3102
mp 92 9959 12008
intro 12009
mp 12006 12007 12010
intro 12011
mp 2158 3102 12012
intro 12013
mp 1212 12003 12014
intro 12015
dne 12016
mp 2158 3102 12017
intro 12018
imp 2153 1116
imp 12020 89
spec 2156 845 3102
mp 2153 3102 3102
spec 102 845 3102
subst 1115 0 1 7069 12024
mp 1115 12023 12025
intro 12026
mp 12021 12022 12027
intro 12028
mp 2158 3102 12029
intro 12030
mp 207 12019 12031
intro 12032
dne 12033
intro 12034
intro 12035
imp 786 2159
spec 12037 1 3102
imp 136 201
imp 2064 12039
spec 6806 5 6807
spec 12040 17 12041
mp 409 12042 3102
= 695 6
imp 12044 89
all 12045
imp 12046 89
imp 12047 136
spec 282 5 3102
spec 12048 17 12049
mp 616 12050 3102
mp 405 12043 12051
mp 453 12038 12052
intro 12053
gen 12054
mp 11877 12036 12055
intro 12056
gen 12057
intro 12058
gen 12059
mp 11892 11911 12060
mp 11878 11889 12061
mp 2160 11875 12062
intro 12063
= 8 51
imp 12065 89
all 12066
imp 12067 89
imp 2146 89
imp 12068 12069
imp 1120 12070
all 12071
+ 1121 1
* 845 845
= 12073 12074
imp 12075 89
all 12076
imp 12077 89
= 12073 1243
imp 12079 89
all 12080
imp 12081 89
imp 219 12069
imp 1120 12083
all 12084
imp 12085 2153
imp 12082 12086
imp 1135 12087
spec 1409 845 3102
spec 12088 51 12089
+ 845 0
= 12091 845
spec 1133 0 3102
= 12091 1
+ 51 51
= 1 12095
= 12095 1
+ 51 0
s 12098
= 12099 208
add0 51
law 12101
refl 12099
law 12103
subst 12100 12098 51 12102 12104
addS 51 0
law 12106
subst 12097 12099 845 12105 12107
refl 12095
law 12109
subst 12096 12095 845 12108 12110
refl 845
law 12112
subst 2147 845 12095 12111 12113
+ 12095 0
add0 12095
law 12116
= 12091 5129
refl 12091
law 12119
subst 12118 845 12095 12111 12120
subst 12094 12115 12095 12117 12121
subst 12094 12095 845 12114 12122
mp 12092 12093 12123
intro 12124
mp 1135 12090 12125
+ 1121 51
= 12127 12074
spec 12076 51 3102
= 12127 1
+ 51 12095
+ 51 12131
= 1 12074
= 12074 1
* 12095 12095
= 12135 1
+ 12095 12095
+ 12095 1
+ 51 246
= 12138 12139
+ 5097 1
= 12141 5037
all 12142
spec 23 51 3102
spec 12143 51 12144
spec 12140 12095 12145
* 51 12095
+ 12147 12147
= 12148 1
+ 12095 12147
= 12150 12138
= 12147 1
+ 1233 1233
= 12153 1
+ 51 1233
= 12155 246
spec 56 51 3102
refl 12155
law 12158
subst 12156 1233 51 12157 12159
+ 1 1233
= 12153 12161
refl 12153
law 12163
subst 12162 1233 51 12157 12164
subst 12154 12155 12095 12160 12165
* 51 246
+ 1233 55
= 12167 12168
* 51 8
+ 1988 55
= 12170 12171
all 12172
spec 74 51 3102
spec 12173 51 12174
spec 12169 51 12175
subst 12152 12153 12095 12166 12176
refl 12150
law 12178
subst 12151 12147 12095 12177 12179
+ 1 12147
= 12148 12181
refl 12148
law 12183
subst 12182 12147 12095 12177 12184
subst 12149 12150 12137 12180 12185
* 12095 1
+ 55 55
= 12187 12188
spec 11007 51 11008
spec 12189 12095 12190
subst 12136 12148 12137 12186 12191
subst 12136 12137 12132 12146 12192
* 12095 845
= 12194 12187
refl 12194
law 12196
subst 12195 845 12095 12111 12197
* 1 845
= 12074 12199
refl 12074
law 12201
subst 12200 845 12095 12111 12202
subst 12134 12194 12135 12198 12203
subst 12134 12135 12132 12193 12204
subst 12133 12074 12132 12205 12202
+ 12131 51
= 12207 1
+ 12095 51
+ 51 12209
= 12210 246
spec 12140 51 12145
refl 12210
law 12213
subst 12211 12209 12131 12212 12214
+ 12131 1
+ 51 12138
= 12216 12217
spec 12143 12095 12144
spec 12218 51 12219
subst 12208 12210 12132 12215 12220
= 12127 5123
= 1121 1
s 12095
= 1 12209
= 12209 1
s 12115
= 12227 208
refl 12227
law 12229
subst 12228 12115 12095 12117 12230
addS 12095 0
law 12232
subst 12226 12227 12224 12231 12233
refl 12209
law 12235
subst 12225 12209 12224 12234 12236
= 1121 208
refl 1121
law 12239
subst 12238 845 12095 12111 12240
subst 12223 12224 12209 12237 12241
subst 12223 12209 12131 12212 12242
refl 12127
law 12244
subst 12222 1121 12131 12243 12245
subst 12130 12207 12132 12221 12246
subst 12130 12132 12074 12206 12247
mp 12128 12129 12248
intro 12249
mp 12078 12126 12250
= 846 51
imp 12252 89
all 12253
imp 12254 89
spec 196 51 3102
imp 123 1120
imp 1221 12257
all 12258
spec 140 845 3102
spec 12259 1 12260
spec 12258 51 12261
mp 1120 12262 3102
mp 12068 12263 3102
mp 12255 12256 12264
intro 12265
intro 12266
intro 12267
gen 12268
mp 12072 12251 12269
mp 2153 12064 12270
intro 12271
imp 2210 89
all 12273
imp 12274 89
imp 2141 12275
all 12276
imp 2184 89
all 12278
imp 12279 89
ind 2141
spec 12278 51 3102
mp 2041 12282 3102
intro 12283
mp 12280 12281 12284
imp 11184 89
all 12286
imp 12287 89
spec 12286 58 3102
* 593 127
s 12290
+ 12291 1
= 12292 8718
imp 12293 89
all 12294
imp 12295 89
+ 8723 12290
= 17 12297
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
imp 12296 12302
imp 12303 89
imp 12304 89
imp 11149 12305
imp 12306 89
imp 12307 89
imp 2002 12308
imp 12309 89
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
all 12314
imp 12315 89
imp 2244 12316
spec 2137 5 3102
spec 12317 1 12318
mp 2096 12319 3102
mp 2135 12289 12320
intro 12321
mp 12288 3102 12322
intro 12323
gen 12324
mp 2140 3102 12325
intro 12326
dne 12327
intro 12328
gen 12329
mp 12277 12285 12330
mp 2142 12272 12331
intro 12332
* 593 142
s 12334
+ 12335 1
= 12336 8718
imp 12337 89
all 12338
imp 12339 89
+ 8723 12334
= 17 12341
imp 12342 89
all 12343
imp 12344 89
imp 12345 89
imp 12340 12346
imp 12347 89
imp 12348 89
imp 11149 12349
imp 12350 89
imp 12351 89
imp 2002 12352
imp 12353 89
imp 12354 89
all 12355
imp 12356 89
imp 12357 89
all 12358
imp 12359 89
* 2097 394
s 12361
+ 12362 1
= 12363 11245
imp 12364 89
all 12365
imp 12366 89
+ 11250 12361
= 17 12368
imp 12369 89
all 12370
imp 12371 89
imp 12372 89
imp 12367 12373
imp 12374 89
imp 12375 89
imp 11243 12376
imp 12377 89
imp 12378 89
imp 2002 12379
imp 12380 89
imp 12381 89
all 12382
imp 12383 89
imp 12384 89
all 12385
imp 12386 89
imp 1041 355
imp 11240 12388
all 12389
all 12390
imp 12391 89
imp 12375 12392
imp 12393 89
imp 12394 89
all 12395
imp 12396 89
imp 12397 89
all 12398
imp 558 355
imp 9305 12400
all 12401
all 12402
imp 12403 89
imp 11329 12404
imp 12405 89
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
all 12410
imp 12411 89
* 313 17
= 896 722
imp 12414 89
all 12415
imp 12416 89
imp 12417 89
imp 719 12418
imp 12419 89
imp 12420 355
imp 713 12421
all 12422
all 12423
imp 12424 89
imp 709 12425
imp 12426 89
imp 12427 89
all 12428
imp 12429 89
imp 12430 89
all 12431
imp 12432 89
all 12433
all 12434
spec 745 5 3102
spec 12435 1 12436
spec 743 313 12437
spec 12412 12413 12438
* 3852 542
s 12440
+ 12441 1
= 12442 11316
imp 12443 89
all 12444
imp 12445 89
+ 11321 12440
= 17 12447
imp 12448 89
all 12449
imp 12450 89
imp 12451 89
imp 12446 12452
imp 12453 89
imp 12454 89
imp 11314 12455
imp 12456 89
imp 12457 89
imp 2002 12458
imp 12459 89
imp 12460 89
all 12461
imp 12462 89
imp 12463 89
all 12464
imp 12465 89
= 184 4387
imp 12467 89
all 12468
imp 12469 89
imp 12470 2026
all 12471
all 12472
* 3943 549
s 12474
+ 12475 1
* 3980 5
s 12477
= 12476 12478
imp 12479 89
all 12480
imp 12481 89
* 1 12478
+ 12483 12474
= 17 12484
imp 12485 89
all 12486
imp 12487 89
imp 12488 89
imp 12482 12489
imp 12490 89
imp 12491 89
imp 12473 12492
imp 12493 89
imp 12494 89
imp 2002 12495
imp 12496 89
imp 12497 89
all 12498
imp 12499 89
imp 12500 89
all 12501
imp 12502 89
= 127 1995
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
imp 1993 12508
imp 12509 89
= 394 2018
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
imp 2016 12515
imp 12516 89
imp 9130 12517
imp 9305 12518
all 12519
all 12520
= 127 12447
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
imp 12446 12526
imp 12527 89
imp 12528 89
imp 12521 12529
imp 12530 89
imp 12531 89
imp 12510 12532
imp 12533 89
imp 12534 89
all 12535
imp 12536 89
spec 12501 5 3102
spec 12535 1 3102
= 846 9605
imp 12540 89
all 12541
imp 12542 89
+ 9610 51
= 142 12544
imp 12545 89
all 12546
imp 12547 89
imp 12548 89
imp 12543 12549
imp 12550 89
= 246 2097
imp 12552 89
all 12553
imp 12554 89
= 246 3852
imp 12556 89
all 12557
imp 12558 89
= 7 863
imp 12560 89
all 12561
imp 12562 89
+ 868 5
= 394 12564
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
imp 12563 12569
imp 12570 89
imp 12571 9601
imp 12559 12572
spec 12390 0 3102
spec 12573 51 12574
spec 250 394 3102
mp 12555 12575 12576
mp 12551 12577 3102
mp 2002 3102 12578
= 5 549
imp 12580 89
* 2010 394
s 12582
= 2009 12583
imp 12584 89
all 12585
imp 12586 89
* 1 12583
+ 12588 2007
= 542 12589
imp 12590 89
all 12591
imp 12592 89
imp 12593 89
imp 12587 12594
imp 12595 89
= 5004 3943
imp 12597 89
all 12598
imp 12599 89
= 1273 4037
imp 12601 89
all 12602
imp 12603 89
* 1072 542
s 12605
= 7 12606
imp 12607 89
all 12608
imp 12609 89
* 1 12606
+ 12611 5
= 549 12612
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
imp 12610 12617
imp 12618 89
* 1072 142
s 12620
= 7 12621
imp 12622 89
all 12623
imp 12624 89
* 1 12621
+ 12626 5
= 394 12627
imp 12628 89
all 12629
imp 12630 89
imp 12631 89
imp 12625 12632
imp 12633 89
imp 12619 12634
imp 12604 12635
imp 729 1041
imp 12470 12637
all 12638
spec 12639 6 3102
spec 12636 58 12640
= 1273 6
imp 12642 89
all 12643
imp 12644 89
imp 6741 12645
spec 190 6 3102
spec 12646 549 12647
mp 2338 12648 3102
mp 12600 12641 12649
= 11693 12606
imp 12651 89
all 12652
imp 12653 89
+ 12611 10473
= 549 12655
imp 12656 89
all 12657
imp 12658 89
imp 12659 89
imp 12654 12660
imp 12661 89
imp 1068 12662
imp 6022 12663
* 2010 549
s 12665
= 2009 12666
imp 12667 89
all 12668
imp 12669 89
* 1 12666
+ 12671 2007
= 720 12672
imp 12673 89
all 12674
imp 12675 89
imp 12676 89
imp 12670 12677
imp 12678 89
imp 729 12679
imp 9141 12680
all 12681
spec 12682 5 3102
spec 12664 1 12683
mp 2338 12684 3102
all 12639
s 949
= 184 12687
imp 12688 89
all 12689
imp 12690 89
imp 12691 2057
all 12692
all 12693
= 695 4037
imp 12695 89
all 12696
imp 12697 89
imp 654 1068
imp 12698 12699
imp 12694 12700
s 956
= 184 12702
imp 12703 89
all 12704
imp 12705 89
imp 7702 729
imp 12706 12707
all 12708
all 12709
imp 1041 729
imp 12470 12711
imp 12710 12712
all 12713
imp 7647 2056
imp 541 12715
all 12716
all 12717
imp 558 2056
imp 2064 12719
imp 12718 12720
all 12721
all 12722
= 903 551
imp 12724 89
all 12725
imp 12726 89
imp 12727 89
imp 548 12728
imp 12729 89
imp 3687 12730
imp 541 12731
all 12732
all 12733
= 720 673
imp 12735 89
all 12736
imp 12737 89
imp 12738 89
imp 671 12739
imp 12740 89
imp 12741 7702
imp 2064 12742
imp 12734 12743
all 12744
all 12745
all 12746
imp 3633 558
imp 541 12748
all 12749
all 12750
imp 2071 7647
imp 2064 12752
imp 12751 12753
all 12754
all 12755
all 12756
all 12757
= 3528 2049
imp 12759 89
all 12760
imp 12761 89
imp 12762 89
imp 2047 12763
imp 12764 89
imp 12765 558
imp 541 12766
all 12767
all 12768
= 956 551
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
imp 548 12774
imp 12775 89
imp 2071 12776
imp 2064 12777
imp 12769 12778
all 12779
all 12780
all 12781
all 12782
all 12783
spec 2080 394 3102
spec 12784 142 12785
spec 12758 127 12786
spec 12747 17 12787
spec 12723 3852 12788
spec 12714 5 12789
spec 12701 1 12790
mp 12686 12791 3102
mp 11240 12792 3102
mp 355 12793 3102
mp 1041 12685 12794
mp 12596 12650 12795
intro 12796
= 25 720
imp 12798 89
all 12799
imp 12800 89
imp 769 6741
imp 136 12802
spec 225 5 3102
spec 12803 549 12804
spec 12048 549 12049
mp 11240 12806 3102
mp 12801 12805 12807
mp 12581 12808 3102
mp 2338 12797 12809
mp 2025 3102 12810
intro 12811
* 6 17
s 12813
+ 12814 1
* 4879 142
s 12816
= 12815 12817
imp 12818 89
all 12819
imp 12820 89
* 1 12817
+ 12822 12813
= 394 12823
imp 12824 89
all 12825
imp 12826 89
imp 12827 89
imp 12821 12828
imp 12829 89
subst 1399 5 549 3102 5178
+ 10223 1
* 4074 142
s 12833
= 12832 12834
imp 12835 89
all 12836
imp 12837 89
* 1 12834
+ 12839 10222
= 394 12840
imp 12841 89
all 12842
imp 12843 89
imp 12844 89
imp 12838 12845
imp 12846 89
* 3943 127
s 12848
= 7 12849
imp 12850 89
all 12851
imp 12852 89
* 1 12849
+ 12854 5
= 142 12855
imp 12856 89
all 12857
imp 12858 89
imp 12859 89
imp 12853 12860
imp 12861 89
= 3853 12849
imp 12863 89
all 12864
imp 12865 89
+ 12854 549
= 142 12867
imp 12868 89
all 12869
imp 12870 89
imp 12871 89
imp 12866 12872
imp 12873 89
* 4037 142
s 12875
= 3944 12876
imp 12877 89
all 12878
imp 12879 89
* 1 12876
+ 12881 720
= 394 12882
imp 12883 89
all 12884
imp 12885 89
imp 12886 89
imp 12880 12887
imp 12888 89
= 7 12876
imp 12890 89
all 12891
imp 12892 89
+ 12881 5
= 394 12894
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
imp 12893 12899
imp 12900 89
= 549 1
imp 12901 12902
imp 12889 12903
* 4387 394
s 12905
= 184 12906
imp 12907 89
all 12908
imp 12909 89
* 1 12906
+ 12911 17
= 542 12912
imp 12913 89
all 12914
imp 12915 89
imp 12916 89
imp 12910 12917
imp 12918 89
= 7 12906
imp 12920 89
all 12921
imp 12922 89
+ 12911 5
= 542 12924
imp 12925 89
all 12926
imp 12927 89
imp 12928 89
imp 12923 12929
imp 12930 89
imp 12931 119
imp 12919 12932
all 12933
imp 1068 119
imp 891 12935
all 12936
all 12937
= 720 492
imp 12939 89
all 12940
imp 12941 89
imp 12942 89
imp 490 12943
imp 12944 89
= 720 647
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
imp 646 12950
imp 12951 89
imp 12952 119
imp 12945 12953
all 12954
all 12955
all 12956
spec 660 127 3102
spec 12957 17 12958
spec 12938 549 12959
spec 12934 542 12960
spec 12904 1 12961
* 3943 394
s 12963
= 3853 12964
imp 12965 89
all 12966
imp 12967 89
* 1 12964
+ 12969 549
= 542 12970
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
imp 12968 12975
imp 12976 89
= 3944 3943
imp 12978 89
all 12979
imp 12980 89
= 4038 4037
imp 12982 89
all 12983
imp 12984 89
* 4037 542
s 12986
= 7 12987
imp 12988 89
all 12989
imp 12990 89
* 1 12987
+ 12992 5
= 549 12993
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
imp 12991 12998
imp 12999 89
imp 13000 12901
imp 12985 13001
spec 12639 549 3102
spec 13002 542 13003
spec 107 3852 3102
mp 12981 13004 13005
mp 12977 13006 3102
mp 12874 12962 13007
= 184 455
imp 13009 89
all 13010
imp 13011 89
* 1 455
+ 13013 17
= 394 13014
imp 13015 89
all 13016
imp 13017 89
imp 13018 89
imp 13012 13019
imp 13020 89
subst 13021 5 549 3102 3102
mp 12862 13008 13022
subst 12847 542 1 13023 3102
subst 12830 549 5 12831 13024
mp 2025 3102 13025
intro 13026
mp 12581 12812 13027
intro 13028
dne 13029
intro 13030
intro 13031
gen 13032
gen 13033
mp 11243 3102 13034
mp 12375 13035 3102
intro 13036
mp 12378 12579 13037
intro 13038
mp 12381 12539 13039
intro 13040
mp 12537 12538 13041
intro 13042
intro 13043
mp 12391 3102 3102
intro 13045
intro 13046
mp 12393 3102 13047
intro 13048
dne 13049
mp 12391 13044 13050
intro 13051
mp 12375 3102 3102
intro 13053
intro 13054
mp 12393 3102 13055
intro 13056
dne 13057
mp 12375 13052 13058
intro 13059
mp 12394 13060 3102
mp 12503 3102 13061
intro 13062
gen 13063
mp 12396 3102 13064
intro 13065
dne 13066
mp 12466 3102 13067
intro 13068
gen 13069
mp 12399 12439 13070
intro 13071
dne 13072
intro 13073
mp 709 3102 3102
intro 13075
intro 13076
mp 2086 3102 13077
intro 13078
dne 13079
mp 709 13074 13080
intro 13081
mp 2084 3102 3102
intro 13083
intro 13084
mp 2086 3102 13085
intro 13086
dne 13087
mp 2084 13082 13088
intro 13089
mp 2087 3102 3102
intro 13091
intro 13092
mp 2089 3102 13093
intro 13094
dne 13095
mp 2087 13090 13096
intro 13097
mp 2089 3102 9552
intro 13099
dne 13100
mp 2002 13098 13101
intro 13102
mp 2090 13103 3102
mp 12387 3102 13104
intro 13105
gen 13106
mp 2092 3102 13107
intro 13108
dne 13109
mp 12360 3102 13110
intro 13111
gen 13112
mp 2095 3102 13113
intro 13114
dne 13115
intro 13116
gen 13117
gen 13118
mp 2138 12333 13119
intro 13120
imp 927 89
all 13122
imp 2056 89
all 13124
imp 13125 89
= 903 348
imp 13127 89
all 13128
imp 13129 89
imp 13130 89
imp 337 13131
imp 13132 89
imp 13133 89
all 13134
imp 13135 89
all 13136
spec 365 542 3102
spec 13137 394 13138
spec 13126 5 13139
= 184 914
imp 13141 89
all 13142
imp 13143 89
+ 919 17
= 720 13145
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
imp 13144 13150
imp 13151 89
* 591 542
s 13153
= 184 13154
imp 13155 89
all 13156
imp 13157 89
* 1 13154
+ 13159 17
= 549 13160
imp 13161 89
all 13162
imp 13163 89
imp 13164 89
imp 13158 13165
imp 13166 89
= 7 13154
imp 13168 89
all 13169
imp 13170 89
+ 13159 5
= 549 13172
imp 13173 89
all 13174
imp 13175 89
imp 13176 89
imp 13171 13177
imp 13178 89
imp 13179 119
imp 13167 13180
* 593 549
s 13182
= 184 13183
imp 13184 89
all 13185
imp 13186 89
* 1 13183
+ 13188 17
= 720 13189
imp 13190 89
all 13191
imp 13192 89
imp 13193 89
imp 13187 13194
imp 13195 89
= 7 13183
imp 13197 89
all 13198
imp 13199 89
+ 13188 5
= 720 13201
imp 13202 89
all 13203
imp 13204 89
imp 13205 89
imp 13200 13206
imp 13207 89
imp 13208 119
imp 13196 13209
all 13210
imp 3233 119
imp 1056 13212
all 13213
all 13214
= 903 492
imp 13216 89
all 13217
imp 13218 89
imp 13219 89
imp 490 13220
imp 13221 89
= 903 647
imp 13223 89
all 13224
imp 13225 89
imp 13226 89
imp 646 13227
imp 13228 89
imp 13229 119
imp 13222 13230
all 13231
all 13232
all 13233
spec 660 394 3102
spec 13234 142 13235
spec 13215 17 13236
spec 13211 1 13237
spec 13181 5 13238
imp 7685 13179
imp 5945 13240
imp 713 12707
all 13242
spec 13243 17 3102
spec 13241 1 13244
mp 5634 13245 3102
mp 927 13246 3102
mp 9284 13239 13247
mp 9445 13248 3102
subst 7685 1 5 13249 3102
mp 13152 3102 13250
intro 13251
gen 13252
mp 13123 13140 13253
intro 13254
dne 13255
intro 13256
intro 13257
intro 13258
gen 13259
gen 13260
gen 13261
gen 13262
gen 13263
gen 13264
gen 13265
mp 2081 13121 13266
intro 13267
= 51 1995
imp 13269 89
all 13270
imp 13271 89
imp 13272 89
imp 1993 13273
imp 13274 89
= 51 348
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
imp 337 13280
imp 13281 89
= 51 2018
imp 13283 89
all 13284
imp 13285 89
imp 13286 89
imp 2016 13287
imp 13288 89
imp 13282 13289
imp 2006 13290
all 13291
all 13292
imp 13275 89
imp 13293 13294
imp 13295 89
imp 13296 89
imp 13275 13297
imp 13298 89
imp 13299 89
all 13300
imp 13301 89
spec 2039 51 3102
s 1233
= 846 13304
imp 13305 89
all 13306
imp 13307 89
* 1 13304
+ 13309 51
= 51 13310
imp 13311 89
all 13312
imp 13313 89
imp 13314 89
imp 13308 13315
imp 13316 89
* 183 51
s 13318
= 7 13319
imp 13320 89
all 13321
imp 13322 89
* 1 13319
+ 13324 5
= 51 13325
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
imp 13323 13330
imp 13331 89
* 2010 51
s 13333
= 2009 13334
imp 13335 89
all 13336
imp 13337 89
* 1 13334
+ 13339 2007
= 51 13340
imp 13341 89
all 13342
imp 13343 89
imp 13344 89
imp 13338 13345
imp 13346 89
imp 13332 13347
imp 2006 13348
all 13349
all 13350
imp 13317 89
imp 13351 13352
imp 13353 89
imp 13354 89
imp 13317 13355
imp 13356 89
spec 13300 51 3102
= 12091 13304
spec 13306 0 3102
= 1 13304
= 13304 1
= 13304 208
refl 13304
law 13364
subst 13363 1233 51 12157 13365
subst 13362 845 12095 12111 13366
subst 13361 13304 12095 13367 13365
subst 12094 12095 13304 13368 12122
mp 13359 13360 13369
intro 13370
mp 13308 3102 13371
* 0 13304
+ 13373 51
= 51 13374
spec 13312 0 3102
= 1 13374
= 13374 1
= 13374 5123
= 13373 1
* 0 12095
spec 49 12095 3102
= 13373 48
refl 13373
law 13384
subst 13383 13304 12095 13367 13385
subst 13380 13381 0 13382 13386
refl 13374
law 13388
subst 13379 13373 0 13387 13389
subst 13378 10014 51 10022 13390
subst 13377 13374 51 13391 13389
mp 13375 13376 13392
intro 13393
mp 13314 13372 13394
intro 13395
mp 13317 3102 13396
imp 112 6741
imp 3323 13398
spec 6750 0 6751
spec 13399 5 13400
mp 2006 13401 3102
mp 9820 13402 9822
mp 6830 6831 13403
intro 13404
dne 13405
intro 13406
intro 13407
gen 13408
gen 13409
mp 13351 3102 13410
mp 13317 13411 13396
intro 13412
mp 13354 13397 13413
intro 13414
mp 13357 13358 13415
intro 13416
mp 13302 13303 13417
intro 13418
mp 2041 13268 13419
intro 13420
mp 207 3102 9935
mp 2400 3102 3102
intro 13423
intro 13424
mp 2402 3102 13425
intro 13426
dne 13427
spec 2399 1 13428
mp 1211 13429 3102
mp 298 13430 3102
intro 13431
intro 13432
intro 13433
gen 13434
mp 1977 13422 13435
intro 13436
intro 13437
mp 1981 3102 13438
mp 1979 3102 9732
intro 13440
dne 13441
mp 207 3102 13442
imp 294 2399
all 13444
imp 13445 89
imp 1340 13446
mp 13445 3102 3102
intro 13448
intro 13449
mp 13447 3102 13450
intro 13451
dne 13452
spec 13444 1 13453
mp 13447 3102 9826
intro 13455
dne 13456
mp 1340 9784 13457
mp 219 13454 13458
mp 1211 13459 3102
mp 298 13460 3102
intro 13461
intro 13462
gen 13463
mp 1972 13443 13464
intro 13465
intro 13466
mp 1982 13439 13467
intro 13468
gen 13469
gen 13470
mp 1987 13421 13471
intro 13472
mp 746 3102 3102
mp 1013 3102 3102
mp 1110 3102 3102
mp 1131 3102 3102
mp 1150 3102 3102
mp 1200 3102 3102
mp 1442 3102 3102
mp 1463 3102 3102
mp 1945 13481 3102
intro 13482
mp 1948 13480 13483
intro 13484
mp 1951 13479 13485
intro 13486
mp 1954 13478 13487
intro 13488
mp 1957 13477 13489
intro 13490
mp 1960 13476 13491
intro 13492
mp 1963 13475 13493
intro 13494
mp 1966 13474 13495
intro 13496
mp 1969 13473 13497
intro 13498
* 6 549
s 13500
= 2983 13501
imp 13502 89
all 13503
imp 13504 89
* 1 13501
+ 13506 394
= 720 13507
imp 13508 89
all 13509
imp 13510 89
imp 13511 89
imp 13505 13512
imp 13513 89
imp 13514 89
imp 453 13515
imp 13516 89
imp 13517 89
all 13518
imp 13519 89
imp 5818 13520
imp 2056 13521
all 13522
imp 393 13523
all 13524
* 6 542
s 13526
= 592 13527
imp 13528 89
all 13529
imp 13530 89
* 1 13527
+ 13532 142
= 549 13533
imp 13534 89
all 13535
imp 13536 89
imp 13537 89
imp 13531 13538
imp 13539 89
imp 13540 89
imp 760 13541
imp 13542 89
imp 13543 89
all 13544
imp 13545 89
imp 1154 13546
imp 7514 13547
spec 13524 17 3102
mp 6954 13549 6985
spec 13548 1 13550
mp 1068 13551 3102
mp 944 13552 3102
intro 13553
imp 317 13515
imp 13555 89
imp 13556 89
all 13557
imp 13558 89
imp 5818 13559
imp 7544 13560
all 13561
imp 786 13562
imp 13524 13563
all 13564
imp 11896 13541
imp 13566 89
imp 13567 89
all 13568
imp 13569 89
imp 1154 13570
imp 3319 13571
all 13572
imp 3566 13573
ind 13524
= 268 51
imp 13576 89
all 13577
imp 13578 89
spec 1475 17 3102
mp 1867 13580 3102
subst 5818 1 51 7568 3102
mp 13579 13581 13582
intro 13583
dne 13584
intro 13585
intro 13586
gen 13587
intro 13588
mp 13574 13575 13589
= 7 591
imp 13591 89
all 13592
imp 13593 89
* 6 720
s 13595
= 3705 13596
imp 13597 89
all 13598
imp 13599 89
* 1 13596
+ 13601 542
= 896 13602
imp 13603 89
all 13604
imp 13605 89
imp 13606 89
imp 13600 13607
imp 13608 89
imp 13609 89
imp 13594 13610
imp 13611 89
imp 13612 89
all 13613
imp 13614 89
* 6 896
s 13616
= 3853 13617
imp 13618 89
all 13619
imp 13620 89
* 1 13617
+ 13622 549
= 903 13623
imp 13624 89
all 13625
imp 13626 89
imp 13627 89
imp 13621 13628
imp 13629 89
imp 13630 89
imp 2597 13631
imp 13632 89
imp 13633 89
all 13634
imp 13635 89
imp 7031 89
imp 760 13631
imp 13638 89
imp 13639 89
all 13640
= 5732 5
imp 13642 89
all 13643
imp 13644 89
* 6 903
s 13646
= 3944 13647
imp 13648 89
all 13649
imp 13650 89
* 1 13647
+ 13652 720
= 949 13653
imp 13654 89
all 13655
imp 13656 89
imp 13657 89
imp 13651 13658
imp 13659 89
imp 13660 89
imp 4455 13661
imp 13662 89
imp 13663 89
all 13664
imp 13665 89
imp 13645 13666
imp 8115 13667
mp 8099 3102 8145
spec 13668 5 13669
mp 7887 13670 3102
= 2819 1069
imp 13672 89
all 13673
imp 13674 89
imp 13637 8864
imp 13675 13676
imp 13676 13675
imp 13678 89
imp 13677 13679
= 846 549
imp 13681 89
all 13682
imp 13683 89
= 59 720
imp 13685 89
all 13686
imp 13687 89
= 1 549
imp 1204 13689
imp 13688 13690
all 13691
imp 13692 89
imp 13684 13693
imp 13694 89
= 5732 69
imp 13696 89
all 13697
imp 13698 89
= 5732 17
imp 13700 89
all 13701
imp 13702 89
imp 13703 89
imp 13704 13645
imp 13699 13705
imp 13705 13699
imp 13707 89
imp 13706 13708
imp 13709 89
imp 13695 13710
= 846 720
imp 13712 89
all 13713
imp 13714 89
= 59 896
imp 13716 89
all 13717
imp 13718 89
imp 1204 4584
imp 13719 13720
all 13721
imp 13722 89
imp 13715 13723
imp 13724 89
= 5783 69
imp 13726 89
all 13727
imp 13728 89
= 5783 17
imp 13730 89
all 13731
imp 13732 89
imp 13733 89
= 5783 5
imp 13735 89
all 13736
imp 13737 89
imp 13734 13738
imp 13729 13739
imp 13739 13729
imp 13741 89
imp 13740 13742
imp 13743 89
imp 13725 13744
all 13745
spec 1877 394 3102
spec 13746 1 13747
spec 13711 5 13748
mp 8856 13749 3102
mp 13677 3102 3102
intro 13751
intro 13752
mp 13680 13750 13753
intro 13754
dne 13755
= 1 1069
= 1071 7733
imp 13758 89
all 13759
imp 13760 89
+ 7738 1069
= 949 13762
imp 13763 89
all 13764
imp 13765 89
imp 13766 89
imp 13761 13767
imp 13768 89
s 929
+ 13770 1
= 13771 951
imp 13772 89
all 13773
imp 13774 89
+ 957 929
= 956 13776
imp 13777 89
all 13778
imp 13779 89
imp 13780 89
imp 13775 13781
imp 13782 89
= 1069 1
imp 7784 13784
imp 13783 13785
spec 7817 64 7870
spec 13786 17 13787
s 8317
+ 13789 1
= 13790 951
imp 13791 89
all 13792
imp 13793 89
+ 957 8317
= 956 13795
imp 13796 89
all 13797
imp 13798 89
imp 13799 89
imp 13794 13800
imp 13801 89
imp 7925 13802
imp 7910 13803
imp 7895 13804
= 1071 7789
imp 13806 89
all 13807
imp 13808 89
+ 7794 1069
= 2994 13810
imp 13811 89
all 13812
imp 13813 89
imp 13814 89
imp 13809 13815
imp 13816 89
imp 7976 13817
imp 7961 13818
imp 7946 13819
all 13820
= 1071 8013
imp 13822 89
all 13823
imp 13824 89
+ 8018 1069
= 3528 13826
imp 13827 89
all 13828
imp 13829 89
imp 13830 89
imp 13825 13831
imp 13832 89
imp 8011 13833
imp 7832 13834
imp 7996 13835
all 13836
all 13837
spec 13838 127 3102
spec 13821 5 13839
spec 13805 1 13840
mp 7891 13841 3102
mp 7887 13842 3102
mp 7685 13843 3102
mp 13769 13788 13844
mp 7746 13845 3102
refl 64
law 13847
subst 13757 64 17 13846 13848
subst 13645 17 64 13849 3102
mp 13675 13756 13850
mp 13637 13851 3102
mp 8864 13671 13852
= 7 2097
imp 13854 89
all 13855
imp 13856 89
imp 13857 13661
imp 13858 89
imp 13859 89
all 13860
imp 13861 89
spec 13860 1 3102
mp 760 8415 3102
mp 8126 13864 8460
mp 2597 3102 13865
mp 13630 13866 3102
intro 13867
mp 13633 13863 13868
intro 13869
intro 13870
mp 13630 3102 3102
intro 13872
intro 13873
mp 13638 3102 13874
intro 13875
dne 13876
mp 13630 13871 13877
intro 13878
mp 13638 3102 6500
intro 13880
dne 13881
mp 760 13879 13882
intro 13883
mp 13639 13884 3102
mp 13862 3102 13885
intro 13886
gen 13887
mp 13641 13853 13888
intro 13889
dne 13890
mp 13636 3102 13891
intro 13892
= 592 591
imp 13894 89
all 13895
imp 13896 89
= 3705 7672
imp 13898 89
all 13899
imp 13900 89
+ 7677 542
= 896 13902
imp 13903 89
all 13904
imp 13905 89
imp 13906 89
imp 13901 13907
imp 13908 89
imp 13909 89
imp 13897 13910
imp 13911 89
spec 13634 127 3102
spec 107 313 3102
mp 13897 3102 13914
imp 7031 5986
imp 5986 7031
imp 13917 89
imp 13916 13918
= 542 1
imp 13645 13920
imp 13920 13645
imp 13922 89
imp 13921 13923
imp 13924 89
imp 1211 13925
imp 13695 13926
spec 1885 394 3102
spec 13927 1 13928
mp 8856 13929 3102
imp 7925 1211
imp 7895 13931
imp 7647 1211
imp 8163 13933
all 13934
spec 13935 127 3102
spec 13932 1 13936
mp 7891 13937 3102
mp 7685 13938 3102
mp 1211 13930 13939
mp 13916 3102 3102
intro 13941
intro 13942
mp 13919 13940 13943
intro 13944
dne 13945
mp 7031 13946 3102
subst 4267 394 1 13947 4269
subst 7925 1 394 13948 3102
mp 13909 13915 13949
intro 13950
mp 13912 13913 13951
intro 13952
mp 13636 3102 13953
intro 13954
mp 13637 13893 13955
intro 13956
dne 13957
mp 13636 3102 13958
intro 13959
gen 13960
mp 7687 7719 13961
intro 13962
dne 13963
mp 13615 3102 13964
intro 13965
gen 13966
mp 7632 7664 13967
intro 13968
dne 13969
intro 13970
intro 13971
gen 13972
intro 13973
intro 13974
gen 13975
mp 13565 13590 13976
mp 13525 13554 13977
intro 13978
intro 13979
intro 13980
intro 13981
intro 13982
intro 13983
gen 13984
gen 13985
gen 13986
gen 13987
gen 13988
gen 13989
gen 13990
mp 1945 13499 13991
intro 13992
mp 1208 3102 3102
intro 13994
intro 13995
mp 1210 3102 13996
intro 13997
dne 13998
spec 1207 5 13999
mp 944 14000 3102
mp 1202 14001 8283
intro 14002
mp 1879 3102 14003
subst 1154 5 1 3102 8285
intro 14005
mp 1808 14004 14006
intro 14007
intro 14008
intro 14009
gen 14010
gen 14011
mp 1886 13993 14012
intro 14013
imp 276 1154
imp 1154 276
imp 14016 89
imp 14015 14017
imp 527 1830
all 14019
imp 398 1203
imp 298 14021
all 14022
imp 8063 298
imp 298 8063
imp 14025 89
imp 14024 14026
imp 14027 89
imp 14023 14028
all 14029
spec 1856 5 3102
spec 14030 1 14031
spec 1854 17 14032
mp 8813 3102 3102
intro 14034
intro 14035
mp 8815 3102 14036
intro 14037
dne 14038
spec 8812 1 14039
mp 527 14040 3102
mp 1204 14041 3102
subst 527 1 127 14042 3102
mp 1645 3102 14043
intro 14044
dne 14045
intro 14046
intro 14047
gen 14048
mp 14020 14033 14049
mp 14015 3102 3102
intro 14051
intro 14052
mp 14018 14050 14053
intro 14054
dne 14055
mp 276 14056 3102
intro 14057
intro 14058
mp 1870 3102 14059
= 70 2591
spec 66 5 3102
spec 14061 1 14062
subst 9840 59 64 14063 9842
= 1620 69
imp 14065 89
all 14066
imp 14067 89
imp 10130 14068
all 11101
spec 279 17 3102
spec 14070 1 14071
spec 14069 5 14072
mp 1868 3102 3102
mp 1154 14073 14074
subst 5818 64 59 14064 14075
mp 276 3102 14076
intro 14077
= 1620 163
imp 14079 89
all 14080
imp 14081 89
imp 1645 14082
spec 14070 5 14071
spec 14083 1 14084
mp 272 14085 3102
mp 276 3102 14086
intro 14087
mp 1868 14078 14088
intro 14089
dne 14090
intro 14091
mp 1871 14060 14092
intro 14093
intro 14094
gen 14095
gen 14096
gen 14097
mp 1878 14014 14098
intro 14099
imp 1799 298
imp 298 1799
imp 14102 89
imp 14101 14103
= 59 5030
imp 14105 89
all 14106
imp 14107 89
imp 14108 446
imp 446 14108
imp 14110 89
imp 14109 14111
imp 14112 89
imp 14023 14113
imp 8063 527
imp 527 8063
imp 14116 89
imp 14115 14117
imp 14118 89
imp 1832 14119
all 14120
spec 1844 5 3102
spec 14121 17 14122
spec 14114 1 14123
mp 1848 14124 3102
mp 14101 3102 3102
intro 14126
intro 14127
mp 14104 14125 14128
intro 14129
dne 14130
spec 10973 5 10974
subst 944 69 1069 14132 3102
mp 1799 14131 14133
intro 14134
mp 1849 3102 14135
= 1 378
refl 69
law 14138
subst 14137 69 1069 14132 14139
imp 2876 8437
spec 279 1 3102
spec 278 5 14142
spec 14141 17 14143
mp 298 14144 3102
subst 944 1069 69 14140 14145
intro 14146
mp 1850 14136 14147
intro 14148
intro 14149
gen 14150
gen 14151
gen 14152
mp 1857 14100 14153
intro 14154
* 17 51
spec 53 17 3102
= 59 163
imp 14158 89
all 14159
imp 14160 89
imp 446 1471
imp 298 14162
all 14163
imp 14164 89
imp 1817 14165
imp 14166 89
imp 14167 89
imp 97 14168
imp 14169 89
= 55 127
imp 14171 89
all 14172
imp 14173 89
imp 527 1471
imp 446 14175
all 14176
imp 14177 89
imp 14174 14178
imp 14179 89
imp 14180 89
imp 1817 14181
imp 14182 89
= 59 751
imp 14184 89
all 14185
imp 14186 89
= 59 5291
imp 14188 89
all 14189
imp 14190 89
imp 14187 14191
imp 8063 14192
imp 14183 14193
= 55 142
imp 14195 89
all 14196
imp 14197 89
imp 398 1471
imp 527 14199
all 14200
imp 14201 89
imp 14198 14202
imp 14203 89
imp 14204 89
imp 14174 14205
imp 14206 89
= 59 14156
imp 14208 89
all 14209
imp 14210 89
imp 1795 14211
imp 1799 14212
imp 14207 14213
all 14214
imp 1777 527
imp 398 14216
all 14217
imp 14218 89
imp 1769 14219
imp 14220 89
imp 14221 89
imp 1773 14222
imp 14223 89
imp 1791 1799
imp 1795 14225
imp 14224 14226
all 14227
all 14228
spec 1806 1 3102
spec 1805 5 14230
spec 14229 51 14231
spec 14215 17 14232
spec 14194 1 14233
spec 1828 1 3102
spec 1827 5 14235
mp 1832 14236 3102
mp 14170 14234 14237
= 2591 70
spec 14159 17 3102
= 1 163
refl 70
law 14242
subst 14241 70 2591 10975 14243
mp 14239 14240 14244
intro 14245
mp 14161 14238 14246
mp 1836 14247 3102
subst 944 14156 17 14157 14248
intro 14249
mp 1837 3102 14250
imp 9859 9855
spec 278 17 14142
spec 14252 5 14253
mp 446 14254 3102
intro 14255
mp 1838 14251 14256
intro 14257
intro 14258
gen 14259
gen 14260
gen 14261
mp 1845 14155 14262
intro 14263
spec 97 5 3102
mp 1817 3102 14265
spec 97 1 3102
mp 97 3102 14267
spec 1809 1 3102
spec 1808 51 14269
spec 14019 1 3102
mp 446 14271 3102
mp 298 14272 3102
mp 1203 14270 14273
intro 14274
intro 14275
gen 14276
mp 1820 14268 14277
intro 14278
mp 1823 14266 14279
intro 14280
intro 14281
gen 14282
gen 14283
mp 1829 14264 14284
intro 14285
gen 14006
gen 14287
mp 1810 14286 14288
intro 14289
* 127 542
= 59 14291
imp 14292 89
all 14293
imp 14294 89
* 127 394
= 59 14296
imp 14297 89
all 14298
imp 14299 89
* 142 549
= 59 14301
imp 14302 89
all 14303
imp 14304 89
* 142 542
= 59 14306
imp 14307 89
all 14308
imp 14309 89
imp 14310 298
imp 14305 14311
all 14312
imp 14313 89
imp 14300 14314
imp 14315 89
imp 14316 89
imp 14295 14317
imp 14318 89
imp 14319 89
all 14320
* 394 720
= 59 14322
imp 14323 89
all 14324
imp 14325 89
imp 14326 1538
all 14327
imp 14328 89
imp 298 14329
imp 14330 89
imp 14331 89
imp 14305 14332
imp 14333 89
imp 14334 89
all 14335
imp 14336 89
* 5 142
spec 1749 14338 3102
spec 14337 8317 14339
= 70 5030
imp 14341 89
all 14342
imp 14343 89
= 268 14296
imp 14345 89
all 14346
imp 14347 89
= 268 14291
imp 14349 89
all 14350
imp 14351 89
mp 14316 3102 3102
intro 14353
intro 14354
mp 14318 3102 14355
intro 14356
dne 14357
mp 14313 3102 3102
intro 14359
intro 14360
mp 14315 14358 14361
intro 14362
dne 14363
spec 14312 17 14364
= 1787 1787
spec 14350 394 3102
refl 1787
law 14368
mp 14366 14367 14369
intro 14370
mp 14352 14365 14371
= 945 945
spec 14346 142 3102
refl 945
law 14375
mp 14373 14374 14376
intro 14377
mp 14348 14372 14378
= 268 5110
imp 14380 89
all 14381
imp 14382 89
= 70 5110
imp 14384 89
all 14385
imp 14386 89
imp 1154 5818
imp 1645 14388
all 10132
spec 1158 17 3102
spec 14390 5 14391
spec 14389 5030 14392
= 268 14306
imp 14394 89
all 14395
imp 14396 89
= 268 14301
imp 14398 89
all 14399
imp 14400 89
* 394 549
= 59 14402
imp 14403 89
all 14404
imp 14405 89
imp 14406 446
imp 14326 14407
= 70 14306
imp 14409 89
all 14410
imp 14411 89
all 14408
imp 14413 89
imp 14412 14414
= 70 14301
imp 14416 89
all 14417
imp 14418 89
imp 14415 89
imp 14420 89
imp 14419 14421
mp 14420 3102 3102
intro 14423
intro 14424
mp 14422 3102 14425
intro 14426
dne 14427
mp 14413 3102 3102
intro 14429
intro 14430
mp 14415 14428 14431
intro 14432
dne 14433
spec 14408 17 14434
mp 14401 14435 3102
mp 14397 14436 3102
mp 272 14393 14437
* 394 542
= 59 14439
imp 14440 89
all 14441
imp 14442 89
* 5955 1
= 14444 1586
imp 14445 89
all 14446
imp 14447 89
imp 944 14448
* 5200 1
= 14450 2817
imp 14451 89
all 14452
imp 14453 89
imp 944 14454
all 14455
spec 1758 127 3102
spec 14456 1 14457
spec 14449 142 14458
imp 8850 1777
imp 13688 14460
all 14461
imp 14462 89
imp 8892 14463
= 1588 549
imp 14465 89
all 14466
imp 14467 89
imp 14464 89
imp 14469 89
imp 14468 14470
mp 14469 3102 3102
intro 14472
intro 14473
mp 14471 3102 14474
intro 14475
dne 14476
mp 14462 3102 3102
intro 14478
intro 14479
mp 14464 14477 14480
intro 14481
dne 14482
spec 14461 1 14483
* 761 1
= 14485 14301
imp 14486 89
all 14487
imp 14488 89
imp 14448 944
imp 6179 14490
imp 4958 89
imp 14454 944
imp 14492 14493
all 14494
spec 1764 127 3102
spec 14495 1 14496
spec 14491 542 14497
mp 2584 14498 3102
= 1 761
subst 14500 268 5 3102 11521
mp 14419 3102 3102
intro 14502
intro 14503
mp 14422 3102 14504
intro 14505
dne 14506
subst 14326 5 268 14501 14507
mp 14489 14499 14508
mp 8850 14484 14509
= 14485 14306
imp 14511 89
all 14512
imp 14513 89
spec 14491 394 14497
mp 2584 14515 3102
mp 14412 3102 3102
intro 14517
intro 14518
mp 14415 14428 14519
intro 14520
dne 14521
subst 14406 5 268 14501 14522
mp 14514 14516 14523
mp 1777 14510 14524
mp 398 14459 14525
subst 14443 268 5 3102 14526
mp 14387 14438 14527
mp 14383 3102 14528
intro 14529
gen 14530
mp 1153 14379 14531
intro 14532
dne 14533
mp 14344 3102 14534
intro 14535
gen 14536
mp 14321 14340 14537
intro 14538
dne 14539
mp 1799 3102 14540
intro 14541
= 1 929
= 2532 0
spec 49 17 3102
subst 14544 0 5 9788 14545
refl 1069
law 14547
subst 14543 1069 0 14546 14548
subst 944 0 1069 14549 9952
mp 1799 3102 14550
intro 14551
mp 1340 14542 14552
intro 14553
dne 14554
intro 14555
intro 14556
intro 14557
gen 14558
gen 14559
gen 14560
gen 14561
gen 14562
mp 1807 14290 14563
intro 14564
spec 270 1 3102
= 142 208
imp 14567 89
all 14568
spec 213 127 3102
mp 2584 14570 3102
= 163 17
* 163 208
= 14573 235
* 161 208
* 127 208
= 14575 14576
= 161 127
imp 14577 14578
* 394 127
* 14580 208
= 14581 236
= 14580 5
imp 14582 14583
all 14584
spec 244 163 3102
spec 14585 17 14586
spec 14579 1 14587
* 161 1
= 14589 268
* 161 394
= 14591 1
* 751 5
* 5181 17
= 14594 1
spec 10965 17 10966
subst 14595 161 945 14596 3102
* 5 5030
= 1 14594
* 5030 5
* 5110 17
= 14601 1
* 127 14338
* 142 1787
= 14604 1
* 8317 142
* 945 1
* 17 1620
= 14607 14608
* 163 1
* 127 59
= 14610 14611
all 14612
spec 86 5 3102
spec 14613 127 14614
spec 14609 142 14615
* 163 142
= 14591 7273
spec 5085 5 5086
refl 14617
law 14620
subst 14618 163 8317 14619 14621
= 1 14591
* 142 70
= 14589 14624
* 1586 1
* 394 59
= 14626 14627
all 14628
spec 86 127 3102
spec 14629 5 14630
spec 14625 142 14631
subst 14623 14617 14603 14632 14621
subst 14605 14617 14606 14622 14633
subst 14605 14606 14598 14616 14634
* 127 761
* 142 5955
= 14637 1620
spec 10965 5 10966
refl 14636
law 14640
subst 14638 761 14338 14639 14641
* 5110 1
* 142 1588
= 14643 14644
spec 14629 142 14630
spec 14645 5 14646
subst 14602 14636 14603 14642 14647
subst 14602 14603 14598 14635 14648
= 14594 2591
spec 10965 127 10966
refl 14593
law 14652
subst 14650 751 5030 14651 14653
subst 14595 14600 14598 14649 14654
subst 14599 14593 14598 14655 14653
subst 14592 14606 14598 14616 14622
subst 14592 14598 14593 14656 14657
subst 14592 14593 945 14597 14658
subst 14590 142 208 3102 14659
mp 14574 14588 14660
mp 14572 3102 14661
intro 14662
gen 14663
mp 14569 14571 14664
intro 14665
dne 14666
mp 839 14566 14667
intro 14668
mp 272 3102 14669
intro 14670
gen 14671
mp 1754 3102 14672
intro 14673
dne 14674
intro 14675
intro 14676
gen 14677
gen 14678
gen 14679
mp 1765 14565 14680
intro 14681
* 751 1
= 14683 161
imp 14684 89
all 14685
imp 14686 89
spec 14685 1 3102
= 14593 1
* 127 70
* 142 163
= 14691 1620
refl 14690
law 14693
subst 14692 70 5 3102 14694
* 1 929
= 1 14691
= 14691 1
* 127 2591
* 142 8317
= 14700 1
* 1 378
* 5 751
= 14703 59
refl 14702
law 14705
subst 14704 378 929 5087 14706
* 2532 17
* 14338 1
* 5 1620
= 14709 14710
spec 86 1 3102
spec 85 127 14712
spec 14711 17 14713
* 268 17
* 761 127
= 14716 2532
spec 5085 1 5086
refl 14715
law 14719
subst 14717 268 2532 14718 14720
= 1 14716
* 142 59
= 14485 14723
spec 14629 1 14630
spec 14724 17 14725
subst 14722 14715 14699 14726 14720
subst 14701 14715 14708 14721 14727
subst 14701 14708 14702 14714 14728
subst 14701 14702 14696 14707 14729
subst 14692 70 2591 10975 14694
subst 14698 14699 14696 14730 14731
subst 14697 14690 14696 14732 14694
* 929 1
= 14600 1
* 17 2532
= 14603 1
* 2591 127
* 8317 1
* 5 268
= 14739 14740
spec 85 17 14712
spec 14741 127 14742
* 70 127
= 14617 5084
refl 14744
law 14746
subst 14745 70 2591 10975 14747
= 1 14617
all 14724
spec 86 17 3102
spec 14750 1 14751
spec 14612 127 14752
subst 14749 14744 14736 14753 14747
subst 14737 14744 14738 14748 14754
subst 14737 14738 14696 14743 14755
* 17 268
= 14636 268
refl 14757
law 14759
subst 14758 268 2532 14718 14760
* 5030 1
* 127 1620
= 14762 14763
spec 14750 127 14751
spec 14764 1 14765
subst 14735 14757 14736 14761 14766
subst 14735 14736 14696 14756 14767
= 14593 64
refl 1751
law 14770
subst 14769 378 929 5087 14771
subst 14689 14734 14696 14768 14772
subst 14689 14696 14690 14733 14773
subst 14689 14690 163 14695 14774
mp 1752 14688 14775
intro 14776
mp 14687 3102 14777
intro 14778
gen 14779
mp 943 3102 14780
intro 14781
dne 14782
intro 14783
gen 14784
gen 14785
gen 14786
mp 1759 14682 14787
intro 14788
imp 398 1538
all 14790
imp 14791 89
imp 298 14792
imp 14793 89
imp 14794 89
imp 527 14795
imp 14796 89
imp 14797 89
all 14798
imp 14799 89
imp 6954 14800
= 25 142
imp 14802 89
all 14803
imp 14804 89
imp 14805 1744
all 14806
spec 1747 5 3102
spec 14807 5 14808
spec 14801 1 14809
mp 8246 14810 8261
gen 14811
gen 14812
mp 1750 14789 14813
intro 14814
= 25 313
imp 14816 89
all 14817
imp 14818 89
imp 14819 1744
all 14820
all 14821
imp 1747 14822
all 14823
= 25 0
imp 14825 89
all 14826
imp 14827 89
imp 14828 1744
all 14829
all 14830
ind 1747
imp 446 1482
all 14833
imp 14834 89
imp 92 14835
imp 14836 89
imp 14837 89
imp 298 14838
imp 14839 89
spec 1742 1 3102
imp 446 446
imp 298 14842
all 14843
imp 14844 89
imp 1427 14845
imp 14846 89
imp 14847 89
imp 944 14848
imp 14849 89
spec 1480 5 3102
mp 14828 14851 3102
subst 1399 5 0 14852 5178
spec 1490 1 3102
subst 14850 0 5 14853 14854
mp 14840 14841 14855
intro 14856
intro 14857
gen 14858
gen 14859
mp 14831 14832 14860
imp 780 1205
= 1503 17
imp 14863 89
all 14864
imp 14865 89
imp 14866 89
imp 453 14867
imp 14868 89
imp 523 14869
imp 14870 89
imp 14862 14871
imp 14872 89
imp 14873 89
all 14874
spec 1536 1 3102
spec 1535 5 14876
imp 1735 89
all 14878
imp 14879 89
imp 1671 89
all 14881
imp 7520 1744
= 25 542
imp 14884 89
all 14885
imp 14886 89
imp 14887 1744
all 14888
spec 14889 1 3102
spec 14883 17 14890
spec 282 1 3102
spec 281 127 14892
= 128 591
imp 14894 89
all 14895
imp 14896 89
spec 6802 313 6808
mp 14870 3102 3102
intro 14899
intro 14900
mp 14872 3102 14901
intro 14902
dne 14903
mp 523 14904 4821
mp 453 3102 3102
intro 14906
intro 14907
mp 14868 14905 14908
intro 14909
dne 14910
mp 453 14898 14911
mp 14897 14912 3102
mp 13594 14893 14913
mp 393 14891 14914
imp 1777 1655
all 14916
imp 14917 89
imp 527 14918
imp 14919 89
imp 14920 89
imp 398 14921
imp 14922 89
imp 14923 89
all 14924
imp 14925 89
spec 14924 1 3102
= 17 127
imp 2785 14928
+ 1588 127
= 14930 142
imp 14931 89
all 14932
imp 14933 89
imp 14934 89
imp 750 14935
imp 14936 89
imp 2791 14937
imp 14938 89
imp 14929 14939
imp 14940 89
imp 1777 298
imp 527 14942
all 14943
imp 14944 89
imp 398 14945
imp 14946 89
imp 14947 89
imp 446 14948
imp 14949 89
imp 14950 14923
imp 14941 14951
imp 4958 6099
= 5706 394
imp 14954 89
all 14955
imp 14956 89
imp 14957 89
imp 713 14958
imp 14959 89
imp 4963 14960
imp 14961 89
imp 14953 14962
imp 14963 89
imp 8850 298
imp 446 14965
all 14966
imp 14967 89
imp 1777 14968
imp 14969 89
imp 14970 89
imp 298 14971
imp 14972 89
imp 8850 14942
all 14974
imp 14975 89
imp 398 14976
imp 14977 89
imp 14978 89
imp 1777 14979
imp 14980 89
imp 14973 14981
imp 14964 14982
all 14983
imp 5750 1714
= 5756 127
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
imp 2214 14990
imp 14991 89
imp 5755 14992
imp 14993 89
imp 14985 14994
imp 14995 89
imp 13688 298
imp 446 14997
all 14998
imp 14999 89
imp 8850 15000
imp 15001 89
imp 15002 89
imp 298 15003
imp 15004 89
imp 13688 1547
all 15006
imp 15007 89
imp 446 15008
imp 15009 89
imp 15010 89
imp 8850 15011
imp 15012 89
imp 15005 15013
imp 14996 15014
all 15015
all 15016
spec 1740 127 3102
spec 15017 17 15018
spec 14984 5 15019
spec 14952 1 15020
mp 1727 15021 3102
mp 1671 15022 3102
mp 1735 14927 15023
intro 15024
mp 14926 3102 15025
intro 15026
gen 15027
mp 14882 14915 15028
intro 15029
dne 15030
mp 14880 3102 15031
intro 15032
gen 15033
mp 14875 14877 15034
intro 15035
dne 15036
mp 1744 3102 15037
intro 15038
subst 14850 0 5 9788 14854
mp 14840 14841 15040
intro 15041
mp 1744 3102 15042
intro 15043
mp 1340 15039 15044
intro 15045
dne 15046
intro 15047
gen 15048
gen 15049
intro 15050
gen 15051
mp 14824 14861 15052
mp 1748 14815 15053
intro 15054
imp 398 14942
all 15056
imp 15057 89
imp 398 15058
imp 15059 89
imp 15060 89
imp 527 15061
imp 15062 89
imp 15063 14923
imp 1777 1538
all 15065
imp 15066 89
imp 298 15067
imp 15068 89
imp 15069 89
imp 398 15070
imp 15071 89
imp 446 14942
all 15073
imp 15074 89
imp 398 15075
imp 15076 89
imp 15077 89
imp 298 15078
imp 15079 89
imp 15072 15080
all 15081
spec 1558 17 3102
spec 15082 127 15083
spec 15064 1 15084
= 1597 6774
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
all 15090
imp 15091 89
= 6351 6224
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
all 15097
imp 15098 89
imp 14950 15063
imp 15099 15100
= 6367 6415
imp 15102 89
all 15103
imp 15104 89
imp 15105 89
all 15106
imp 15107 89
imp 398 14965
all 15109
imp 15110 89
imp 1777 15111
imp 15112 89
imp 15113 89
imp 527 15114
imp 15115 89
imp 15116 14973
imp 15108 15117
all 15118
+ 142 5781
= 15120 6250
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
all 15125
imp 15126 89
imp 527 14997
all 15128
imp 15129 89
imp 8850 15130
imp 15131 89
imp 15132 89
imp 446 15133
imp 15134 89
imp 15135 15005
imp 15127 15136
all 15137
all 15138
spec 1676 127 3102
spec 15139 5 15140
spec 15119 17 15141
spec 15101 1 15142
imp 2785 1501
= 2805 142
imp 15145 89
all 15146
imp 15147 89
imp 15148 89
imp 760 15149
imp 15150 89
imp 2791 15151
imp 15152 89
imp 15144 15153
imp 15154 89
= 6399 6224
imp 15156 89
all 15157
imp 15158 89
imp 15159 89
all 15160
imp 15161 89
imp 15155 15162
spec 5573 127 5574
spec 15163 5 15164
mp 1727 15165 3102
mp 15092 15143 15166
mp 1671 15167 3102
mp 1663 15085 15168
intro 15169
intro 15170
gen 15171
gen 15172
gen 15173
gen 15174
mp 1741 15055 15175
intro 15176
imp 811 89
all 15178
= 818 394
imp 15180 89
imp 453 15181
imp 15182 89
imp 15183 89
all 15184
imp 15185 89
imp 255 15186
imp 15187 89
imp 1678 15188
imp 15189 89
imp 15190 89
all 15191
imp 15192 89
spec 1686 17 3102
spec 15193 5 15194
= 1619 5542
imp 15196 89
all 15197
imp 15198 89
imp 15199 89
all 15200
imp 15201 89
spec 15200 1 3102
+ 127 5902
= 6692 15204
spec 1703 0 3102
= 1574 1
+ 163 17
= 15208 1
* 127 0
+ 142 15210
= 1 15211
= 15211 1
= 15211 143
mul0 17
law 15215
refl 15204
law 15217
subst 15214 5902 0 15216 15218
subst 15213 5328 127 6642 15219
subst 15212 15204 127 15220 15218
= 162 394
imp 15222 89
imp 760 15223
imp 15224 89
imp 15225 89
all 15226
imp 15227 89
imp 389 15228
imp 15229 89
imp 4823 15230
imp 15231 89
imp 1713 5551
= 5602 394
imp 15234 89
all 15235
imp 15236 89
imp 15237 89
imp 786 15238
imp 15239 89
imp 389 15240
imp 15241 89
imp 15233 15242
imp 15243 89
imp 15244 801
imp 15232 15245
imp 2785 781
+ 5955 1
= 15248 542
imp 15249 89
imp 4455 15250
imp 15251 89
imp 15252 89
all 15253
imp 15254 89
imp 2791 15255
imp 15256 89
imp 15247 15257
imp 15258 89
imp 2785 4277
= 2805 542
imp 15261 89
all 15262
imp 15263 89
imp 15264 89
imp 760 15265
imp 15266 89
imp 2791 15267
imp 15268 89
imp 15260 15269
imp 15270 89
imp 15271 763
imp 15259 15272
all 15273
= 787 549
imp 15275 89
imp 786 15276
imp 15277 89
imp 15278 89
all 15279
imp 15280 89
imp 523 15281
imp 15282 89
imp 782 15283
imp 15284 89
imp 780 4267
= 1503 549
imp 15287 89
all 15288
imp 15289 89
imp 15290 89
imp 453 15291
imp 15292 89
imp 523 15293
imp 15294 89
imp 15286 15295
imp 15296 89
= 818 542
imp 15297 15298
imp 15285 15299
all 15300
all 15301
spec 1699 127 3102
spec 15302 17 15303
spec 15274 1 15304
spec 15246 5 15305
mp 811 15306 3102
mp 2852 15307 3102
subst 15209 127 15204 15221 15308
+ 2591 5
= 1 15208
= 15208 42
refl 1521
law 15313
subst 15312 70 2591 10975 15314
subst 15311 1521 15310 15315 15314
+ 5 2591
spec 6755 2591 10913
= 1574 25
refl 6692
law 15320
subst 15319 70 2591 10975 15321
subst 15207 15317 15310 15318 15322
subst 15207 15310 1521 15316 15323
subst 15207 1521 15204 15309 15324
mp 15205 15206 15325
intro 15326
mp 1705 15203 15327
intro 15328
mp 15202 3102 15329
intro 15330
gen 15331
mp 15179 15195 15332
intro 15333
dne 15334
intro 15335
gen 15336
gen 15337
gen 15338
mp 1712 15177 15339
intro 15340
imp 1713 780
= 4952 394
imp 15343 89
imp 760 15344
imp 15345 89
imp 15346 89
all 15347
imp 15348 89
imp 389 15349
imp 15350 89
imp 15342 15351
imp 15352 89
imp 15244 791
imp 15353 15354
imp 389 15355
imp 15271 766
imp 15259 15357
imp 2791 15358
all 15359
imp 15298 89
imp 453 15361
imp 15362 89
imp 15297 15363
imp 15285 15364
imp 523 15365
all 15366
all 15367
spec 1693 127 3102
spec 15368 17 15369
spec 15360 5 15370
spec 15356 1 15371
mp 523 15372 4821
mp 798 15373 3102
mp 1514 15374 3102
mp 819 3102 3102
intro 15376
intro 15377
mp 821 15375 15378
intro 15379
dne 15380
mp 819 3102 15381
intro 15382
= 475 1
spec 3 1 3102
= 475 13
= 378 1
= 378 2591
subst 15388 17 0 3102 14139
subst 15387 2768 0 6644 15389
refl 818
law 15391
subst 15386 69 0 15390 15392
subst 15384 2 1 15385 15393
subst 15384 1 127 6156 15394
mp 819 3102 15395
intro 15396
mp 1760 15383 15397
intro 15398
dne 15399
intro 15400
intro 15401
gen 15402
gen 15403
gen 15404
gen 15405
mp 1700 15341 15406
intro 15407
mp 523 4806 3102
= 475 142
imp 15410 89
imp 1097 15411
imp 15412 89
= 5182 542
imp 15414 89
imp 4455 15415
imp 15416 89
imp 1714 89
imp 7061 15418
= 5019 394
imp 15420 89
imp 541 15421
imp 15422 89
+ 5181 17
= 15424 542
imp 15425 89
imp 895 15426
imp 15427 89
imp 5964 6014
imp 15428 15429
* 542 394
+ 15431 127
= 15432 549
imp 15433 89
imp 7891 15434
imp 15435 89
= 394 5
imp 15437 7062
imp 15438 89
imp 5985 15439
imp 15436 15440
all 15441
* 549 542
+ 15443 17
= 15444 720
imp 15445 89
imp 5996 15446
imp 15447 89
= 542 5
imp 15449 769
imp 15450 89
imp 6011 15451
imp 15448 15452
all 15453
all 15454
spec 6042 127 6058
spec 15455 5 15456
spec 15442 1 15457
spec 15430 17 15458
mp 15423 15459 3102
mp 5939 15460 3102
mp 1714 3102 3102
intro 15462
intro 15463
mp 15419 15461 15464
intro 15465
dne 15466
subst 15417 5 17 15467 3102
intro 15468
mp 5939 15469 6074
mp 756 3102 15470
intro 15471
gen 15472
mp 5932 3102 15473
intro 15474
dne 15475
intro 15476
mp 5933 15477 6088
intro 15478
mp 1097 15479 6096
intro 15480
mp 389 6109 3102
mp 5936 15481 15482
intro 15483
mp 788 15484 5414
intro 15485
mp 786 15486 5422
intro 15487
mp 791 15488 3102
mp 15413 3102 15489
intro 15490
gen 15491
mp 793 15409 15492
intro 15493
dne 15494
intro 15495
intro 15496
intro 15497
gen 15498
gen 15499
gen 15500
gen 15501
mp 1694 15408 15502
intro 15503
= 818 142
imp 15505 89
imp 453 15506
imp 15507 89
imp 15508 89
all 15509
imp 15510 89
imp 15511 89
all 15512
imp 15513 89
imp 259 15514
spec 1499 5 3102
spec 15515 1 15516
mp 259 15517 9718
imp 15179 89
imp 766 89
all 15520
imp 15521 89
imp 389 15522
imp 15523 89
imp 5601 15524
imp 15525 89
imp 15526 89
all 15527
imp 15528 89
spec 15527 5 3102
imp 791 15353
imp 766 15259
all 15532
imp 15363 15285
all 15534
all 15535
spec 826 127 3102
spec 15536 17 15537
spec 15533 5 15538
spec 15531 1 15539
mp 822 15540 3102
mp 798 15530 15541
intro 15542
mp 15529 3102 15543
intro 15544
gen 15545
mp 1493 3102 15546
intro 15547
dne 15548
mp 15519 3102 15549
intro 15550
gen 15551
mp 1496 15518 15552
intro 15553
dne 15554
mp 1685 3102 15555
intro 15556
imp 206 5847
+ 5898 1
= 15559 17
imp 15560 89
imp 409 15561
imp 15562 89
imp 15563 89
all 15564
imp 15565 89
imp 259 15566
imp 15567 89
imp 15558 15568
imp 15569 89
spec 1683 0 3102
mp 15558 3102 5895
dne 9772
intro 15573
mp 15567 15572 15574
intro 15575
mp 15570 15571 15576
intro 15577
mp 1685 3102 15578
intro 15579
mp 207 15557 15580
intro 15581
dne 15582
gen 15583
gen 15584
mp 1687 15504 15585
intro 15586
+ 127 69
+ 0 70
= 15588 15589
imp 15590 89
all 15591
imp 15592 89
imp 15593 89
all 15594
imp 15595 89
spec 1584 1 3102
spec 1583 5 15597
+ 142 69
= 15599 15589
imp 15600 89
all 15601
imp 15602 89
imp 15603 89
all 15604
imp 15605 89
+ 142 70
= 15588 15607
imp 15608 89
all 15609
imp 15610 89
imp 15611 89
all 15612
imp 15613 89
+ 394 268
= 5502 15615
imp 15616 89
all 15617
imp 15618 89
imp 15619 89
all 15620
imp 15621 89
+ 394 163
= 15623 2758
imp 15624 89
all 15625
imp 15626 89
imp 15627 89
all 15628
imp 15629 89
= 5502 2758
imp 15631 89
all 15632
imp 15633 89
imp 15634 89
all 15635
imp 15636 89
imp 15630 15637
imp 15622 15638
= 5521 1630
imp 15640 89
all 15641
imp 15642 89
imp 15643 89
all 15644
imp 15645 89
imp 1628 5528
imp 15646 15647
all 15648
spec 1617 1 3102
spec 1616 5 15650
spec 15649 17 15651
spec 15639 0 15652
+ 127 70
= 15599 15654
imp 15655 89
all 15656
imp 15657 89
imp 15658 89
all 15659
imp 15660 89
= 1574 15615
imp 15662 89
all 15663
imp 15664 89
imp 15665 89
all 15666
imp 15667 89
imp 15630 15668
spec 1640 1 3102
spec 1639 17 15670
spec 15669 5 15671
= 70 394
imp 15673 89
all 15674
imp 15675 89
imp 6223 15630
imp 15676 15677
= 268 542
imp 15679 89
all 15680
imp 15681 89
imp 6414 1628
imp 15682 15683
all 15684
spec 1650 1 3102
spec 1649 127 15686
spec 15685 17 15687
spec 15678 5 15688
mp 1660 3102 3102
intro 15690
intro 15691
mp 1662 3102 15692
intro 15693
dne 15694
mp 527 3102 3102
intro 15696
intro 15697
mp 1659 15695 15698
intro 15699
dne 15700
mp 527 15689 15701
mp 1596 15702 3102
mp 15661 15672 15703
mp 15614 15653 15704
spec 1653 1 3102
spec 1652 17 15706
mp 446 3102 3102
intro 15708
intro 15709
mp 1662 3102 15710
intro 15711
dne 15712
mp 446 15707 15713
mp 15606 15705 15714
mp 15596 15598 15715
mp 298 3102 15716
mp 527 3102 15701
imp 1777 446
imp 398 15719
all 15720
imp 15721 89
imp 15676 15722
imp 15723 89
imp 15724 89
imp 9859 15725
mp 15724 3102 3102
intro 15727
intro 15728
mp 15726 3102 15729
intro 15730
dne 15731
mp 15721 3102 3102
intro 15733
intro 15734
mp 15723 15732 15735
intro 15736
dne 15737
spec 15720 1 15738
+ 394 69
= 15740 15589
imp 15741 89
all 15742
imp 15743 89
imp 15744 89
all 15745
imp 15746 89
spec 1583 127 15597
= 15740 15607
imp 15749 89
all 15750
imp 15751 89
imp 15752 89
all 15753
imp 15754 89
+ 542 163
= 15756 15615
imp 15757 89
all 15758
imp 15759 89
imp 15760 89
all 15761
imp 15762 89
= 15756 2758
imp 15764 89
all 15765
imp 15766 89
imp 15767 89
all 15768
imp 15769 89
imp 15630 15770
imp 15763 15771
+ 549 761
= 15773 1630
imp 15774 89
all 15775
imp 15776 89
imp 15777 89
all 15778
imp 15779 89
= 15773 1621
imp 15781 89
all 15782
imp 15783 89
imp 15784 89
all 15785
imp 15786 89
imp 1628 15787
imp 15780 15788
all 15789
spec 1616 127 15650
spec 15790 17 15791
spec 15772 0 15792
= 15599 6550
imp 15794 89
all 15795
imp 15796 89
imp 15797 89
all 15798
imp 15799 89
spec 15669 127 15671
imp 6374 15630
imp 8525 15802
imp 6209 1628
imp 8561 15804
all 15805
spec 1649 142 15686
spec 15806 17 15807
spec 15803 127 15808
mp 398 15809 3102
imp 6247 6322
spec 6433 127 6434
spec 15811 17 15812
mp 2827 15813 3102
mp 15099 15810 15814
mp 15800 15801 15815
mp 15755 15793 15816
mp 446 15707 3102
mp 15606 15817 15818
mp 15747 15748 15819
mp 527 15739 15820
mp 398 15821 3102
intro 15822
intro 15823
gen 15824
mp 1665 15718 15825
intro 15826
mp 1668 15717 15827
intro 15828
intro 15829
intro 15830
gen 15831
gen 15832
gen 15833
gen 15834
mp 1677 15587 15835
intro 15836
= 1619 5510
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
all 15842
imp 15843 89
+ 17 15210
= 15845 1575
imp 15846 89
all 15847
imp 15848 89
spec 15842 0 3102
= 6691 15589
spec 15847 1 3102
= 15845 1
= 163 1
+ 0 163
= 1 15855
= 15855 1
+ 0 2591
spec 3 2591 3102
= 15855 2
refl 15589
law 15861
subst 15860 70 2591 10975 15862
subst 15857 15858 2591 15859 15863
subst 15856 15589 2591 15864 15862
subst 15854 2591 15589 15865 10975
subst 14241 70 5 3102 14243
subst 768 70 15589 15866 15867
= 15845 25
refl 6691
law 15870
subst 15869 5902 0 15216 15871
subst 15853 5131 5 7174 15872
subst 15853 5 15589 15868 15873
mp 15851 15852 15874
intro 15875
mp 15849 15850 15876
intro 15877
mp 15844 3102 15878
intro 15879
gen 15880
mp 943 3102 15881
intro 15882
dne 15883
intro 15884
gen 15885
gen 15886
mp 1654 15837 15887
intro 15888
= 6367 5733
imp 15890 89
all 15891
imp 15892 89
imp 15893 89
all 15894
imp 15895 89
+ 542 5781
+ 394 5783
= 15897 15898
imp 15899 89
all 15900
imp 15901 89
imp 15902 89
all 15903
imp 15904 89
* 549 378
+ 394 15906
= 15907 5733
imp 15908 89
all 15909
imp 15910 89
spec 15903 69 3102
* 542 69
+ 142 15913
* 542 70
+ 127 15915
= 15914 15916
spec 15909 70 3102
= 15907 1
* 5200 5
+ 142 15920
* 7426 17
+ 394 15922
= 15923 1
+ 127 14450
* 7426 5
+ 142 15926
= 15927 1
* 1 7345
+ 15929 127
* 549 163
+ 142 15931
= 1 15932
= 15932 1
+ 127 15929
spec 4538 15929 4539
= 15932 143
= 15931 1
* 542 2591
* 549 8317
= 15940 1
* 1 5200
* 5 7426
= 15943 59
* 1 549
= 5732 15945
spec 66 542 3102
spec 15946 17 15947
refl 15942
law 15949
subst 15944 5200 7345 15948 15950
* 7314 17
* 2472 1
* 5 5732
= 15953 15954
spec 85 542 14712
spec 15955 17 15956
* 2819 17
* 5730 127
= 15959 2532
spec 15946 1 15947
refl 15958
law 15962
subst 15960 2819 7314 15961 15963
= 1 15959
* 5730 1
* 549 59
= 15966 15967
* 5781 1
* 720 59
= 15969 15970
all 15971
spec 86 542 3102
spec 15972 1 15973
spec 15968 17 15974
subst 15965 15958 15939 15975 15963
subst 15941 15958 15952 15964 15976
subst 15941 15952 15942 15957 15977
subst 15941 15942 15929 15951 15978
= 15931 5732
refl 15915
law 15981
subst 15980 70 2591 10975 15982
subst 15938 15939 15929 15979 15983
refl 15916
law 15985
subst 15937 15915 15929 15984 15986
subst 15934 15935 15930 15936 15987
subst 15933 15916 15930 15988 15986
= 15927 143
= 15926 1
* 7345 1
* 127 549
* 15993 5
= 15994 1
* 17 7314
* 127 2472
= 15997 1
* 2591 542
spec 14741 542 14742
* 70 542
* 163 549
= 16002 15945
refl 16001
law 16004
subst 16003 70 2591 10975 16005
= 1 16002
spec 14612 542 14752
subst 16007 16001 15996 16008 16005
subst 15998 16001 15999 16006 16009
subst 15998 15999 15929 16000 16010
* 17 2819
* 127 5730
= 16013 268
refl 16012
law 16015
subst 16014 2819 7314 15961 16016
* 15993 1
* 127 5732
= 16018 16019
spec 14750 542 14751
spec 16020 1 16021
subst 15995 16012 15996 16017 16022
subst 15995 15996 15929 16011 16023
= 15926 64
refl 14450
law 16026
subst 16025 5200 7345 15948 16027
subst 15991 15992 15929 16024 16028
refl 15925
law 16030
subst 15990 14450 15929 16029 16031
subst 15928 15935 15930 15936 16032
subst 15928 15930 15916 15989 16033
+ 142 64
= 6351 16035
= 1 7426
refl 5200
law 16038
subst 16037 5200 394 3102 16039
subst 16036 394 5200 16040 7327
subst 7324 15925 15916 16034 16041
subst 7352 1589 15916 16042 3102
+ 394 2591
= 15923 16044
refl 15921
law 16046
subst 16045 5200 394 3102 16047
subst 15924 1587 15916 16043 16048
* 5 7345
+ 16050 142
= 1 15923
+ 142 16050
spec 7355 16050 7356
= 15923 3114
= 15922 1
* 7345 5
* 15993 17
= 16058 1
* 17 2439
* 17 549
* 127 16061
= 16062 1
* 1069 542
= 14734 14757
spec 14613 17 14614
spec 16065 542 16066
* 69 542
* 378 549
= 16069 15945
refl 16068
law 16071
subst 16070 69 1069 14132 16072
= 1 16069
= 1751 14690
spec 14750 5 14751
spec 16075 542 16076
subst 16074 16068 16060 16077 16072
subst 16063 16068 16064 16073 16078
subst 16063 16064 16050 16067 16079
* 17 2817
* 549 17
* 127 16082
= 16083 268
spec 15946 5 15947
refl 16081
law 16086
subst 16084 2817 2439 16085 16087
spec 16020 5 16021
subst 16059 16081 16060 16088 16089
subst 16059 16060 16050 16080 16090
= 15922 2591
refl 15920
law 16093
subst 16092 5200 7345 15948 16094
subst 16056 16057 16050 16091 16095
subst 16055 15920 16050 16096 16047
subst 15924 16053 16051 16054 16097
subst 16052 15921 16051 16098 16047
= 15907 3114
= 15906 1
* 542 1069
* 549 929
= 16103 1
* 5 5200
* 17 7426
= 16106 70
refl 16105
law 16108
subst 16107 5200 7345 15948 16109
* 2439 17
* 16061 1
* 17 5732
= 16112 16113
spec 14613 542 14614
spec 16114 17 16115
* 2817 17
* 16082 127
= 16118 2532
refl 16117
law 16120
subst 16119 2817 2439 16085 16121
= 1 16118
* 16082 1
* 549 70
= 16124 16125
spec 15972 5 15973
spec 16126 17 16127
subst 16123 16117 16102 16128 16121
subst 16104 16117 16111 16122 16129
subst 16104 16111 16105 16116 16130
subst 16104 16105 16050 16110 16131
= 15906 5732
refl 15913
law 16134
subst 16133 69 1069 14132 16135
subst 16101 16102 16050 16132 16136
refl 15914
law 16138
subst 16100 15913 16050 16137 16139
subst 15919 16053 16051 16054 16140
subst 15919 16051 15921 16099 16141
subst 15919 15921 15916 16049 16142
mp 15917 15918 16143
intro 16144
mp 15911 15912 16145
intro 16146
mp 15905 3102 16147
intro 16148
gen 16149
mp 1592 3102 16150
intro 16151
dne 16152
mp 15896 3102 16153
intro 16154
gen 16155
mp 1595 3102 16156
intro 16157
dne 16158
mp 7137 3102 16159
intro 16160
gen 16161
mp 1644 3102 16162
intro 16163
dne 16164
intro 16165
intro 16166
gen 16167
gen 16168
gen 16169
gen 16170
mp 1651 15889 16171
intro 16172
spec 15097 1 3102
= 1621 1619
spec 15087 5 3102
+ 142 5955
= 1 16177
refl 1619
law 16179
subst 16178 1619 1621 3102 16180
mp 16175 16176 16181
intro 16182
mp 15089 16174 16183
intro 16184
mp 15099 3102 16185
intro 16186
gen 16187
mp 1624 3102 16188
intro 16189
dne 16190
mp 15092 3102 16191
intro 16192
gen 16193
mp 1627 3102 16194
intro 16195
dne 16196
intro 16197
gen 16198
gen 16199
gen 16200
mp 1641 16173 16201
intro 16202
= 6377 15898
imp 16204 89
all 16205
imp 16206 89
imp 16207 89
all 16208
imp 16209 89
+ 720 6268
+ 542 6270
= 16211 16212
imp 16213 89
all 16214
imp 16215 89
imp 16216 89
all 16217
imp 16218 89
* 720 148
+ 549 16220
= 16221 15898
imp 16222 89
all 16223
imp 16224 89
spec 16217 150 3102
* 549 150
+ 542 16227
* 549 25
+ 142 16229
= 16228 16230
spec 16223 25 3102
= 16221 1
+ 7427 5730
* 720 142
+ 549 16235
* 720 17
+ 16236 16237
= 16238 1
+ 394 16082
+ 16240 5730
+ 542 6023
+ 16242 16237
= 16243 1
+ 6367 16082
+ 542 16237
+ 16246 6023
= 16247 1
+ 5733 16082
+ 5782 6023
= 16250 1
+ 16061 142
+ 15945 16252
* 720 150
+ 394 16254
= 1 16255
= 16255 1
+ 15945 16061
+ 142 16258
* 127 720
+ 2502 16260
+ 394 16261
= 16262 1
+ 142 16061
+ 15945 16264
+ 394 16260
+ 2502 16266
+ 2502 1
= 16267 16268
spec 7355 16061 7356
refl 16265
law 16271
subst 16269 16264 16252 16270 16272
+ 394 16268
+ 2502 3114
= 16274 16275
+ 542 8
+ 5 3160
= 16277 16278
all 16279
spec 34 142 3102
spec 16280 15945 16281
spec 16276 16061 16282
subst 16263 16265 16253 16273 16283
= 16255 3114
= 16254 1
* 549 42
* 720 2742
= 16288 1
+ 5732 16082
+ 5781 6023
= 16291 1
+ 15945 16082
+ 2502 6023
= 16294 16268
* 1 720
= 5783 16296
spec 66 549 3102
spec 16297 17 16298
refl 16293
law 16300
subst 16295 16082 16061 16299 16301
+ 1 6023
= 16291 16303
spec 16297 1 16298
refl 16290
law 16306
subst 16304 5732 15945 16305 16307
subst 16292 16293 16258 16302 16308
* 720 8
+ 5781 5783
= 16310 16311
* 896 8
+ 6268 6270
= 16313 16314
all 16315
spec 74 549 3102
spec 16316 1 16317
spec 16312 17 16318
subst 16289 16290 16258 16309 16319
= 16254 5783
refl 16229
law 16322
subst 16321 25 42 4555 16323
subst 16286 16287 16258 16320 16324
refl 16230
law 16326
subst 16285 16229 16258 16325 16327
subst 16257 16259 16253 16284 16328
subst 16256 16230 16253 16329 16327
+ 15945 142
+ 16331 16061
+ 2502 394
+ 16333 16260
= 16334 1
+ 16333 1
= 16336 16275
* 17 896
+ 16338 5
+ 16339 1
+ 16338 8
= 16340 16341
all 16342
spec 23 15945 3102
spec 16343 142 16344
spec 16337 16061 16345
subst 16335 16265 16253 16273 16346
+ 16331 16082
+ 16333 6023
= 16349 16336
refl 16348
law 16351
subst 16350 16082 16061 16299 16352
= 16250 16303
= 5782 1
+ 142 15945
spec 7355 15945 7356
= 5782 3114
refl 5733
law 16359
subst 16358 5732 15945 16305 16360
subst 16355 16356 16331 16357 16361
refl 16249
law 16363
subst 16354 5733 16331 16362 16364
subst 16251 16348 16332 16353 16365
subst 16251 16332 16253 16347 16366
subst 16251 16253 16230 16330 16367
= 16247 16303
refl 16245
law 16370
subst 16369 6367 5733 3102 16371
subst 16248 16249 16230 16368 16372
+ 16061 394
+ 2472 16374
= 1 16247
+ 2472 394
+ 16377 16061
* 17 720
+ 16379 542
+ 16380 16260
= 16381 1
+ 394 16061
+ 2472 16383
+ 542 16260
+ 16379 16385
+ 16379 1
= 16386 16387
+ 1 542
= 3160 16389
spec 15 394 3102
spec 16390 16061 16391
refl 16384
law 16393
subst 16388 16383 16374 16392 16394
+ 16380 1
+ 16379 3160
= 16396 16397
* 127 896
+ 16399 5
+ 16400 1
+ 16399 8
= 16401 16402
all 16403
spec 23 2472 3102
spec 16404 394 16405
spec 16398 16061 16406
subst 16382 16384 16375 16395 16407
+ 16377 16082
+ 16380 6023
= 16410 16396
refl 16409
law 16412
subst 16411 16082 16061 16299 16413
= 16246 1
+ 394 2472
spec 16390 2472 16391
= 16246 3160
spec 16297 5 16298
refl 6367
law 16420
subst 16418 5730 2472 16419 16421
subst 16415 16416 16377 16417 16422
subst 16369 6367 16377 16423 16371
subst 16248 16409 16378 16414 16424
subst 16248 16378 16375 16408 16425
subst 16376 16245 16375 16426 16371
+ 16374 2472
+ 16260 542
+ 16429 16379
= 16430 1
+ 16061 16377
+ 16260 16387
+ 16260 1
+ 16379 16434
= 16433 16435
* 142 896
+ 16437 8
+ 16437 1
+ 5 16439
= 16438 16440
all 16441
spec 34 16061 3102
spec 16442 2472 16443
spec 16436 394 16444
+ 16061 16416
+ 542 16379
+ 16260 16447
= 16448 16434
refl 16446
law 16450
subst 16449 16416 16377 16417 16451
+ 16429 1
+ 16260 3160
= 16453 16454
+ 16437 5
+ 16456 1
= 16457 16438
all 16458
spec 23 16061 3102
spec 16459 394 16460
spec 16455 2472 16461
subst 16431 16446 16432 16452 16462
subst 16431 16432 16375 16445 16463
+ 16374 5730
+ 16429 16237
= 16466 16453
refl 16465
law 16468
subst 16467 5730 2472 16419 16469
+ 1 16237
= 16243 16471
= 16242 1
= 16242 3160
refl 16240
law 16475
subst 16474 16082 16061 16299 16476
subst 16473 16383 16374 16392 16477
refl 16241
law 16479
subst 16472 16240 16374 16478 16480
subst 16244 16465 16428 16470 16481
subst 16244 16428 16375 16464 16482
subst 16244 16375 16245 16427 16483
subst 16244 16245 16230 16373 16484
= 16238 16471
refl 16234
law 16487
subst 16486 7427 16240 3102 16488
subst 16239 16241 16230 16485 16489
+ 15993 542
+ 2472 16491
= 1 16238
+ 16491 2472
* 142 720
+ 16495 549
+ 16496 16379
= 16497 1
+ 2472 542
+ 15993 16499
+ 16495 16387
+ 16495 1
+ 16379 16502
= 16501 16503
* 394 896
+ 16505 8
+ 16505 1
+ 5 16507
= 16506 16508
all 16509
spec 34 15993 3102
spec 16510 2472 16511
spec 16504 542 16512
+ 542 2472
+ 15993 16514
+ 549 16379
+ 16495 16516
= 16517 16502
+ 1 549
= 4296 16519
spec 15 542 3102
spec 16520 2472 16521
refl 16515
law 16523
subst 16518 16514 16499 16522 16524
+ 16496 1
+ 16495 4296
= 16526 16527
+ 16505 5
+ 16529 1
= 16530 16506
all 16531
spec 23 15993 3102
spec 16532 542 16533
spec 16528 2472 16534
subst 16498 16515 16500 16525 16535
subst 16498 16500 16492 16513 16536
+ 16491 5730
+ 16496 16237
= 16539 16526
refl 16538
law 16541
subst 16540 5730 2472 16419 16542
= 16236 1
+ 542 15993
spec 16520 15993 16521
= 16236 4296
spec 16297 127 16298
refl 7427
law 16549
subst 16547 7426 15993 16548 16550
subst 16544 16545 16491 16546 16551
subst 16486 7427 16491 16552 16488
subst 16239 16538 16494 16543 16553
subst 16239 16494 16492 16537 16554
subst 16493 16234 16492 16555 16488
+ 2472 15993
+ 542 16557
+ 16379 16495
+ 549 16559
= 16560 1
+ 2472 16545
+ 549 16495
+ 16379 16563
= 16564 16387
refl 16562
law 16566
subst 16565 16545 16491 16546 16567
+ 549 16387
+ 16379 4296
= 16569 16570
+ 720 8
+ 5 4326
= 16572 16573
all 16574
spec 34 542 3102
spec 16575 2472 16576
spec 16571 15993 16577
subst 16561 16562 16492 16568 16578
= 16221 4296
= 16220 1
* 549 2742
* 720 2694
= 16583 1
+ 5730 7426
+ 16237 16235
= 16586 1
+ 2472 7426
+ 16379 16235
= 16589 16387
refl 16588
law 16591
subst 16590 7426 15993 16548 16592
+ 1 16235
= 16586 16594
refl 16585
law 16596
subst 16595 5730 2472 16419 16597
subst 16587 16588 16557 16593 16598
* 720 25
+ 16237 5783
= 16600 16601
spec 16316 5 16317
spec 16602 127 16603
subst 16584 16585 16557 16599 16604
= 16220 5783
refl 16227
law 16607
subst 16606 150 2742 4540 16608
subst 16581 16582 16557 16605 16609
refl 16228
law 16611
subst 16580 16227 16557 16610 16612
subst 16233 16558 16492 16579 16613
subst 16233 16492 16234 16556 16614
subst 16233 16234 16230 16490 16615
mp 16231 16232 16616
intro 16617
mp 16225 16226 16618
intro 16619
mp 16219 3102 16620
intro 16621
gen 16622
mp 15892 3102 16623
intro 16624
dne 16625
mp 16210 3102 16626
intro 16627
gen 16628
mp 15895 3102 16629
intro 16630
dne 16631
mp 6597 3102 16632
intro 16633
gen 16634
mp 1592 3102 16635
intro 16636
dne 16637
mp 6590 3102 16638
intro 16639
gen 16640
mp 1595 3102 16641
intro 16642
dne 16643
intro 16644
intro 16645
gen 16646
gen 16647
gen 16648
gen 16649
mp 1618 16203 16650
intro 16651
+ 127 161
= 1620 16653
imp 16654 89
all 16655
imp 16656 89
= 1620 161
imp 16658 89
all 16659
imp 16660 89
= 1588 3827
imp 16662 89
all 16663
imp 16664 89
= 1588 142
imp 16666 89
all 16667
imp 16668 89
imp 16665 16669
imp 6990 16670
= 2819 18
imp 16672 89
all 16673
imp 16674 89
imp 16675 8864
imp 7031 16676
all 16677
spec 1572 127 3102
spec 16678 17 16679
spec 16671 163 16680
= 163 163
spec 16659 5 3102
refl 163
law 16684
mp 16682 16683 16685
intro 16686
mp 16661 16681 16687
= 268 1574
spec 16655 1 3102
= 1 16653
refl 1574
law 16692
subst 16691 1574 1575 3102 16693
+ 0 761
= 1 16695
= 16695 1
+ 0 2532
spec 3 2532 3102
= 16695 2
refl 1575
law 16701
subst 16700 268 2532 14718 16702
subst 16697 16698 2532 16699 16703
subst 16696 1575 2532 16704 16702
subst 11517 2532 1575 16705 14718
subst 11517 1575 1574 16694 16706
mp 16689 16690 16707
intro 16708
mp 16657 16688 16709
mp 1645 3102 16710
intro 16711
gen 16712
mp 1578 3102 16713
intro 16714
dne 16715
mp 272 3102 16716
intro 16717
gen 16718
mp 1581 3102 16719
intro 16720
dne 16721
intro 16722
gen 16723
gen 16724
mp 1585 16652 16725
intro 16726
= 268 6803
imp 16728 89
all 16729
imp 16730 89
= 1620 18
imp 16732 89
all 16733
imp 16734 89
imp 16735 5818
imp 10130 16736
= 1588 18
imp 16738 89
all 16739
imp 16740 89
imp 16741 6990
imp 8834 16742
all 16743
spec 1567 17 3102
spec 16744 1 16745
spec 16737 5 16746
mp 1154 16747 3102
spec 6755 1 10913
subst 5818 8 13 16749 3102
mp 16731 16748 16750
intro 16751
intro 16752
gen 16753
gen 16754
gen 16755
mp 1573 16727 16756
intro 16757
= 1620 2715
imp 16759 89
all 16760
= 1588 127
imp 16762 89
all 16763
imp 16764 89
+ 7163 1
= 16766 142
imp 16767 89
all 16768
imp 16769 89
spec 102 142 3102
subst 7031 0 17 5482 16771
intro 16772
= 128 0
imp 16774 89
all 16775
imp 16776 89
spec 1480 17 3102
+ 0 142
= 6906 16779
imp 16780 89
all 16781
imp 16782 89
+ 0 5
= 7305 16784
imp 16785 89
all 16786
imp 16787 89
= 143 0
imp 16789 89
all 16790
imp 16791 89
imp 16788 16792
+ 505 1
= 16794 18
imp 16795 89
all 16796
imp 16797 89
= 3114 17
imp 16799 89
all 16800
imp 16801 89
imp 16798 16802
all 16803
spec 181 17 3102
spec 16804 0 16805
spec 16793 127 16806
= 16766 16779
imp 16808 89
all 16809
imp 16810 89
= 6906 7163
imp 16812 89
all 16813
imp 16814 89
+ 394 142
= 6920 16816
imp 16817 89
all 16818
imp 16819 89
+ 16816 1
= 16821 5
imp 16822 89
all 16823
imp 16824 89
imp 16825 6932
imp 16820 16826
+ 0 127
spec 6947 2715 6948
spec 16827 16828 16829
= 2696 2715
= 6905 1
imp 16832 6932
spec 125 2696 3102
spec 16833 2715 16834
= 1 7163
spec 4538 17 4539
refl 2715
law 16838
subst 16836 2715 2696 16837 16839
mp 16831 16835 16840
mp 16815 16830 16841
= 143 16779
imp 16843 89
all 16844
imp 16845 89
= 16821 394
imp 16847 89
all 16848
imp 16849 89
imp 4346 16825
imp 16850 16851
+ 542 394
+ 16853 1
= 16854 17
imp 16855 89
all 16856
imp 16857 89
= 16854 5
imp 16859 89
all 16860
imp 16861 89
imp 123 16862
imp 16858 16863
all 16864
spec 140 2715 3102
spec 16865 127 16866
spec 16852 16828 16867
mp 16770 16868 3102
= 127 16828
imp 5965 4346
spec 125 127 3102
spec 16871 16828 16872
= 1 16779
spec 3 127 3102
refl 16828
law 16876
subst 16874 16828 127 16875 16877
mp 16870 16873 16878
mp 16846 16869 16879
mp 16811 16842 16880
mp 16783 16807 16881
mp 16777 16778 16882
mp 780 16773 16883
intro 16884
= 4838 142
imp 16886 89
all 16887
imp 16888 89
= 16766 1586
imp 16890 89
all 16891
imp 16892 89
= 16821 5200
imp 16894 89
all 16895
imp 16896 89
= 5201 5
imp 16898 89
all 16899
imp 16900 89
imp 16901 16825
imp 16897 16902
spec 16865 1620 16866
spec 16903 127 16904
= 2715 1620
= 7163 1
imp 16907 16825
spec 125 2715 3102
spec 16908 1620 16909
= 1 1586
refl 1620
law 16912
subst 16911 1620 2715 3102 16913
mp 16906 16910 16914
mp 16893 16905 16915
= 15248 142
imp 16917 89
all 16918
imp 16919 89
= 4838 5955
imp 16921 89
all 16922
imp 16923 89
= 5201 5975
imp 16925 89
all 16926
imp 16927 89
+ 5975 1
= 16929 5
imp 16930 89
all 16931
imp 16932 89
imp 16933 16901
imp 16928 16934
+ 7426 1
= 16936 17
imp 16937 89
all 16938
imp 16939 89
= 16936 5
imp 16941 89
all 16942
imp 16943 89
imp 123 16944
imp 16940 16945
all 16946
spec 140 1620 3102
spec 16947 761 16948
spec 16935 127 16949
= 5201 2817
imp 16951 89
all 16952
imp 16953 89
imp 123 16954
imp 3164 16955
= 4296 549
imp 16957 89
all 16958
imp 16959 89
+ 16082 1
= 16961 5730
imp 16962 89
all 16963
imp 16964 89
imp 123 16965
imp 16960 16966
all 16967
= 4326 127
imp 16969 89
all 16970
imp 16971 89
+ 16237 1
= 16973 163
imp 16974 89
all 16975
imp 16976 89
imp 123 16977
imp 16972 16978
all 16979
all 16980
spec 172 142 3102
spec 16981 142 16982
spec 16968 1 16983
spec 16956 5 16984
spec 107 142 3102
mp 3118 16985 16986
imp 302 294
spec 221 5 3102
spec 16988 1 16989
mp 215 16990 3102
mp 219 16987 16991
mp 16924 16950 16992
= 761 127
= 5955 1
imp 16995 16933
spec 125 761 3102
spec 16996 127 16997
mp 16994 16998 3102
mp 16920 16993 16999
mp 16889 16916 17000
mp 16770 16885 17001
mp 16765 3102 17002
intro 17003
= 2819 142
imp 17005 89
all 17006
imp 17007 89
spec 17006 1 3102
= 6774 7163
+ 1 2817
= 17011 4537
= 2817 142
imp 17012 17013
+ 1 16082
= 17015 13
= 16082 5
imp 17016 17017
all 17018
spec 46 1588 3102
spec 17019 127 17020
spec 17014 142 17021
= 2818 1
+ 5955 1588
+ 5975 2817
= 17025 1
* 394 25
* 542 150
= 17028 1
= 17028 2819
refl 17027
law 17031
subst 17030 25 5 3102 17032
subst 17029 1586 7163 3102 17033
= 1 17028
* 542 128
+ 5975 2819
= 17036 17037
* 549 8
+ 5730 5732
= 17039 17040
all 17041
spec 74 394 3102
spec 17042 17 17043
spec 17038 1 17044
subst 17035 17027 17024 17045 17032
subst 17026 17027 7163 17034 17046
= 2818 17011
= 1 5975
refl 5955
law 17050
subst 17049 5955 142 3102 17051
refl 6774
law 17053
subst 17048 142 5955 17052 17054
subst 17023 17024 7163 17047 17055
mp 17010 17022 17056
mp 16762 17009 17057
intro 17058
mp 17008 3102 17059
intro 17060
gen 17061
mp 122 3102 17062
intro 17063
dne 17064
mp 16765 3102 17065
intro 17066
mp 215 17004 17067
intro 17068
dne 17069
mp 16765 3102 17070
intro 17071
gen 17072
mp 16761 3102 17073
intro 17074
dne 17075
mp 10130 3102 17076
intro 17077
gen 17078
mp 271 3102 17079
intro 17080
dne 17081
intro 17082
intro 17083
gen 17084
gen 17085
gen 17086
mp 1568 16758 17087
intro 17088
mp 1543 3102 3102
intro 17090
intro 17091
mp 1545 3102 17092
intro 17093
dne 17094
mp 1542 17095 11950
intro 17096
dne 17097
mp 298 3102 17098
mp 1545 3102 15710
intro 17100
dne 17101
mp 446 3102 17102
imp 527 446
imp 398 17104
all 17105
imp 17106 89
imp 2876 17107
imp 17108 89
imp 17109 89
imp 9859 17110
mp 17109 3102 3102
intro 17112
intro 17113
mp 17111 3102 17114
intro 17115
dne 17116
mp 17106 3102 3102
intro 17118
intro 17119
mp 17108 17117 17120
intro 17121
dne 17122
spec 17105 1 17123
mp 527 17124 3102
mp 446 17125 3102
intro 17126
intro 17127
gen 17128
mp 1549 17103 17129
intro 17130
mp 1552 17099 17131
intro 17132
intro 17133
gen 17134
gen 17135
gen 17136
mp 1559 17089 17137
intro 17138
imp 1514 89
all 17140
imp 17141 89
imp 15244 89
all 17143
imp 17144 89
spec 17143 1 3102
imp 791 15244
imp 766 15271
all 17148
imp 15363 15297
all 17150
all 17151
spec 1518 127 3102
spec 17152 17 17153
spec 17149 5 17154
spec 17147 1 17155
mp 822 17156 3102
mp 1514 17146 17157
intro 17158
mp 17145 3102 17159
intro 17160
gen 17161
mp 1493 3102 17162
intro 17163
dne 17164
mp 17142 3102 17165
intro 17166
gen 17167
mp 1496 15518 17168
intro 17169
dne 17170
mp 1535 3102 17171
intro 17172
= 5 5
imp 206 17174
+ 59 17
= 17176 17
imp 17177 89
all 17178
imp 17179 89
imp 17180 89
imp 201 17181
imp 17182 89
imp 259 17183
imp 17184 89
imp 17175 17185
imp 17186 89
spec 1533 5 3102
intro 5178
mp 17175 3102 17189
mp 17184 17190 15574
intro 17191
mp 17187 17188 17192
intro 17193
mp 1535 3102 17194
intro 17195
mp 207 17173 17196
intro 17197
dne 17198
gen 17199
gen 17200
mp 1537 17139 17201
intro 17202
= 246 183
imp 17204 89
all 17205
imp 17206 89
imp 201 259
imp 17207 17208
spec 10073 208 10074
spec 17209 17 17210
imp 112 250
spec 190 0 3102
spec 17212 1 17213
mp 112 17214 9713
mp 250 17211 17215
mp 821 3102 14908
intro 17217
dne 17218
mp 453 17216 17219
mp 523 5478 17220
mp 4807 17221 5482
intro 17222
dne 17223
intro 17224
mp 1502 3102 17225
mp 453 3102 17219
spec 1505 5 3102
mp 821 3102 15378
intro 17229
dne 17230
mp 819 17228 17231
intro 17232
mp 1507 17227 17233
intro 17234
intro 17235
mp 1511 17226 17236
intro 17237
intro 17238
gen 17239
gen 17240
gen 17241
gen 17242
mp 1519 17203 17243
intro 17244
spec 367 1 3102
mp 259 17246 3102
imp 807 89
all 17248
imp 17249 89
imp 15186 89
all 17251
imp 17252 89
subst 1399 5 208 3102 5178
+ 2245 5
= 17255 142
imp 17256 89
all 17257
imp 17258 89
imp 17259 89
imp 9777 17260
imp 17261 89
imp 17262 89
all 17263
spec 330 1 3102
spec 329 17 17265
+ 10473 1
= 17267 394
imp 17268 89
imp 13594 17269
imp 17270 89
imp 17271 89
all 17272
imp 17273 89
imp 17274 89
all 17275
imp 17276 89
+ 598 1
= 17278 542
imp 17279 89
imp 2597 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
imp 17285 89
all 17286
imp 17287 89
spec 17286 1 3102
imp 616 17257
imp 17290 89
spec 17272 5 3102
mp 616 3102 3102
mp 17256 17293 3102
intro 17294
mp 17291 17292 17295
intro 17296
mp 17274 17289 17297
intro 17298
mp 17288 3102 17299
intro 17300
gen 17301
mp 17258 3102 17302
intro 17303
dne 17304
intro 17305
mp 17259 3102 3102
intro 17307
intro 17308
mp 17261 3102 17309
intro 17310
dne 17311
mp 17259 17306 17312
intro 17313
mp 9777 3102 3102
intro 17315
intro 17316
mp 17261 3102 17317
intro 17318
dne 17319
mp 9777 17314 17320
intro 17321
mp 17262 17322 3102
mp 17277 3102 17323
intro 17324
gen 17325
mp 17264 17266 17326
intro 17327
dne 17328
subst 17253 208 5 17254 17329
mp 17250 3102 17330
intro 17331
gen 17332
mp 211 17247 17333
intro 17334
dne 17335
intro 17336
gen 17337
gen 17338
mp 1500 17245 17339
intro 17340
mp 102 3102 9952
mp 92 3102 12008
intro 3102
intro 17344
gen 17345
mp 1484 17343 17346
intro 17347
mp 1487 17342 17348
intro 17349
gen 17350
mp 1491 17341 17351
intro 17352
spec 229 1 3102
spec 228 0 17354
mp 1479 17355 3102
mp 112 17356 9713
intro 17357
gen 17358
mp 1481 17353 17359
intro 17360
intro 7607
gen 17362
mp 1476 17361 17363
intro 17364
spec 1466 1 3102
spec 1465 51 17366
mp 1471 17367 3102
mp 97 17368 14267
intro 17369
gen 17370
mp 1473 17365 17371
intro 17372
imp 207 136
imp 1154 17374
spec 1347 5 3102
spec 17375 1 17376
mp 944 17377 3102
mp 207 17378 3102
mp 123 6714 17379
mp 1340 9784 3102
mp 219 17380 17381
mp 119 3102 17382
intro 17383
subst 119 0 5 9788 3102
intro 17385
= 48 17
imp 17387 89
all 17388
imp 17389 89
spec 1338 5 3102
subst 446 1 0 3102 3102
mp 17390 17391 17392
mp 781 17386 17393
subst 1205 1 5 17394 3424
mp 119 3102 17395
intro 17396
mp 207 17384 17397
intro 17398
dne 17399
mp 119 3102 17400
intro 17401
subst 768 0 1 7069 3102
intro 17403
spec 1338 1 3102
subst 298 5 0 3102 3102
mp 1337 17405 17406
mp 206 17404 17407
mp 119 3102 17408
intro 17409
mp 1340 17402 17410
intro 17411
dne 17412
intro 17413
intro 17414
gen 17415
gen 17416
mp 1467 17373 17417
intro 17418
spec 1453 1 3102
mp 1450 3102 3102
intro 17421
intro 17422
mp 1452 17420 17423
intro 17424
dne 17425
imp 453 11936
imp 1120 17427
spec 17428 1 3102
mp 1120 17429 3102
mp 409 17430 3102
mp 446 17431 9919
intro 17432
intro 17433
intro 17434
gen 17435
mp 1445 7594 17436
intro 17437
mp 1448 17426 17438
intro 17439
mp 1417 3102 3102
intro 17441
intro 17442
mp 1456 3102 17443
intro 17444
dne 17445
mp 1417 17440 17446
intro 17447
mp 1456 3102 11950
intro 17449
dne 17450
mp 298 17448 17451
intro 17452
mp 1457 3102 3102
intro 17454
intro 17455
mp 1459 3102 17456
intro 17457
dne 17458
mp 1457 17453 17459
intro 17460
mp 1459 3102 7596
intro 17462
dne 17463
mp 1120 17461 17464
intro 17465
mp 1460 17466 3102
intro 17467
gen 17468
gen 17469
mp 1463 17419 17470
intro 17471
mp 1120 3102 7599
spec 1225 1 3102
spec 1224 5 17474
mp 298 17475 3102
mp 1120 17476 3102
mp 409 17477 3102
mp 1405 17478 3102
intro 17479
intro 17480
intro 17481
gen 17482
mp 1445 17473 17483
intro 17484
intro 17485
mp 1449 3102 17486
mp 1120 11912 3102
mp 1212 17488 3102
spec 1429 1 3102
mp 1120 17490 3102
mp 409 17491 3102
mp 298 17492 3102
intro 17493
mp 409 17494 11974
intro 17495
mp 1120 17496 11979
intro 17497
mp 1351 17498 11987
intro 17499
mp 298 17500 11992
intro 17501
mp 1354 17502 3102
mp 89 3102 17503
intro 17504
gen 17505
mp 1356 17489 17506
intro 17507
dne 17508
intro 17509
dne 17510
intro 17511
mp 1445 3102 3102
intro 17513
intro 17514
mp 1447 3102 17515
intro 17516
dne 17517
mp 1445 17512 17518
intro 17519
mp 1447 3102 7596
intro 17521
dne 17522
mp 1120 17520 17523
intro 17524
mp 1448 17525 3102
intro 17526
mp 1450 17487 17527
intro 17528
gen 17529
mp 1454 17472 17530
intro 17531
mp 1427 3102 8285
spec 1224 17 17474
mp 446 17534 3102
mp 1120 17535 3102
mp 453 17536 3102
all 17428
= 695 1361
imp 17539 89
all 17540
imp 17541 89
= 592 369
imp 17543 89
all 17544
imp 17545 89
imp 398 89
imp 409 17547
imp 1120 17548
all 17549
imp 17550 8816
imp 17546 17551
imp 1120 17552
imp 8810 17553
spec 1422 17 3102
spec 17554 5 17555
mp 1861 17556 3102
mp 1221 17557 3102
mp 17542 17558 3102
mp 17538 17559 3102
mp 1867 17537 17560
intro 17561
intro 17562
intro 17563
gen 17564
mp 1430 17533 17565
intro 17566
mp 1433 8274 17567
intro 17568
intro 17569
intro 17570
intro 17571
intro 17572
gen 17573
gen 17574
mp 1442 17532 17575
intro 17576
mp 1120 10078 3102
mp 259 17246 17578
imp 219 11936
imp 1120 17580
all 17581
= 592 1243
imp 17583 89
all 17584
imp 17585 89
imp 219 17547
imp 1120 17587
all 17588
imp 17589 8816
imp 17586 17590
imp 8810 17591
spec 1409 17 3102
spec 17592 1 17593
mp 1861 17594 3102
subst 17546 5 208 3102 3102
mp 1374 17595 17596
imp 786 17547
imp 1120 17598
spec 17599 1 3102
mp 1120 17600 3102
subst 1501 17 6 3102 5481
mp 219 9782 3102
subst 201 6 17 17602 17603
mp 453 17601 17604
intro 17605
intro 17606
gen 17607
mp 17582 17597 17608
mp 1867 3102 17609
intro 17610
gen 17611
mp 211 17579 17612
intro 17613
dne 17614
intro 17615
intro 17616
intro 17617
intro 17618
gen 17619
gen 17620
mp 1423 17577 17621
intro 17622
= 1249 142
imp 17624 89
all 17625
imp 17626 89
imp 17586 89
imp 17627 17628
imp 17629 89
imp 17630 123
all 17631
imp 17632 1170
imp 1120 17633
all 17634
imp 17635 89
imp 1221 17636
imp 17637 89
imp 1405 17638
imp 17638 1405
imp 17640 89
imp 17639 17641
spec 1394 5 3102
mp 17640 3102 3102
intro 17644
intro 17645
mp 17642 17643 17646
intro 17647
dne 17648
imp 294 11936
imp 1120 17650
spec 17651 1 3102
mp 1120 17652 3102
imp 6741 89
imp 17654 294
spec 1162 5 3102
spec 17655 1 17656
imp 17630 89
all 17658
spec 1289 17 3102
= 592 142
imp 17661 89
all 17662
imp 17663 89
spec 196 127 3102
* 313 313
+ 17666 1
= 17667 142
imp 17668 89
all 17669
imp 17670 89
= 592 17666
imp 17672 89
all 17673
imp 17674 89
* 591 591
= 2983 17676
imp 17677 89
all 17678
imp 17679 89
+ 17676 1
= 17681 5
imp 17682 89
all 17683
imp 17684 89
imp 17685 3580
imp 17680 17686
= 3705 17
imp 17688 89
all 17689
imp 17690 89
imp 123 8471
imp 17691 17692
all 17693
* 183 183
spec 140 313 3102
spec 17694 17695 17696
spec 17687 127 17697
mp 17675 17698 3102
= 17667 369
imp 17700 89
all 17701
imp 17702 89
= 17681 1361
imp 17704 89
all 17705
imp 17706 89
= 1362 5
imp 17708 89
all 17709
imp 17710 89
imp 17711 17685
imp 17707 17712
* 593 593
+ 17714 1
= 17715 17
imp 17716 89
all 17717
imp 17718 89
= 17715 5
imp 17720 89
all 17721
imp 17722 89
imp 123 17723
imp 17719 17724
all 17725
* 1 1
spec 140 17695 3102
spec 17726 17727 17728
spec 17713 127 17729
= 17681 69
imp 17731 89
all 17732
imp 17733 89
imp 3152 17734
imp 6747 17735
+ 9107 1
= 17737 163
imp 17738 89
all 17739
imp 17740 89
imp 123 17741
imp 4568 17742
all 17743
= 3705 127
imp 17745 89
all 17746
imp 17747 89
* 2097 17
+ 17749 1
= 17750 163
imp 17751 89
all 17752
imp 17753 89
imp 123 17754
imp 17748 17755
all 17756
all 17757
spec 172 183 3102
spec 17758 1 17759
spec 17744 183 17760
spec 17736 1 17761
imp 136 3152
imp 1294 17763
spec 3583 5 3584
spec 17764 1 17765
mp 3081 17766 3102
= 1249 394
imp 17768 89
all 17769
imp 17770 89
= 2983 1243
imp 17772 89
all 17773
imp 17774 89
imp 17775 89
imp 17771 17776
imp 17777 89
imp 17778 136
spec 17779 1 3102
mp 17630 17780 3102
mp 123 17767 17781
mp 6741 17762 17782
mp 6741 17783 17782
mp 17703 17730 17784
mp 17627 3102 3102
intro 17786
intro 17787
mp 17629 3102 17788
intro 17789
dne 17790
mp 17627 17785 17791
mp 17671 17699 17792
mp 17664 17665 17793
mp 89 3102 17794
intro 17795
gen 17796
mp 17659 17660 17797
intro 17798
dne 17799
intro 17800
mp 1160 17657 17801
mp 219 17653 17802
mp 446 17803 3102
intro 17804
intro 17805
intro 17806
gen 17807
mp 17635 8274 17808
intro 17809
mp 17638 17649 17810
intro 17811
intro 17812
intro 17813
gen 17814
gen 17815
mp 1410 17623 17816
intro 17817
imp 1377 89
all 17819
spec 1289 5 3102
imp 6741 1212
imp 1861 17822
imp 1154 17823
spec 1225 5 3102
spec 17824 17 17825
mp 2876 17826 3102
mp 1221 17827 3102
= 695 183
imp 17829 89
all 17830
imp 17831 89
imp 201 6741
imp 17832 17833
spec 6750 208 6751
spec 17834 17 17835
imp 136 12047
spec 190 5 3102
spec 17837 1 17838
imp 17630 136
spec 17840 1 3102
mp 1377 17841 3102
mp 123 17839 17842
mp 188 17836 17843
imp 17630 786
spec 1319 17 3102
mp 1861 3102 3102
intro 17847
intro 17848
mp 1866 3102 17849
intro 17850
dne 17851
mp 1861 17846 17852
spec 17845 1 17853
mp 1377 17854 3102
mp 453 17844 17855
mp 2064 17828 17856
mp 1867 17857 3102
mp 89 3102 17858
intro 17859
gen 17860
mp 17820 17821 17861
intro 17862
dne 17863
intro 17864
intro 17865
intro 17866
gen 17867
mp 1386 17473 17868
intro 17869
intro 17870
mp 1390 3102 17871
imp 17778 123
all 17873
imp 17874 11936
imp 1120 17875
spec 17876 1 3102
spec 1342 17 9908
= 64 17
spec 444 5 3102
subst 13784 59 17 3102 14064
mp 17879 17880 17881
intro 17882
mp 446 17878 17883
spec 10070 17 10075
mp 10068 17885 10077
mp 1861 17886 3102
mp 523 5478 17887
mp 4807 17888 5482
intro 17889
mp 1760 17884 17890
mp 206 17891 9715
intro 17892
mp 4810 9714 17893
mp 259 11916 17894
imp 6741 769
spec 204 5 3102
spec 17896 17 17897
mp 2064 17898 3102
spec 53 5 3102
subst 1424 51 1 7601 17900
subst 9840 59 5 17901 9842
subst 768 59 17 3102 17902
mp 1714 17899 17903
intro 17904
mp 1203 17905 11918
intro 17906
mp 7590 17895 17907
mp 1120 17877 17908
= 1362 142
imp 17910 89
all 17911
imp 17912 89
* 127 127
+ 17914 1
= 17915 394
imp 17916 89
all 17917
imp 17918 89
imp 17919 17779
= 1362 542
imp 17921 89
all 17922
imp 17923 89
= 1249 542
imp 17925 89
all 17926
imp 17927 89
= 3705 1243
imp 17929 89
all 17930
imp 17931 89
imp 17932 89
imp 17928 17933
imp 17934 89
imp 17935 123
imp 17924 17936
all 17937
spec 1381 127 3102
spec 17938 5 17939
spec 17920 1 17940
all 789
imp 17942 89
= 1362 378
imp 17944 89
all 17945
imp 17946 89
= 17915 751
imp 17948 89
all 17949
imp 17950 89
= 4952 5
imp 17952 89
all 17953
imp 17954 89
= 17915 5
imp 17956 89
all 17957
imp 17958 89
imp 17955 17959
imp 17951 17960
* 142 142
+ 17962 1
= 17963 17
imp 17964 89
all 17965
imp 17966 89
= 17963 5
imp 17968 89
all 17969
imp 17970 89
imp 123 17971
imp 17967 17972
all 17973
spec 140 369 3102
spec 17974 69 17975
spec 17961 127 17976
= 128 142
imp 17978 89
all 17979
imp 17980 89
= 17915 761
imp 17982 89
all 17983
imp 17984 89
imp 136 17985
imp 17981 17986
= 143 394
imp 17988 89
all 17989
imp 17990 89
= 162 1586
imp 17992 89
all 17993
imp 17994 89
imp 123 17995
imp 17991 17996
all 17997
= 3114 127
imp 17999 89
all 18000
imp 18001 89
= 15248 163
imp 18003 89
all 18004
imp 18005 89
imp 123 18006
imp 18002 18007
all 18008
all 18009
spec 172 5 3102
spec 18010 17 18011
spec 17998 5 18012
spec 17987 5 18013
imp 132 89
imp 665 89
imp 18016 393
spec 221 17 3102
spec 18017 5 18018
mp 18015 18019 3102
mp 405 18014 18020
mp 8246 18021 8261
mp 17947 17977 18022
= 69 127
imp 15387 17955
spec 125 69 3102
spec 18025 127 18026
mp 18024 18027 3102
mp 17943 18023 18028
mp 17913 17941 18029
mp 17630 18030 3102
intro 18031
gen 18032
mp 17632 17909 18033
mp 446 18034 17883
mp 89 3102 18035
intro 18036
all 17840
spec 17876 5 3102
mp 1221 18039 3102
= 17915 142
imp 18041 89
all 18042
imp 18043 89
= 17963 394
imp 18045 89
all 18046
imp 18047 89
imp 17778 665
imp 18048 18049
spec 17938 17 17939
spec 18050 1 18051
= 17915 378
imp 18053 89
all 18054
imp 18055 89
= 17963 751
imp 18057 89
all 18058
imp 18059 89
imp 17955 17971
imp 18060 18061
* 394 394
+ 18063 1
= 18064 17
imp 18065 89
all 18066
imp 18067 89
= 18064 5
imp 18069 89
all 18070
imp 18071 89
imp 123 18072
imp 18068 18073
all 18074
spec 140 1361 3102
spec 18075 69 18076
spec 18062 127 18077
= 17963 761
imp 18079 89
all 18080
imp 18081 89
imp 665 18082
imp 3113 18083
= 15248 1586
imp 18085 89
all 18086
imp 18087 89
imp 123 18088
imp 3118 18089
all 18090
= 5201 163
imp 18092 89
all 18093
imp 18094 89
imp 123 18095
imp 6972 18096
all 18097
all 18098
spec 172 17 3102
spec 18099 17 18100
spec 18091 17 18101
spec 18084 5 18102
mp 6954 18103 6985
mp 132 18104 3102
mp 18056 18078 18105
mp 17943 18106 18028
mp 18044 18052 18107
mp 17630 18108 3102
intro 18109
gen 18110
mp 18038 18040 18111
mp 2876 18112 3102
mp 89 3102 18113
intro 18114
mp 215 18037 18115
intro 18116
dne 18117
mp 89 3102 18118
intro 18119
gen 18120
mp 297 3102 18121
intro 18122
dne 18123
intro 18124
mp 409 18125 11974
intro 18126
mp 1120 18127 11979
intro 18128
mp 1351 18129 11987
intro 18130
mp 298 18131 11992
intro 18132
mp 1354 18133 3102
mp 89 3102 18134
intro 18135
gen 18136
mp 1356 17489 18137
intro 18138
dne 18139
intro 18140
dne 18141
intro 18142
mp 1386 3102 3102
intro 18144
intro 18145
mp 1388 3102 18146
intro 18147
dne 18148
mp 1386 18143 18149
intro 18150
mp 1388 3102 7596
intro 18152
dne 18153
mp 1120 18151 18154
intro 18155
mp 1389 18156 3102
intro 18157
mp 1391 17872 18158
intro 18159
gen 18160
mp 1395 17818 18161
intro 18162
spec 1162 1 3102
spec 1161 5 18164
+ 1243 1
= 18166 127
imp 18167 89
all 18168
imp 18169 89
= 592 17695
imp 18171 89
all 18172
imp 18173 89
+ 17695 1
= 18175 5
imp 18176 89
all 18177
imp 18178 89
imp 18179 3152
imp 18174 18180
* 208 208
spec 3583 18182 3584
spec 18181 17 18183
mp 1374 3102 3102
intro 18185
intro 18186
mp 1376 3102 18187
intro 18188
dne 18189
mp 1374 18184 18190
= 18166 1361
imp 18192 89
all 18193
imp 18194 89
= 18175 17914
imp 18196 89
all 18197
imp 18198 89
imp 17959 18179
imp 18199 18200
= 17667 17
imp 18202 89
all 18203
imp 18204 89
= 17667 5
imp 18206 89
all 18207
imp 18208 89
imp 123 18209
imp 18205 18210
all 18211
spec 140 18182 3102
spec 18212 369 18213
spec 18201 17 18214
= 18175 163
imp 18216 89
all 18217
imp 18218 89
imp 201 18219
imp 2064 18220
+ 12413 1
= 18222 761
imp 18223 89
all 18224
imp 18225 89
imp 123 18226
imp 5634 18227
all 18228
* 591 17
+ 18230 1
= 18231 163
imp 18232 89
all 18233
imp 18234 89
imp 123 18235
imp 1294 18236
all 18237
all 18238
spec 172 208 3102
spec 18239 5 18240
spec 18229 208 18241
spec 18221 5 18242
mp 409 18243 3102
mp 409 18244 3102
mp 18195 18215 18245
mp 1366 18246 3102
mp 18170 18191 18247
mp 3561 3562 18248
intro 18249
mp 1349 18165 18250
intro 18251
intro 18252
gen 18253
gen 18254
gen 18255
mp 1382 18163 18256
intro 18257
spec 1332 1 3102
mp 1120 18259 3102
mp 1212 18260 3102
imp 453 89
imp 1120 18262
imp 18263 89
imp 18264 89
imp 446 18265
imp 18266 89
imp 18267 89
all 18268
imp 18269 89
spec 18268 1 3102
spec 10070 5 10075
mp 10068 18272 10077
mp 1221 18273 3102
mp 255 9786 18274
mp 9785 18275 9788
intro 18276
mp 1340 9910 18277
mp 206 18278 9715
intro 18279
mp 4810 9714 18280
mp 259 11916 18281
mp 7590 18282 11920
mp 1120 3102 18283
spec 225 1 3102
spec 224 5 18285
mp 1340 9784 18277
mp 219 18286 18287
mp 1321 18288 3102
mp 409 18284 18289
intro 18290
mp 1351 11948 18291
intro 18292
mp 1354 18271 18293
intro 18294
intro 18295
mp 1321 3102 3102
intro 18297
intro 18298
mp 1323 3102 18299
intro 18300
dne 18301
mp 1321 18296 18302
intro 18303
mp 1204 3102 3102
intro 18305
intro 18306
mp 1323 3102 18307
intro 18308
dne 18309
mp 1204 18304 18310
intro 18311
mp 1324 3102 3102
intro 18313
intro 18314
mp 1326 3102 18315
intro 18316
dne 18317
mp 1324 18312 18318
intro 18319
mp 1326 3102 11950
intro 18321
dne 18322
mp 298 18320 18323
intro 18324
mp 1327 18325 3102
mp 18270 3102 18326
intro 18327
gen 18328
mp 1329 18261 18329
intro 18330
dne 18331
intro 18332
intro 18333
gen 18334
mp 1360 18258 18335
intro 18336
all 829
imp 18338 89
= 128 163
imp 18340 89
all 18341
imp 18342 89
= 143 161
imp 18344 89
all 18345
imp 18346 89
= 162 5
imp 18348 89
all 18349
imp 18350 89
imp 18351 665
imp 18347 18352
imp 123 4346
imp 16802 18354
all 18355
spec 140 17 3102
spec 18356 70 18357
spec 18353 5 18358
= 143 761
imp 18360 89
all 18361
imp 18362 89
imp 259 18363
spec 289 17 3102
spec 18364 1 18365
mp 259 18366 9718
mp 18343 18359 18367
imp 15854 18351
spec 125 70 3102
spec 18369 5 18370
mp 839 18371 3102
mp 18339 18368 18372
intro 18373
= 163 268
subst 18375 1 0 3102 14243
subst 15854 5902 0 15216 18376
subst 768 70 0 18377 15867
mp 781 3102 18378
intro 18379
mp 207 18374 18380
mp 132 3102 18381
intro 18382
gen 18383
mp 943 3102 18384
intro 18385
dne 18386
intro 18387
intro 18388
gen 18389
gen 18390
mp 1348 18337 18391
intro 18392
mp 206 3102 17407
intro 18394
intro 18395
intro 18396
gen 18397
gen 18398
mp 1344 18393 18399
intro 18400
= 1 2768
refl 48
law 18403
subst 18402 48 5 3102 18404
subst 768 48 0 6634 18405
mp 781 3102 18406
intro 18407
gen 18408
mp 1336 3102 18409
intro 18410
dne 18411
intro 18412
gen 18413
mp 1339 18401 18414
intro 18415
imp 1399 89
imp 18417 89
imp 1204 18418
imp 18419 89
imp 18420 89
imp 446 18421
imp 18422 89
imp 18423 89
all 18424
imp 18425 89
spec 18424 1 3102
mp 1321 18305 3102
intro 18428
mp 1324 11948 18429
intro 18430
mp 1327 18427 18431
intro 18432
mp 18426 3102 18433
intro 18434
dne 18435
intro 18436
intro 18437
gen 18438
mp 1208 7594 18439
intro 18440
mp 1211 3102 18441
intro 18442
dne 18443
intro 18444
intro 18445
gen 18446
mp 1333 18416 18447
intro 18448
imp 1377 453
imp 1861 18450
spec 1316 5 3102
spec 18451 1 18452
mp 1221 18453 3102
mp 1268 18454 3102
intro 18455
gen 18456
intro 18457
gen 18458
mp 1320 18449 18459
intro 18460
= 1362 17
imp 18462 89
all 18463
imp 18464 89
= 184 1361
imp 18466 89
all 18467
imp 18468 89
= 695 17914
imp 18470 89
all 18471
imp 18472 89
imp 17959 6741
imp 18473 18474
spec 6750 369 6751
spec 18475 5 18476
spec 1312 5 3102
mp 1221 18478 3102
mp 18469 18477 18479
= 1362 369
imp 18481 89
all 18482
imp 18483 89
= 17915 1361
imp 18485 89
all 18486
imp 18487 89
imp 17711 17959
imp 18488 18489
spec 17974 17727 17975
spec 18490 5 18491
= 17915 69
imp 18493 89
all 18494
imp 18495 89
imp 136 18496
imp 132 18497
spec 18010 1 18011
spec 170 5 18499
spec 18498 1 18500
mp 123 18501 3102
mp 123 18502 3102
mp 18484 18492 18503
mp 1261 3102 3102
intro 18505
intro 18506
mp 1267 3102 18507
intro 18508
dne 18509
mp 1261 18504 18510
mp 18465 18480 18511
mp 6830 6831 18512
intro 18513
mp 215 6868 18514
intro 18515
intro 18516
gen 18517
gen 18518
mp 1317 18461 18519
intro 18520
+ 1989 1
= 18522 369
imp 18523 89
all 18524
imp 18525 89
= 7 1989
imp 18527 89
all 18528
imp 18529 89
= 184 9228
imp 18531 89
all 18532
imp 18533 89
+ 9228 1
= 18535 5
imp 18536 89
all 18537
imp 18538 89
imp 18539 201
imp 18534 18540
s 55
spec 6806 18542 6807
spec 18541 17727 18543
= 208 18542
imp 5002 201
spec 125 208 3102
spec 18546 18542 18547
= 1 1989
= 1989 1
= 1989 208
refl 18542
law 18552
subst 18551 55 1 10996 18553
subst 18550 208 5123 5144 18554
subst 18550 5123 246 5125 18555
subst 18549 18542 246 18556 18553
subst 5002 246 18542 18557 5145
mp 18545 18548 18558
mp 18530 18544 18559
= 18535 1361
imp 18561 89
all 18562
imp 18563 89
imp 17711 18539
imp 18564 18565
+ 9605 1
= 18567 17
imp 18568 89
all 18569
imp 18570 89
= 18567 5
imp 18572 89
all 18573
imp 18574 89
imp 123 18575
imp 18571 18576
all 18577
spec 140 18542 3102
spec 18578 17727 18579
spec 18566 17727 18580
= 18535 69
imp 18582 89
all 18583
imp 18584 89
imp 123 18585
imp 255 18586
imp 1221 18587
= 18535 163
imp 18589 89
all 18590
imp 18591 89
imp 123 18592
imp 255 18593
imp 1861 18594
all 18595
all 18596
spec 1306 51 3102
spec 18597 1 18598
spec 18596 1 18599
spec 18588 1 18600
mp 1120 18601 3102
mp 259 18602 17578
spec 107 1 3102
mp 107 18603 18604
mp 18526 18581 18605
= 17727 17727
= 369 1
imp 18608 17711
spec 125 17727 3102
spec 18609 17727 18610
refl 17727
law 18612
mp 18607 18611 18613
mp 1253 18606 18614
mp 18526 18560 18615
intro 18616
gen 18617
mp 1313 18521 18618
intro 18619
= 1296 18230
imp 18621 89
all 18622
imp 18623 89
s 14580
+ 18625 1
= 18626 12290
imp 18627 89
all 18628
imp 18629 89
+ 12290 1
= 18631 5
imp 18632 89
all 18633
imp 18634 89
= 18626 5
imp 18636 89
all 18637
imp 18638 89
imp 18635 18639
imp 18630 18640
* 542 142
s 18642
+ 18643 1
= 18644 17
imp 18645 89
all 18646
imp 18647 89
= 18644 5
imp 18649 89
all 18650
imp 18651 89
imp 123 18652
imp 18648 18653
all 18654
spec 140 7926 3102
spec 18655 10473 18656
spec 18641 70 18657
+ 161 51
+ 18659 1
= 18660 18230
imp 18661 89
all 18662
imp 18663 89
= 1296 18659
imp 18665 89
all 18666
imp 18667 89
+ 14580 51
= 18626 18669
imp 18670 89
all 18671
imp 18672 89
+ 18669 1
= 18674 5
imp 18675 89
all 18676
imp 18677 89
imp 18678 18639
imp 18673 18679
+ 163 51
spec 18655 18681 18656
spec 18680 10473 18682
= 7926 18681
= 1295 1
imp 18685 18639
spec 125 7926 3102
spec 18686 18681 18687
+ 51 8317
= 1 18659
= 18659 1
+ 8317 51
+ 945 1
+ 1 945
= 18693 18694
spec 15 8317 3102
spec 18695 51 18696
= 18659 5123
refl 18681
law 18699
subst 18698 163 8317 14619 18700
subst 18691 18692 18689 18697 18701
subst 18690 18681 18689 18702 18700
+ 945 51
= 1 18704
= 18704 1
+ 8317 0
s 18707
+ 945 0
s 18709
= 18710 208
add0 8317
law 18712
refl 18708
law 18714
subst 18711 18707 8317 18713 18715
addS 8317 0
law 18717
subst 18706 18708 13789 18716 18718
refl 18692
law 18720
subst 18705 18692 13789 18719 18721
= 1295 208
refl 7926
law 18724
subst 18723 163 8317 14619 18725
subst 18685 13789 18692 18722 18726
subst 18685 18692 18689 18697 18727
subst 18685 18689 18681 18703 18728
mp 18684 18688 18729
mp 18668 18683 18730
+ 161 17
+ 18732 1
= 18733 18230
imp 18734 89
all 18735
imp 18736 89
= 18660 18732
imp 18738 89
all 18739
imp 18740 89
+ 14580 127
= 18674 18742
imp 18743 89
all 18744
imp 18745 89
+ 18742 1
= 18747 5
imp 18748 89
all 18749
imp 18750 89
imp 18751 18678
imp 18746 18752
+ 18642 51
+ 18754 1
= 18755 17
imp 18756 89
all 18757
imp 18758 89
= 18755 5
imp 18760 89
all 18761
imp 18762 89
imp 123 18763
imp 18759 18764
all 18765
+ 163 5
spec 140 18681 3102
spec 18766 18767 18768
spec 18753 10473 18769
= 162 161
imp 18771 89
all 18772
imp 18773 89
+ 14580 1
= 18775 14580
imp 18776 89
all 18777
imp 18778 89
+ 14580 5
= 18674 18780
imp 18781 89
all 18782
imp 18783 89
imp 259 18784
imp 18779 18785
+ 18642 1
= 18787 18642
imp 18788 89
all 18789
imp 18790 89
+ 18642 17
+ 18792 1
+ 18642 5
= 18793 18794
imp 18795 89
all 18796
imp 18797 89
imp 123 18798
imp 18791 18799
all 18800
* 549 394
+ 18802 1
= 18803 127
imp 18804 89
all 18805
imp 18806 89
+ 18802 17
+ 18808 1
= 18809 150
imp 18810 89
all 18811
imp 18812 89
imp 123 18813
imp 18807 18814
all 18815
all 18816
spec 159 163 3102
spec 18817 163 18818
spec 18801 51 18819
spec 18786 5 18820
spec 107 163 3102
mp 18774 18821 18822
mp 255 18823 3102
mp 18741 18770 18824
= 18767 10473
= 18732 1
imp 18827 18751
spec 125 18767 3102
spec 18828 10473 18829
+ 5 8317
= 1 18230
= 18230 1
* 5284 5
* 11016 17
= 18835 1
+ 1988 163
+ 9227 161
= 18838 1
+ 5 163
+ 17 161
= 18841 25
refl 18840
law 18843
subst 18842 163 8317 14619 18844
+ 1 161
= 18838 18846
spec 56 5 3102
refl 18837
law 18849
subst 18847 1988 5 18848 18850
subst 18839 18840 18831 18845 18851
* 11016 1
+ 55 1620
= 18853 18854
spec 11007 127 11008
spec 18855 5 18856
subst 18836 18837 18831 18852 18857
= 18230 2591
= 591 1
= 1 10850
= 10850 1
s 7206
= 18863 208
refl 5329
law 18865
subst 18864 5328 127 6642 18866
addS 127 0
law 18868
subst 18862 5329 313 18867 18869
refl 5323
law 18871
subst 18861 5323 313 18870 18872
subst 18860 5323 5284 10853 18873
refl 10473
law 18875
subst 18859 313 5284 18874 18876
subst 18833 18834 18831 18858 18877
subst 18832 10473 18831 18878 18876
+ 8317 5
spec 18695 5 18696
= 18732 42
refl 18767
law 18883
subst 18882 163 8317 14619 18884
subst 18827 18880 18831 18881 18885
subst 18827 18831 10473 18879 18886
mp 18826 18830 18887
mp 18737 18825 18888
mp 18664 18731 18889
mp 18624 18658 18890
= 18631 761
imp 18892 89
all 18893
imp 18894 89
imp 136 18895
imp 4242 18896
= 17750 1586
imp 18898 89
all 18899
imp 18900 89
imp 123 18901
imp 4258 18902
all 18903
* 3852 17
+ 18905 1
= 18906 163
imp 18907 89
all 18908
imp 18909 89
imp 123 18910
imp 4482 18911
all 18912
all 18913
spec 172 313 3102
spec 18914 17 18915
spec 18904 5 18916
spec 18897 1 18917
mp 1294 18918 3102
mp 123 18919 3102
mp 18235 18891 18920
intro 18921
intro 18922
intro 18923
gen 18924
gen 18925
gen 18926
gen 18927
mp 1307 18620 18928
intro 18929
= 1249 183
imp 18931 89
all 18932
imp 18933 89
= 5004 1243
imp 18935 89
all 18936
imp 18937 89
imp 18938 89
imp 18934 18939
imp 18940 89
imp 18941 89
all 18942
imp 18943 89
imp 1289 18944
all 18945
= 1249 0
imp 18947 89
all 18948
imp 18949 89
= 246 1243
imp 18951 89
all 18952
imp 18953 89
imp 18954 89
imp 18950 18955
imp 18956 89
imp 18957 89
all 18958
imp 18959 89
ind 1289
spec 18958 0 3102
mp 1240 18962 3102
intro 18963
mp 18960 18961 18964
= 1249 591
imp 18966 89
all 18967
imp 18968 89
+ 2108 1
= 18970 1243
imp 18971 89
all 18972
imp 18973 89
imp 18974 89
imp 18969 18975
imp 18976 89
imp 18977 89
all 18978
imp 18979 89
imp 1377 18980
spec 1285 5 3102
spec 18981 1 18982
mp 1268 18983 3102
mp 1283 3102 18984
intro 18985
gen 18986
mp 1288 3102 18987
intro 18988
dne 18989
intro 18990
gen 18991
mp 18946 18965 18992
mp 1290 18930 18993
intro 18994
= 18166 183
imp 18996 89
all 18997
imp 18998 89
* 4879 4879
= 5004 19000
imp 19001 89
all 19002
imp 19003 89
imp 19004 89
imp 18999 19005
imp 19006 89
spec 1281 208 3102
* 2010 2010
= 7 19009
imp 19010 89
all 19011
imp 19012 89
imp 19013 89
imp 18179 19014
imp 19015 89
= 8 17695
imp 19017 89
all 19018
imp 19019 89
= 1243 1
imp 19020 19021
imp 18179 19022
spec 229 18182 3102
spec 19023 6 19024
= 1273 5
imp 19026 89
all 19027
imp 19028 89
imp 19029 89
= 8 313
imp 19031 89
all 19032
imp 19033 89
imp 19030 19034
spec 1162 6 3102
spec 19035 18182 19036
mp 18939 19037 3102
mp 18999 19025 19038
mp 1265 3102 3102
intro 19040
intro 19041
mp 1267 3102 19042
intro 19043
dne 19044
mp 1265 19039 19045
spec 1256 208 3102
subst 19016 18182 6 19046 19047
mp 19007 19008 19048
intro 19049
mp 1283 3102 19050
intro 19051
spec 1281 1 3102
imp 136 17711
imp 1366 19054
= 17915 17
imp 19056 89
all 19057
imp 19058 89
imp 123 17959
imp 19059 19060
all 19061
spec 140 17727 3102
spec 19062 5 19063
spec 19055 6 19064
mp 1261 19065 18510
mp 6885 19066 6902
mp 18934 3102 19067
mp 18938 19068 3102
intro 19069
mp 18941 19053 19070
intro 19071
mp 1283 3102 19072
intro 19073
mp 18939 19052 19074
intro 19075
dne 19076
intro 19077
gen 19078
gen 19079
mp 1286 18995 19080
intro 19081
spec 107 17727 3102
mp 1253 3102 19083
spec 1247 1 3102
mp 1247 19084 19085
intro 19086
gen 19087
mp 1257 19082 19088
intro 19089
s 17727
+ 1 1
+ 19091 19092
= 19093 18182
spec 1245 19092 3102
+ 5 5
+ 1241 19096
= 19097 1
+ 1 17727
+ 1 19099
+ 51 19100
= 1 1243
* 246 246
* 5097 5097
= 19104 1
+ 246 19099
spec 12143 1 12144
spec 12142 19099 19107
* 1 246
+ 12167 19109
* 51 5097
* 5 5097
+ 19111 19112
= 19113 1
+ 246 19109
+ 5097 19112
= 19116 12141
= 19112 1
+ 52 17727
+ 11066 369
+ 1 369
= 19120 19121
refl 19119
law 19123
subst 19122 52 1 11084 19124
spec 11091 1 11092
subst 19118 19119 19099 19125 19126
refl 19115
law 19128
subst 19117 19109 19099 19127 19129
+ 1 19112
= 19113 19131
= 19111 1
+ 1233 1988
= 19134 1
+ 51 55
+ 51 1988
= 19137 246
refl 19136
law 19139
subst 19138 55 1 10996 19140
+ 1 1988
= 19134 19142
refl 12168
law 19144
subst 19143 1233 51 12157 19145
subst 19135 19136 246 19141 19146
spec 12169 1 12175
subst 19133 12168 246 19147 19148
refl 19110
law 19150
subst 19132 12167 246 19149 19151
subst 19114 19115 19106 19130 19152
spec 11007 1 11008
spec 11006 246 19154
subst 19105 19110 19106 19153 19155
subst 19105 19106 19101 19108 19156
* 246 208
* 5097 6
= 19159 11004
refl 19158
law 19161
subst 19160 208 246 5145 19162
* 1 6
= 1243 19164
refl 18182
law 19166
subst 19165 208 246 5145 19167
subst 19021 19158 19103 19163 19168
subst 19021 19103 19101 19157 19169
subst 19102 18182 19101 19170 19167
+ 51 17727
+ 19172 19092
+ 51 369
+ 19174 19096
= 19175 1
+ 17727 19092
+ 51 19177
+ 369 19096
+ 51 19179
= 19180 246
= 19179 1
+ 17727 1
+ 1 19183
+ 369 5
+ 5 19185
= 19186 8
= 1249 19121
spec 15 17727 3102
spec 19188 1 19189
refl 19184
law 19191
subst 19187 19183 19099 19190 19192
+ 369 8
+ 5 1249
= 19194 19195
+ 1361 8
+ 5 1362
= 19197 19198
all 19199
spec 34 17727 3102
spec 19200 1 19201
spec 19196 1 19202
subst 19182 19184 19100 19193 19203
refl 19178
law 19205
subst 19181 19177 19100 19204 19206
+ 19174 1
+ 51 1249
= 19208 19209
spec 12143 17727 12144
spec 19210 19092 19211
subst 19176 19178 19101 19207 19212
+ 1 19096
= 19097 19214
= 1241 1
+ 17727 51
spec 19188 51 19189
+ 369 51
= 1 19219
= 19219 1
+ 17727 0
s 19222
+ 369 0
s 19224
= 19225 208
add0 17727
law 19227
refl 19223
law 19229
subst 19226 19222 17727 19228 19230
addS 17727 0
law 19232
subst 19221 19223 19091 19231 19233
refl 19217
law 19235
subst 19220 19217 19091 19234 19236
subst 19216 19217 19172 19218 19237
refl 19093
law 19239
subst 19215 19091 19172 19238 19240
subst 19098 19173 19101 19213 19241
subst 19098 19101 18182 19171 19242
mp 19094 19095 19243
intro 19244
gen 19245
mp 1248 19090 19246
intro 19247
+ 1227 0
= 19249 0
spec 1230 0 3102
= 19249 1
= 19249 5129
mul0 0
law 19254
refl 19249
law 19256
subst 19253 1227 0 19255 19257
subst 19252 5905 0 5907 19258
mp 19250 19251 19259
intro 19260
mp 1232 3102 19261
= 12098 1233
spec 1235 0 3102
= 12098 1
= 1 1233
refl 1233
law 19267
subst 19266 1233 51 12157 19268
subst 19265 51 1233 19269 12102
mp 19263 19264 19270
intro 19271
mp 1237 19262 19272
intro 19273
mp 1240 19248 19274
intro 19275
imp 9577 89
imp 769 1212
imp 19277 19278
imp 1154 19279
spec 1216 5 3102
spec 19280 1 19281
mp 944 19282 3102
mp 1221 8273 3102
mp 8272 19284 8281
intro 19285
mp 1202 19283 19286
spec 17896 1 17897
mp 201 19288 3102
mp 202 19287 19289
intro 19290
intro 19291
intro 19292
gen 19293
gen 19294
mp 1226 19276 19295
intro 19296
mp 1202 14001 3102
mp 119 3102 19298
intro 19299
intro 19300
intro 19301
intro 19302
gen 19303
gen 19304
mp 1217 19297 19305
intro 19306
imp 1169 89
= 1 1175
imp 19309 89
= 1111 127
imp 19311 89
all 19312
imp 19313 89
imp 944 1115
imp 1185 19315
all 19316
spec 1158 845 3102
spec 19317 1 19318
spec 19316 17 19319
* 845 6
= 19321 1
spec 1113 6 3102
* 845 183
= 19324 1
s 1175
+ 1187 1
= 19327 5
imp 19328 89
all 19329
imp 19330 89
= 8 1187
imp 19332 89
all 19333
imp 19334 89
spec 228 19326 17354
spec 281 19326 14892
mp 1192 19337 3102
mp 19335 19336 19338
= 1175 1
imp 19340 89
+ 1165 1
= 19342 5
imp 19343 89
all 19344
imp 19345 89
* 845 127
+ 19347 51
+ 19348 1
= 19349 5
imp 19350 89
all 19351
imp 19352 89
= 1165 1
imp 19354 89
s 19348
+ 19356 1
= 19357 5
imp 19358 89
all 19359
imp 19360 89
imp 19355 19361
imp 19353 19362
spec 225 1175 3102
spec 19363 1 19364
spec 1161 1175 18164
mp 19308 19366 3102
mp 19346 19365 19367
= 1 1165
refl 1175
law 19370
subst 19369 1175 1 3102 19371
mp 19309 3102 19372
intro 19373
mp 19341 19368 19374
mp 19331 19339 19375
subst 1205 1 19326 19376 3424
+ 51 19096
+ 51 19378
= 1 1187
= 1187 1
+ 19378 51
+ 17 17
+ 51 19383
+ 19384 51
= 19385 1
+ 19096 51
+ 51 19387
+ 19383 51
+ 51 19389
= 19390 246
= 19389 1
+ 5 5097
spec 10841 5 10847
+ 5 5126
+ 17 5321
= 19396 25
refl 19395
law 19398
subst 19397 5126 5097 10914 19399
+ 19383 1
+ 17 25
= 19401 19402
spec 10860 5 10861
spec 19403 51 19404
subst 19392 19395 19393 19400 19405
subst 19392 19393 19378 19394 19406
refl 19388
law 19408
subst 19391 19387 19378 19407 19409
+ 19384 1
+ 51 19401
= 19411 19412
spec 12143 19096 12144
spec 19413 51 19414
subst 19386 19388 19379 19410 19415
s 19378
= 1 19385
+ 19378 0
s 19419
+ 19384 0
s 19421
= 19422 208
add0 19378
law 19424
refl 19420
law 19426
subst 19423 19419 19378 19425 19427
addS 19378 0
law 19429
subst 19386 19420 19417 19428 19430
refl 19382
law 19432
subst 19418 19382 19417 19431 19433
= 1187 208
= 1165 5123
= 1164 1
* 12095 5
* 12095 17
= 19439 1
+ 1988 1988
+ 9227 9227
= 19442 1
+ 5 1988
+ 17 9227
= 19445 25
refl 19444
law 19447
subst 19446 1988 5 18848 19448
+ 1 9227
= 19442 19450
refl 19441
law 19452
subst 19451 1988 5 18848 19453
subst 19443 19444 19096 19449 19454
spec 12189 5 12190
subst 19440 19441 19096 19455 19456
= 1164 2591
refl 1174
law 19459
subst 19458 845 12095 12111 19460
subst 19437 19438 19096 19457 19461
subst 19436 1174 19096 19462 19371
subst 19354 19387 19378 19407 19463
refl 19326
law 19465
subst 19435 1175 19378 19464 19466
subst 19381 19417 19382 19434 19467
subst 19381 19382 19379 19416 19468
subst 19380 19326 19379 19469 19466
* 12095 5097
* 12095 5282
= 19472 1
+ 5097 5097
+ 5282 5282
= 19475 1
+ 51 19393
+ 17 5282
+ 51 19478
= 19479 246
refl 19477
law 19481
subst 19480 19393 19378 19394 19482
+ 5282 1
= 19484 10840
spec 12143 5 12144
spec 19485 5097 19486
subst 19476 19477 19379 19483 19487
+ 19111 19111
* 51 5282
+ 19490 19490
= 19491 1
+ 5097 19111
+ 5282 19490
= 19494 19484
= 19490 1
+ 1233 9227
= 19497 1
+ 51 9227
= 19499 246
refl 19137
law 19501
subst 19500 1988 5 18848 19502
= 19497 19450
refl 19134
law 19505
subst 19504 1233 51 12157 19506
subst 19498 19137 5097 19503 19507
spec 12169 5 12175
subst 19496 19134 5097 19508 19509
refl 19493
law 19511
subst 19495 19111 5097 19510 19512
+ 1 19490
= 19491 19514
refl 19489
law 19516
subst 19515 19111 5097 19510 19517
subst 19492 19493 19474 19513 19518
spec 12189 5097 12190
subst 19473 19489 19474 19519 19520
subst 19473 19474 19379 19488 19521
* 12095 6
* 12095 183
= 19524 12187
refl 19523
law 19526
subst 19525 6 5097 10927 19527
* 1 183
= 19324 19529
refl 19321
law 19531
subst 19530 845 12095 12111 19532
subst 19325 19523 19471 19528 19533
subst 19325 19471 19379 19522 19534
subst 19325 19379 19326 19470 19535
subst 19325 19326 1 19377 19536
mp 19322 19323 19537
intro 19538
mp 1115 19320 19539
mp 446 19540 3102
mp 19314 3102 19541
intro 19542
mp 1170 3102 19543
intro 19544
subst 1205 1 1175 3102 3424
subst 11936 1175 1 19546 3102
mp 1170 3102 19547
intro 19548
mp 19310 19545 19549
intro 19550
dne 19551
mp 1170 3102 19552
intro 19553
= 7 19348
imp 19555 89
all 19556
imp 19557 89
imp 19558 11936
imp 1120 19559
spec 19560 1 3102
mp 1120 19561 3102
mp 1169 19562 3102
mp 1170 3102 19563
intro 19564
mp 19308 19554 19565
intro 19566
dne 19567
intro 19568
intro 19569
gen 19570
intro 19571
intro 19572
intro 19573
gen 19574
gen 19575
mp 1200 19307 19576
intro 19577
imp 219 89
spec 589 1 3102
spec 588 5 19580
mp 19579 19581 3102
mp 201 3102 19582
intro 19583
dne 19584
intro 19585
gen 19586
gen 19587
mp 1163 19578 19588
intro 19589
= 14723 17
spec 16763 59 3102
* 394 69
= 19593 1
* 5955 5
= 19595 1
= 19595 64
refl 14485
law 19598
subst 19597 761 127 3102 19599
subst 19596 268 17 3102 19600
= 1 19595
* 394 70
= 14444 19603
* 2817 1
* 542 59
= 19605 19606
all 19607
spec 86 142 3102
spec 19608 5 19609
spec 19604 1 19610
subst 19602 14485 14723 19611 19599
subst 19594 14485 17 19601 19612
mp 19591 19592 19613
intro 19614
mp 16765 3102 19615
intro 19616
gen 19617
mp 271 3102 19618
intro 19619
dne 19620
mp 10130 3102 19621
intro 19622
gen 19623
mp 271 3102 19624
intro 19625
dne 19626
intro 19627
intro 19628
gen 19629
gen 19630
gen 19631
mp 1159 19590 19632
intro 19633
spec 107 845 3102
mp 1135 3102 19635
mp 1115 3102 3102
= 184 845
imp 19638 89
all 19639
imp 19640 89
imp 1120 201
imp 19641 19642
spec 6806 845 6807
spec 19643 1 19644
mp 1139 19645 3102
mp 1120 19646 3102
mp 195 9948 19647
intro 19648
dne 19649
intro 19650
intro 19651
gen 19652
mp 1142 19637 19653
intro 19654
mp 1145 19636 19655
intro 19656
intro 19657
gen 19658
mp 1150 19634 19659
intro 19660
= 8 845
imp 19662 89
all 19663
imp 19664 89
spec 228 845 17354
spec 281 845 14892
mp 1125 19667 3102
mp 19665 19666 19668
mp 1120 19669 3102
subst 1205 1 845 19670 3424
subst 1170 845 1 19671 3102
intro 19672
intro 19673
gen 19674
intro 19675
gen 19676
mp 1131 19661 19677
intro 19678
imp 729 446
imp 1097 19680
all 19681
all 19682
imp 729 19683
all 19684
imp 294 19685
all 19686
imp 558 446
imp 541 19688
all 19689
all 19690
imp 1068 19691
spec 19686 5 3102
mp 8246 19693 8261
spec 19692 1 19694
mp 1041 19695 3102
intro 19696
= 7 12666
imp 19698 89
all 19699
imp 19700 89
+ 12671 5
= 720 19702
imp 19703 89
all 19704
imp 19705 89
imp 19706 89
imp 19701 19707
imp 19708 89
= 184 591
imp 19710 89
all 19711
imp 19712 89
imp 19713 19680
all 19714
all 19715
imp 19709 19716
all 19717
imp 453 19718
imp 19686 19719
all 19720
= 7 848
imp 19722 89
all 19723
imp 19724 89
+ 853 5
= 549 19726
imp 19727 89
all 19728
imp 19729 89
imp 19730 89
imp 19725 19731
imp 19732 89
imp 2006 19688
all 19734
all 19735
imp 19733 19736
all 19737
imp 9820 19738
ind 19686
intro 13410
gen 19741
intro 19742
mp 19739 19740 19743
= 7 3166
imp 19745 89
all 19746
imp 19747 89
+ 3171 5
= 903 19749
imp 19750 89
all 19751
imp 19752 89
imp 19753 89
imp 19748 19754
imp 19755 89
imp 19756 89
all 19757
spec 7650 142 7663
= 127 394
imp 19760 89
= 2983 3813
imp 19762 89
all 19763
imp 19764 89
+ 3818 394
= 956 19766
imp 19767 89
all 19768
imp 19769 89
imp 19770 89
imp 19765 19771
imp 19772 89
= 1071 3813
imp 19774 89
all 19775
imp 19776 89
+ 3818 1069
= 956 19778
imp 19779 89
all 19780
imp 19781 89
imp 19782 89
imp 19777 19783
imp 19784 89
= 13771 3906
imp 19786 89
all 19787
imp 19788 89
+ 3911 929
= 2994 19790
imp 19791 89
all 19792
imp 19793 89
imp 19794 89
imp 19789 19795
imp 19796 89
imp 3919 13784
imp 19797 19798
= 184 3997
imp 19800 89
all 19801
imp 19802 89
+ 4002 17
= 3528 19804
imp 19805 89
all 19806
imp 19807 89
imp 19808 89
imp 19803 19809
imp 19810 89
imp 4010 119
imp 19811 19812
all 19813
* 313 3528
s 19815
= 184 19816
imp 19817 89
all 19818
imp 19819 89
* 1 19816
+ 19821 17
= 3864 19822
imp 19823 89
all 19824
imp 19825 89
imp 19826 89
imp 19820 19827
imp 19828 89
= 7 19816
imp 19830 89
all 19831
imp 19832 89
+ 19821 5
= 3864 19834
imp 19835 89
all 19836
imp 19837 89
imp 19838 89
imp 19833 19839
imp 19840 89
imp 19841 119
imp 19829 19842
all 19843
all 19844
= 3955 492
imp 19846 89
all 19847
imp 19848 89
imp 19849 89
imp 490 19850
imp 19851 89
= 3955 647
imp 19853 89
all 19854
imp 19855 89
imp 19856 89
imp 646 19857
imp 19858 89
imp 19859 119
imp 19852 19860
all 19861
all 19862
all 19863
spec 660 949 3102
spec 19864 903 19865
spec 19845 593 19866
spec 19814 64 19867
spec 19799 142 19868
= 3705 720
imp 19870 89
all 19871
imp 19872 89
= 3853 896
imp 19874 89
all 19875
imp 19876 89
* 3852 903
s 19878
= 7 19879
imp 19880 89
all 19881
imp 19882 89
* 1 19879
+ 19884 5
= 949 19885
imp 19886 89
all 19887
imp 19888 89
imp 19889 89
imp 19883 19890
imp 19891 89
= 13790 3906
imp 19893 89
all 19894
imp 19895 89
+ 3911 8317
= 2994 19897
imp 19898 89
all 19899
imp 19900 89
imp 19901 89
imp 19896 19902
imp 19903 89
imp 19892 19904
imp 3888 19905
imp 19877 19906
= 3944 903
imp 19908 89
all 19909
imp 19910 89
= 184 3966
imp 19912 89
all 19913
imp 19914 89
+ 3971 17
= 3528 19916
imp 19917 89
all 19918
imp 19919 89
imp 19920 89
imp 19915 19921
imp 19922 89
* 3943 949
s 19924
= 7 19925
imp 19926 89
all 19927
imp 19928 89
* 1 19925
+ 19930 5
= 956 19931
imp 19932 89
all 19933
imp 19934 89
imp 19935 89
imp 19929 19936
imp 19937 89
= 1071 3997
imp 19939 89
all 19940
imp 19941 89
+ 4002 1069
= 3528 19943
imp 19944 89
all 19945
imp 19946 89
imp 19947 89
imp 19942 19948
imp 19949 89
imp 19938 19950
imp 19923 19951
imp 19911 19952
all 19953
= 695 949
imp 19955 89
all 19956
imp 19957 89
* 1072 3528
s 19959
= 1071 19960
imp 19961 89
all 19962
imp 19963 89
* 1 19960
+ 19965 1069
= 3864 19966
imp 19967 89
all 19968
imp 19969 89
imp 19970 89
imp 19964 19971
imp 19972 89
imp 3523 19973
imp 19829 19974
imp 19958 19975
all 19976
all 19977
spec 19978 394 3102
spec 19954 5 19979
spec 19907 1 19980
mp 19873 19981 3102
mp 3795 19982 3102
mp 19756 19983 3102
mp 19785 19869 19984
mp 19773 19985 3102
* 591 896
s 19987
= 695 19988
imp 19989 89
all 19990
imp 19991 89
* 1 19988
+ 19993 127
= 903 19994
imp 19995 89
all 19996
imp 19997 89
imp 19998 89
imp 19992 19999
imp 20000 89
= 592 542
imp 20002 89
all 20003
imp 20004 89
= 2983 549
imp 20006 89
all 20007
imp 20008 89
imp 3670 446
imp 20009 20010
imp 3687 527
imp 2338 20012
all 20013
= 7 3875
imp 20015 89
all 20016
imp 20017 89
+ 3880 5
= 2994 20019
imp 20020 89
all 20021
imp 20022 89
imp 20023 89
imp 20018 20024
imp 20025 89
imp 3633 446
imp 8163 20027
all 20028
all 20029
imp 20026 20030
= 3160 720
imp 20032 89
all 20033
imp 20034 89
= 3160 2097
imp 20036 89
all 20037
imp 20038 89
= 3853 5
imp 20040 89
all 20041
imp 20042 89
= 4296 5
imp 20044 89
all 20045
imp 20046 89
imp 20043 20047
imp 4406 20048
= 4326 17
imp 20050 89
all 20051
imp 20052 89
imp 123 4418
imp 20053 20054
all 20055
spec 140 394 3102
spec 20056 593 20057
spec 20049 549 20058
spec 117 394 3102
mp 20039 20059 20060
mp 19873 20061 3102
mp 20035 3102 20062
spec 20031 5 20063
mp 3795 20064 3102
spec 20014 127 20065
spec 20011 17 20066
= 143 542
imp 20068 89
all 20069
imp 20070 89
imp 5966 3580
imp 4346 20072
spec 225 127 3102
spec 20073 394 20074
= 592 2097
imp 20076 89
all 20077
imp 20078 89
= 2983 6
imp 20080 89
all 20081
imp 20082 89
imp 20083 4346
spec 282 127 3102
spec 20084 394 20085
mp 20079 20086 3102
mp 20071 20075 20087
mp 19761 20088 3102
mp 20005 20067 20089
mp 20001 20090 3102
mp 272 14085 20091
subst 5818 59 64 14063 20092
subst 5818 64 142 19986 20093
mp 1769 3102 20094
intro 20095
= 695 3166
imp 20097 89
all 20098
imp 20099 89
+ 3171 127
= 903 20101
imp 20102 89
all 20103
imp 20104 89
imp 20105 89
imp 20100 20106
imp 20107 89
= 592 19879
imp 20109 89
all 20110
imp 20111 89
+ 19884 142
= 949 20113
imp 20114 89
all 20115
imp 20116 89
imp 20117 89
imp 20112 20118
imp 20119 89
imp 19892 7061
imp 20120 20121
= 184 19925
imp 20123 89
all 20124
imp 20125 89
+ 19930 17
= 956 20127
imp 20128 89
all 20129
imp 20130 89
imp 20131 89
imp 20126 20132
imp 20133 89
imp 19938 119
imp 20134 20135
all 20136
spec 3527 394 3549
spec 20137 17 20138
spec 20122 1 20139
= 592 13647
imp 20141 89
all 20142
imp 20143 89
+ 13652 142
= 949 20145
imp 20146 89
all 20147
imp 20148 89
imp 20149 89
imp 20144 20150
imp 20151 89
subst 20152 127 394 3102 3102
mp 20108 20140 20153
mp 19756 20154 3102
subst 1501 17 1 20155 5481
= 64 64
= 59 1069
imp 20158 89
spec 20159 5 3102
mp 20157 20160 13848
intro 20161
subst 944 64 142 19986 20162
subst 1777 1 17 20156 20163
mp 1769 3102 20164
intro 20165
mp 19761 20096 20166
intro 20167
dne 20168
mp 1769 3102 20169
intro 20170
gen 20171
mp 19758 19759 20172
intro 20173
dne 20174
mp 9859 3102 20175
intro 20176
gen 20177
mp 3672 3704 20178
intro 20179
dne 20180
intro 20181
intro 20182
gen 20183
gen 20184
intro 20185
gen 20186
intro 20187
intro 20188
gen 20189
mp 19721 19744 20190
mp 19687 19697 20191
intro 20192
intro 20193
intro 20194
gen 20195
gen 20196
gen 20197
gen 20198
gen 20199
gen 20200
mp 1110 19679 20201
intro 20202
imp 927 119
imp 912 20204
all 20205
all 20206
imp 393 20207
all 20208
= 7 2969
imp 20210 89
all 20211
imp 20212 89
+ 2974 5
= 542 20214
imp 20215 89
all 20216
imp 20217 89
imp 20218 89
imp 20213 20219
imp 20220 89
imp 20221 768
imp 2967 20222
= 184 3120
imp 20224 89
all 20225
imp 20226 89
+ 3125 17
= 896 20228
imp 20229 89
all 20230
imp 20231 89
imp 20232 89
imp 20227 20233
imp 20234 89
imp 3148 119
imp 20235 20236
all 20237
spec 20208 17 3102
mp 6954 20239 6985
spec 20238 5 20240
spec 20223 1 20241
mp 891 20242 3102
mp 654 20243 3102
intro 20244
= 184 1888
imp 20246 89
all 20247
imp 20248 89
+ 1893 17
= 903 20250
imp 20251 89
all 20252
imp 20253 89
imp 20254 89
imp 20249 20255
imp 20256 89
* 1072 549
s 20258
= 7 20259
imp 20260 89
all 20261
imp 20262 89
* 1 20259
+ 20264 5
= 720 20265
imp 20266 89
all 20267
imp 20268 89
imp 20269 89
imp 20263 20270
imp 20271 89
imp 20272 119
imp 20257 20273
all 20274
all 20275
imp 786 20276
imp 20208 20277
all 20278
imp 19733 119
imp 3351 20280
all 20281
all 20282
imp 3566 20283
ind 20208
= 184 2927
imp 20286 89
all 20287
imp 20288 89
+ 2932 17
= 720 20290
imp 20291 89
all 20292
imp 20293 89
imp 20294 89
imp 20289 20295
imp 20296 89
imp 3319 119
imp 20297 20298
all 3365
imp 7630 119
imp 912 20301
all 20302
all 20303
= 949 492
imp 20305 89
all 20306
imp 20307 89
imp 20308 89
imp 490 20309
imp 20310 89
= 949 647
imp 20312 89
all 20313
imp 20314 89
imp 20315 89
imp 646 20316
imp 20317 89
imp 20318 119
imp 20311 20319
all 20320
all 20321
all 20322
spec 660 542 3102
spec 20323 394 20324
spec 20304 0 20325
spec 20300 1 20326
spec 20299 51 20327
mp 19733 20328 3102
mp 861 20329 3102
subst 1205 1 51 20330 3424
= 846 3338
imp 20332 89
all 20333
imp 20334 89
+ 3343 51
= 896 20336
imp 20337 89
all 20338
imp 20339 89
imp 20340 89
imp 20335 20341
imp 20342 89
= 695 3294
imp 20344 89
all 20345
imp 20346 89
+ 3299 127
= 903 20348
imp 20349 89
all 20350
imp 20351 89
imp 20352 89
imp 20347 20353
imp 20354 89
imp 3377 768
imp 20355 20356
= 184 3439
imp 20358 89
all 20359
imp 20360 89
+ 3444 17
= 949 20362
imp 20363 89
all 20364
imp 20365 89
imp 20366 89
imp 20361 20367
imp 20368 89
imp 3464 119
imp 20369 20370
all 20371
= 184 7998
imp 20373 89
all 20374
imp 20375 89
+ 8003 17
= 956 20377
imp 20378 89
all 20379
imp 20380 89
imp 20381 89
imp 20376 20382
imp 20383 89
imp 8011 119
imp 20384 20385
all 20386
all 20387
= 2994 492
imp 20389 89
all 20390
imp 20391 89
imp 20392 89
imp 490 20393
imp 20394 89
= 2994 647
imp 20396 89
all 20397
imp 20398 89
imp 20399 89
imp 646 20400
imp 20401 89
imp 20402 119
imp 20395 20403
all 20404
all 20405
all 20406
spec 660 720 3102
spec 20407 549 20408
spec 20388 0 20409
spec 20372 5 20410
spec 20357 51 20411
mp 3351 20412 3102
mp 20343 20413 3102
subst 768 51 1 20331 20414
intro 20415
intro 20416
gen 20417
gen 20418
intro 20419
mp 20284 20285 20420
= 7 7874
imp 20422 89
all 20423
imp 20424 89
+ 7879 5
= 949 20426
imp 20427 89
all 20428
imp 20429 89
imp 20430 89
imp 20425 20431
imp 20432 89
imp 20433 89
all 20434
spec 3690 17 3703
imp 7925 89
all 20437
spec 7650 127 7663
* 3889 2994
s 20440
= 947 20441
imp 20442 89
all 20443
imp 20444 89
* 1 20441
+ 20446 945
= 3528 20447
imp 20448 89
all 20449
imp 20450 89
imp 20451 89
imp 20445 20452
imp 20453 89
* 3889 949
s 20455
= 7 20456
imp 20457 89
all 20458
imp 20459 89
* 1 20456
+ 20461 5
= 956 20462
imp 20463 89
all 20464
imp 20465 89
imp 20466 89
imp 20460 20467
imp 20468 89
imp 20469 89
imp 20454 20470
imp 20471 89
imp 20472 89
imp 944 20473
imp 20474 89
imp 20475 89
imp 941 20476
imp 20477 89
imp 20478 89
all 20479
imp 20480 89
imp 20481 89
all 20482
= 184 7897
imp 20484 89
all 20485
imp 20486 89
+ 7902 17
= 956 20488
imp 20489 89
all 20490
imp 20491 89
imp 20492 89
imp 20487 20493
imp 20494 89
= 695 7948
imp 20496 89
all 20497
imp 20498 89
+ 7953 127
= 2994 20500
imp 20501 89
all 20502
imp 20503 89
imp 20504 89
imp 20499 20505
imp 20506 89
s 1787
+ 20508 1
* 3980 3528
s 20510
= 20509 20511
imp 20512 89
all 20513
imp 20514 89
* 1 20511
+ 20516 1787
= 3864 20517
imp 20518 89
all 20519
imp 20520 89
imp 20521 89
imp 20515 20522
imp 20523 89
* 3980 956
s 20525
= 7 20526
imp 20527 89
all 20528
imp 20529 89
* 1 20526
+ 20531 5
= 2994 20532
imp 20533 89
all 20534
imp 20535 89
imp 20536 89
imp 20530 20537
imp 20538 89
imp 20539 89
imp 20524 20540
imp 20541 89
imp 20542 89
imp 944 20543
imp 20544 89
imp 20545 89
imp 941 20546
imp 20547 89
imp 20548 89
all 20549
imp 20550 89
imp 20551 89
all 20552
imp 20553 89
imp 7976 20554
imp 20507 20555
imp 7946 20556
= 3853 903
imp 20558 89
all 20559
imp 20560 89
* 3852 2994
s 20562
= 184 20563
imp 20564 89
all 20565
imp 20566 89
* 1 20563
+ 20568 17
= 3528 20569
imp 20570 89
all 20571
imp 20572 89
imp 20573 89
imp 20567 20574
imp 20575 89
* 3852 949
s 20577
= 7 20578
imp 20579 89
all 20580
imp 20581 89
* 1 20578
+ 20583 5
= 956 20584
imp 20585 89
all 20586
imp 20587 89
imp 20588 89
imp 20582 20589
imp 20590 89
* 4074 3864
s 20592
= 947 20593
imp 20594 89
all 20595
imp 20596 89
* 1 20593
+ 20598 945
= 3955 20599
imp 20600 89
all 20601
imp 20602 89
imp 20603 89
imp 20597 20604
imp 20605 89
* 4074 2994
s 20607
= 7 20608
imp 20609 89
all 20610
imp 20611 89
* 1 20608
+ 20613 5
= 3528 20614
imp 20615 89
all 20616
imp 20617 89
imp 20618 89
imp 20612 20619
imp 20620 89
imp 20621 89
imp 20606 20622
imp 20623 89
imp 20624 89
imp 944 20625
imp 20626 89
imp 20627 89
imp 941 20628
imp 20629 89
imp 20630 89
all 20631
imp 20632 89
imp 20633 89
all 20634
imp 20635 89
imp 20591 20636
imp 20576 20637
imp 20561 20638
all 20639
* 948 3955
s 20641
= 947 20642
imp 20643 89
all 20644
imp 20645 89
* 1 20642
+ 20647 945
= 4049 20648
imp 20649 89
all 20650
imp 20651 89
imp 20652 89
imp 20646 20653
imp 20654 89
* 948 3528
s 20656
= 7 20657
imp 20658 89
all 20659
imp 20660 89
* 1 20657
+ 20662 5
= 3864 20663
imp 20664 89
all 20665
imp 20666 89
imp 20667 89
imp 20661 20668
imp 20669 89
imp 20670 89
imp 20655 20671
imp 20672 89
imp 20673 89
imp 944 20674
imp 20675 89
imp 20676 89
imp 941 20677
imp 20678 89
imp 20679 89
all 20680
imp 20681 89
imp 20682 89
all 20683
imp 20684 89
imp 3523 20685
imp 19829 20686
imp 19958 20687
all 20688
all 20689
spec 20690 142 3102
spec 20640 5 20691
spec 20557 1 20692
mp 7895 20693 3102
mp 20495 20694 3102
mp 7925 20695 3102
= 142 127
= 394 142
= 945 1
= 929 1
= 2983 20456
imp 20701 89
all 20702
imp 20703 89
+ 20461 394
= 956 20705
imp 20706 89
all 20707
imp 20708 89
imp 20709 89
imp 20704 20710
imp 20711 89
= 184 20526
imp 20713 89
all 20714
imp 20715 89
+ 20531 17
= 2994 20717
imp 20718 89
all 20719
imp 20720 89
imp 20721 89
imp 20716 20722
imp 20723 89
imp 20539 119
imp 20724 20725
= 184 20608
imp 20727 89
all 20728
imp 20729 89
+ 20613 17
= 3528 20731
imp 20732 89
all 20733
imp 20734 89
imp 20735 89
imp 20730 20736
imp 20737 89
imp 20621 119
imp 20738 20739
all 20740
spec 19845 2097 19866
spec 20741 1 20742
spec 20726 142 20743
mp 20469 20744 3102
mp 20712 20745 3102
= 762 17
imp 20747 89
imp 760 20748
imp 20749 89
imp 20750 89
all 20751
imp 20752 89
imp 389 20753
imp 20754 89
imp 5601 20755
imp 20756 89
imp 20757 1151
imp 10130 20758
all 20759
spec 843 5 3102
spec 20760 1 20761
spec 841 17 20762
mp 944 20763 3102
mp 941 20764 3102
subst 20700 1 142 20746 20765
= 70 929
= 695 20578
imp 20768 89
all 20769
imp 20770 89
+ 20583 127
= 956 20772
imp 20773 89
all 20774
imp 20775 89
imp 20776 89
imp 20771 20777
imp 20778 89
= 592 20563
imp 20780 89
all 20781
imp 20782 89
+ 20568 142
= 3528 20784
imp 20785 89
all 20786
imp 20787 89
imp 20788 89
imp 20783 20789
imp 20790 89
* 3943 3528
s 20792
= 2983 20793
imp 20794 89
all 20795
imp 20796 89
* 1 20793
+ 20798 394
= 3864 20799
imp 20800 89
all 20801
imp 20802 89
imp 20803 89
imp 20797 20804
imp 20805 89
* 3943 956
s 20807
= 7 20808
imp 20809 89
all 20810
imp 20811 89
* 1 20808
+ 20813 5
= 2994 20814
imp 20815 89
all 20816
imp 20817 89
imp 20818 89
imp 20812 20819
imp 20820 89
imp 20821 5965
imp 20806 20822
* 4037 3864
s 20824
= 184 20825
imp 20826 89
all 20827
imp 20828 89
* 1 20825
+ 20830 17
= 3955 20831
imp 20832 89
all 20833
imp 20834 89
imp 20835 89
imp 20829 20836
imp 20837 89
* 4037 2994
s 20839
= 7 20840
imp 20841 89
all 20842
imp 20843 89
* 1 20840
+ 20845 5
= 3528 20846
imp 20847 89
all 20848
imp 20849 89
imp 20850 89
imp 20844 20851
imp 20852 89
imp 20853 119
imp 20838 20854
all 20855
= 4296 903
imp 20857 89
all 20858
imp 20859 89
spec 4420 896 4433
mp 4406 20861 4435
mp 20561 20862 3102
mp 20860 3102 20863
spec 20856 127 20864
spec 20823 17 20865
mp 20791 20866 3102
mp 20779 20867 3102
refl 127
law 20869
subst 5551 127 17 20868 20870
subst 20767 17 127 20871 14548
subst 20699 1069 142 20766 20872
= 3705 20441
imp 20874 89
all 20875
imp 20876 89
+ 20446 542
= 3528 20878
imp 20879 89
all 20880
imp 20881 89
imp 20882 89
imp 20877 20883
imp 20884 89
= 3853 20511
imp 20886 89
all 20887
imp 20888 89
+ 20516 549
= 3864 20890
imp 20891 89
all 20892
imp 20893 89
imp 20894 89
imp 20889 20895
imp 20896 89
= 7 20511
imp 20898 89
all 20899
imp 20900 89
+ 20516 5
= 3864 20902
imp 20903 89
all 20904
imp 20905 89
imp 20906 89
imp 20901 20907
imp 20908 89
imp 20909 13920
imp 20897 20910
= 184 20593
imp 20912 89
all 20913
imp 20914 89
+ 20598 17
= 3955 20916
imp 20917 89
all 20918
imp 20919 89
imp 20920 89
imp 20915 20921
imp 20922 89
= 7 20593
imp 20924 89
all 20925
imp 20926 89
+ 20598 5
= 3955 20928
imp 20929 89
all 20930
imp 20931 89
imp 20932 89
imp 20927 20933
imp 20934 89
imp 20935 119
imp 20923 20936
all 20937
* 313 3955
s 20939
= 184 20940
imp 20941 89
all 20942
imp 20943 89
* 1 20940
+ 20945 17
= 4049 20946
imp 20947 89
all 20948
imp 20949 89
imp 20950 89
imp 20944 20951
imp 20952 89
= 7 20940
imp 20954 89
all 20955
imp 20956 89
+ 20945 5
= 4049 20958
imp 20959 89
all 20960
imp 20961 89
imp 20962 89
imp 20957 20963
imp 20964 89
imp 20965 119
imp 20953 20966
all 20967
all 20968
= 4140 492
imp 20970 89
all 20971
imp 20972 89
imp 20973 89
imp 490 20974
imp 20975 89
= 4140 647
imp 20977 89
all 20978
imp 20979 89
imp 20980 89
imp 646 20981
imp 20982 89
imp 20983 119
imp 20976 20984
all 20985
all 20986
all 20987
spec 660 2994 3102
spec 20988 956 20989
spec 20969 2097 20990
spec 20938 394 20991
spec 20911 8317 20992
mp 20885 20993 3102
mp 20454 20994 3102
subst 13920 8317 142 20873 20995
intro 20996
mp 20469 3102 3102
intro 20998
intro 20999
mp 20471 3102 21000
intro 21001
dne 21002
mp 20469 20997 21003
intro 21004
mp 20454 3102 3102
intro 21006
intro 21007
mp 20471 3102 21008
intro 21009
dne 21010
mp 20454 21005 21011
intro 21012
mp 20472 3102 3102
intro 21014
intro 21015
mp 20474 3102 21016
intro 21017
dne 21018
mp 20472 21013 21019
intro 21020
mp 944 3102 3102
intro 21022
intro 21023
mp 20474 3102 21024
intro 21025
dne 21026
mp 944 21021 21027
intro 21028
mp 20475 3102 3102
intro 21030
intro 21031
mp 20477 3102 21032
intro 21033
dne 21034
mp 20475 21029 21035
intro 21036
mp 941 3102 3102
intro 21038
intro 21039
mp 20477 3102 21040
intro 21041
dne 21042
mp 941 21037 21043
intro 21044
mp 20478 21045 3102
mp 20698 3102 21046
intro 21047
gen 21048
mp 20480 3102 21049
intro 21050
dne 21051
mp 20697 3102 21052
intro 21053
gen 21054
mp 20483 20696 21055
intro 21056
dne 21057
mp 5937 3102 21058
intro 21059
gen 21060
mp 20438 20439 21061
intro 21062
dne 21063
mp 37 3102 21064
intro 21065
gen 21066
mp 20435 20436 21067
intro 21068
dne 21069
intro 21070
intro 21071
gen 21072
gen 21073
intro 21074
intro 21075
gen 21076
mp 20279 20421 21077
mp 20209 20245 21078
intro 21079
intro 21080
intro 21081
intro 21082
intro 21083
gen 21084
gen 21085
gen 21086
gen 21087
gen 21088
gen 21089
gen 21090
mp 1013 20203 21091
intro 21092
= 161 1
= 161 1620
= 762 127
imp 21096 89
imp 760 21097
imp 21098 89
imp 21099 89
all 21100
imp 21101 89
imp 389 21102
imp 21103 89
imp 5601 21104
imp 21105 89
= 162 127
imp 21107 89
imp 760 21108
imp 21109 89
imp 21110 89
all 21111
imp 21112 89
imp 389 21113
imp 21114 89
imp 4823 21115
imp 21116 89
imp 2785 780
= 18775 142
imp 21119 89
imp 4455 21120
imp 21121 89
imp 21122 89
all 21123
imp 21124 89
imp 2791 21125
imp 21126 89
imp 21118 21127
imp 21128 89
imp 4455 16887
imp 21130 89
imp 21131 89
all 21132
imp 21133 89
imp 2791 21134
imp 21135 89
imp 4837 21136
imp 21137 89
imp 21138 768
imp 21129 21139
= 5201 394
imp 21141 89
imp 5199 21142
imp 21143 89
imp 21144 89
all 21145
imp 21146 89
imp 4963 21147
imp 21148 89
imp 5195 21149
imp 21150 89
imp 4958 206
= 5981 394
imp 21153 89
imp 5199 21154
imp 21155 89
imp 21156 89
all 21157
imp 21158 89
imp 4963 21159
imp 21160 89
imp 21152 21161
imp 21162 89
imp 21163 119
imp 21151 21164
all 21165
= 787 542
imp 21167 89
imp 786 21168
imp 21169 89
imp 21170 89
all 21171
imp 21172 89
imp 523 21173
imp 21174 89
imp 782 21175
imp 21176 89
= 800 542
imp 21178 89
imp 786 21179
imp 21180 89
imp 21181 89
all 21182
imp 21183 89
imp 523 21184
imp 21185 89
imp 799 21186
imp 21187 89
imp 21188 119
imp 21177 21189
all 21190
all 21191
spec 816 17 3102
spec 21192 127 21193
spec 21166 5 21194
spec 21140 1 21195
mp 21117 21196 3102
+ 268 0
= 21198 17
imp 21199 89
imp 389 21200
imp 21201 89
imp 4455 16918
imp 21203 89
imp 21204 89
all 21205
imp 21206 89
imp 2791 21207
imp 21208 89
imp 15247 21209
imp 21210 89
imp 21099 21211
imp 21131 21151
all 21213
imp 15183 21177
all 21215
all 21216
spec 826 17 3102
spec 21217 127 21218
spec 21214 1 21219
spec 21212 0 21220
+ 761 0
= 21222 1
subst 14500 268 2532 14718 11521
+ 2532 0
add0 2532
law 21226
= 21222 5129
refl 21198
law 21229
subst 21228 268 2532 14718 21230
subst 21223 21225 2532 21227 21231
subst 21223 2532 268 21224 21232
subst 21223 268 17 3102 21233
mp 21199 5265 21234
intro 21235
mp 21202 21221 21236
mp 21106 21197 21237
subst 21095 5 1 21238 16685
subst 21094 268 17 3102 21239
mp 14572 3102 21240
intro 21241
= 6629 1
= 2768 1
= 2768 64
subst 5551 127 0 3102 20870
subst 21245 0 127 21246 18404
subst 21244 268 17 3102 21247
subst 18402 48 0 6634 18404
subst 21243 0 48 21249 6644
subst 21243 48 17 21248 21250
= 161 2591
subst 21252 127 0 3102 16685
subst 21094 2768 17 21251 21253
mp 14572 3102 21254
intro 21255
mp 2584 21242 21256
intro 21257
dne 21258
mp 14572 3102 21259
intro 21260
gen 21261
mp 271 3102 21262
intro 21263
dne 21264
intro 21265
intro 21266
gen 21267
gen 21268
gen 21269
mp 844 21093 21270
intro 21271
mp 782 3102 17225
spec 792 1 3102
mp 822 21274 3102
intro 21275
intro 21276
mp 795 21273 21277
intro 21278
intro 21279
gen 21280
gen 21281
gen 21282
gen 21283
mp 827 21272 21284
intro 21285
mp 15229 3102 3102
intro 21287
intro 21288
mp 15231 3102 21289
intro 21290
dne 21291
mp 389 21292 5264
imp 5937 202
= 18775 542
imp 21295 89
imp 4455 21296
imp 21297 89
imp 20697 769
imp 21299 89
imp 21298 21300
imp 15428 21301
spec 15442 17 15457
spec 21302 1 21303
mp 15423 21304 3102
mp 15225 21305 3102
mp 21294 21306 6067
intro 21307
dne 21308
intro 21309
mp 15222 3102 3102
intro 21311
intro 21312
mp 15224 3102 21313
intro 21314
dne 21315
mp 15222 21310 21316
intro 21317
mp 15224 3102 6500
intro 21319
dne 21320
mp 760 21318 21321
intro 21322
mp 15225 21323 3102
mp 5937 3102 21324
intro 21325
gen 21326
mp 15227 21293 21327
intro 21328
dne 21329
intro 21330
mp 788 21331 5414
intro 21332
mp 786 21333 5422
intro 21334
mp 791 21335 3102
mp 37 3102 21336
intro 21337
gen 21338
mp 793 4822 21339
intro 21340
dne 21341
mp 119 3102 21342
intro 21343
mp 799 3102 3102
intro 21345
intro 21346
mp 810 3102 21347
intro 21348
dne 21349
mp 780 21350 3102
subst 1205 1 0 21351 3424
subst 768 0 1 21352 5440
mp 119 3102 21353
intro 21354
mp 1760 21344 21355
intro 21356
dne 21357
intro 21358
intro 21359
gen 21360
gen 21361
gen 21362
gen 21363
mp 817 21286 21364
intro 21365
= 394 208
imp 21367 89
all 21368
spec 367 142 3102
imp 3152 259
imp 5451 21371
spec 10073 183 10074
spec 21372 142 21373
spec 17212 17 17213
mp 3566 21375 3588
mp 11588 21374 21376
intro 6072
intro 21378
mp 755 3102 21379
intro 21380
dne 21381
mp 750 21377 21382
mp 2791 21370 21383
= 142 17
imp 767 89
imp 21385 21386
imp 21387 89
= 592 6
imp 21389 89
all 21390
imp 21391 89
* 208 142
+ 21393 127
= 21394 542
imp 21395 89
imp 21392 21396
imp 21397 89
* 208 17
+ 21399 5
= 21400 542
imp 21401 89
imp 188 21402
imp 21403 89
= 128 394
imp 21405 89
all 21406
imp 21407 89
imp 4266 5986
imp 8136 21409
spec 229 142 3102
spec 21410 17 21411
* 6 127
+ 21413 17
= 21414 549
+ 58 142
= 21416 549
imp 21417 393
imp 21415 21418
imp 17832 21419
+ 2007 127
= 21421 720
+ 2245 394
= 21423 720
imp 21424 219
imp 21422 21425
imp 3277 21426
all 21427
+ 10473 142
= 21429 896
= 617 896
imp 21431 219
imp 21430 21432
imp 3654 21433
all 21434
all 21435
= 599 903
= 602 903
imp 21438 219
imp 21437 21439
imp 597 21440
all 21441
all 21442
all 21443
= 599 949
= 602 949
imp 21446 219
imp 21445 21447
imp 597 21448
all 21449
all 21450
all 21451
all 21452
spec 611 542 3102
spec 21453 1 21454
spec 21444 5 21455
spec 21436 127 21456
spec 21428 17 21457
spec 21420 142 21458
mp 188 21459 3102
mp 21401 21460 3102
mp 21395 21461 3102
mp 18002 21412 21462
= 2983 183
imp 21464 89
all 21465
imp 21466 89
+ 1912 142
= 21468 549
+ 58 17
= 21470 549
imp 21471 4266
imp 21469 21472
imp 21467 21473
= 3705 313
imp 21475 89
all 21476
imp 21477 89
+ 2007 394
= 21479 720
+ 2245 127
= 21481 720
imp 21482 219
imp 21480 21483
imp 21478 21484
all 21485
= 3853 591
imp 21487 89
all 21488
imp 21489 89
+ 10473 542
= 21491 896
imp 21492 21432
imp 21490 21493
all 21494
all 21495
spec 21444 127 21455
spec 21496 5 21497
spec 21486 142 21498
spec 21474 17 21499
mp 21392 21500 3102
mp 21395 21501 3102
mp 21401 21502 3102
mp 21408 21463 21503
mp 21385 3102 21504
+ 21393 5
= 21394 21506
= 4537 42
imp 21508 21385
= 7354 13
imp 21510 15437
all 21511
spec 46 127 3102
spec 21512 5 21513
spec 21509 21393 21514
= 21468 1
= 21414 21470
subst 4277 142 17 21504 4279
refl 21400
law 21519
subst 21517 17 142 21518 21520
= 1 21414
subst 21522 21400 542 3102 21520
subst 12902 21400 21506 21521 21523
subst 21516 542 21506 21524 3102
mp 21507 21515 21525
mp 767 21505 21526
intro 21527
intro 21528
mp 21401 3102 3102
intro 21530
intro 21531
mp 21403 3102 21532
intro 21533
dne 21534
mp 21401 21529 21535
intro 21536
mp 188 3102 3102
intro 21538
intro 21539
mp 21403 3102 21540
intro 21541
dne 21542
mp 188 21537 21543
intro 21544
+ 2532 17
= 21546 549
imp 21547 89
imp 6741 21548
imp 21549 89
subst 21550 394 208 3102 3102
mp 21404 21545 21551
intro 21552
mp 21395 3102 3102
intro 21554
intro 21555
mp 21397 3102 21556
intro 21557
dne 21558
mp 21395 21553 21559
intro 21560
mp 21392 3102 3102
intro 21562
intro 21563
mp 21397 3102 21564
intro 21565
dne 21566
mp 21392 21561 21567
intro 21568
+ 7273 142
= 21570 549
imp 21571 89
imp 3580 21572
imp 21573 89
subst 21574 394 208 3102 3102
mp 21398 21569 21575
mp 21388 3102 21576
intro 21577
gen 21578
mp 21369 21384 21579
intro 21580
dne 21581
intro 21582
intro 21583
gen 21584
gen 21585
gen 21586
gen 21587
gen 21588
gen 21589
mp 779 21366 21590
intro 21591
imp 393 298
imp 259 21593
all 21594
= 6961 5
imp 21596 89
all 21597
imp 21598 89
imp 21599 89
imp 21595 21600
imp 21601 89
imp 21602 89
imp 259 21603
imp 21604 89
imp 21605 89
all 21606
+ 542 127
+ 21608 1
= 21609 5
imp 21610 89
all 21611
imp 21612 89
imp 21613 89
imp 301 21614
imp 21615 89
imp 21616 89
imp 259 21617
imp 21618 89
imp 21619 89
all 21620
imp 21621 89
spec 311 128 3102
spec 21622 5 21623
imp 2056 355
imp 2214 21625
all 21626
all 21627
imp 21628 89
imp 2274 21629
imp 21630 89
imp 21631 89
all 21632
imp 21633 89
imp 21634 89
all 21635
imp 21636 89
imp 729 680
imp 713 21638
all 21639
all 21640
imp 21641 89
all 21642
imp 8479 298
imp 259 21644
all 21645
imp 2056 680
imp 2214 21647
all 21648
all 21649
imp 21650 89
all 21651
imp 21652 89
imp 8136 21653
imp 21646 21654
imp 259 21655
imp 7702 680
imp 541 21657
all 21658
all 21659
imp 21660 89
all 21661
imp 21662 89
imp 20047 21663
imp 301 21664
imp 259 21665
all 21666
= 949 551
imp 21668 89
all 21669
imp 21670 89
imp 21671 89
imp 548 21672
imp 21673 89
imp 21674 680
imp 541 21675
all 21676
all 21677
imp 21678 89
all 21679
imp 21680 89
imp 4418 21681
imp 301 21682
imp 259 21683
all 21684
all 21685
spec 693 142 3102
spec 21686 127 21687
spec 21667 17 21688
spec 21656 1 21689
mp 259 21690 3102
mp 21595 21691 3102
= 3114 4569
imp 21693 89
all 21694
imp 21695 89
= 3160 21608
imp 21697 89
all 21698
imp 21699 89
imp 21613 8136
imp 21700 21701
= 4296 17
imp 21703 89
all 21704
imp 21705 89
imp 123 20047
imp 21706 21707
all 21708
spec 140 142 3102
spec 21709 3827 21710
spec 21702 1 21711
= 3827 3827
spec 21694 5 3102
refl 3827
law 21715
mp 21713 21714 21716
intro 21717
mp 21696 21712 21718
mp 21599 21719 3102
mp 4346 21692 21720
imp 7702 355
imp 2338 21722
all 21723
all 21724
imp 21725 89
imp 10616 21726
imp 21727 89
imp 21728 89
all 21729
imp 21730 89
imp 21731 89
all 21732
imp 21733 89
= 592 12291
imp 21735 89
all 21736
imp 21737 89
* 1 12291
+ 21739 142
= 5 21740
imp 21741 89
all 21742
imp 21743 89
imp 21744 89
imp 21738 21745
imp 21746 89
= 142 1034
imp 21748 89
all 21749
imp 21750 89
imp 21751 89
imp 1032 21752
imp 21753 89
= 127 1034
imp 21755 89
all 21756
imp 21757 89
imp 21758 89
imp 1032 21759
imp 21760 89
imp 21754 21761
imp 2214 21762
all 21763
all 21764
imp 21765 89
imp 21747 21766
imp 21767 89
imp 21768 89
all 21769
imp 8479 446
imp 259 21771
all 21772
imp 4266 527
imp 259 21774
all 21775
* 2097 142
s 21777
= 184 21778
imp 21779 89
all 21780
imp 21781 89
* 1 21778
+ 21783 17
= 5 21784
imp 21785 89
all 21786
imp 21787 89
imp 21788 89
imp 21782 21789
imp 21790 89
= 394 551
imp 21792 89
all 21793
imp 21794 89
imp 21795 89
imp 548 21796
imp 21797 89
imp 21798 565
imp 2338 21799
all 21800
all 21801
imp 21802 89
imp 21791 21803
imp 21804 89
imp 21805 89
all 21806
imp 21807 89
imp 294 21808
imp 21776 21809
imp 523 21810
imp 294 398
imp 259 21812
all 21813
= 5 9438
imp 21815 89
all 21816
imp 21817 89
imp 21818 89
imp 9437 21819
imp 21820 89
= 542 722
imp 21822 89
all 21823
imp 21824 89
imp 21825 89
imp 719 21826
imp 21827 89
= 127 722
imp 21829 89
all 21830
imp 21831 89
imp 21832 89
imp 719 21833
imp 21834 89
imp 21828 21835
imp 541 21836
all 21837
all 21838
imp 21839 89
imp 21821 21840
imp 21841 89
imp 21842 89
all 21843
imp 21844 89
imp 393 21845
imp 21814 21846
imp 389 21847
all 21848
spec 581 1 3102
spec 580 5 21850
spec 21849 127 21851
spec 21811 17 21852
mp 255 21853 3102
mp 21773 21854 3102
= 21609 17
imp 21856 89
all 21857
imp 21858 89
= 128 21608
imp 21860 89
all 21861
imp 21862 89
+ 549 142
= 143 21864
imp 21865 89
all 21866
imp 21867 89
+ 21864 1
= 21869 5
imp 21870 89
all 21871
imp 21872 89
imp 21873 665
imp 21868 21874
spec 18356 4569 18357
spec 21875 5 21876
= 6853 4569
spec 21861 394 3102
spec 4553 394 4554
mp 21878 21879 21880
intro 21881
mp 21863 21877 21882
mp 21859 21883 3102
mp 132 21855 21884
= 3705 9074
imp 21886 89
all 21887
imp 21888 89
+ 9079 542
= 17 21890
imp 21891 89
all 21892
imp 21893 89
imp 21894 89
imp 21889 21895
imp 21896 89
imp 7647 355
imp 8163 21898
all 21899
all 21900
imp 21901 89
imp 21897 21902
imp 21903 89
imp 21904 89
all 21905
imp 21906 89
imp 21907 89
all 21908
imp 21909 89
spec 21908 1 3102
imp 2056 21761
imp 2214 21912
all 21913
all 21914
imp 21915 89
imp 21747 21916
imp 21917 89
spec 21729 17 3102
mp 21747 3102 3102
= 394 1061
imp 21921 89
all 21922
imp 21923 89
imp 21924 89
imp 1060 21925
imp 21926 89
= 142 1061
imp 21928 89
all 21929
imp 21930 89
imp 21931 89
imp 1060 21932
imp 21933 89
imp 21927 21934
imp 5996 21935
= 394 722
imp 21937 89
all 21938
imp 21939 89
imp 21940 89
imp 719 21941
imp 21942 89
imp 21828 21943
imp 8163 21944
all 21945
spec 21946 5 3102
spec 21936 1 21947
mp 2214 21948 3102
imp 7630 21927
imp 5996 21950
imp 7647 21828
imp 8163 21952
all 21953
spec 21954 5 3102
spec 21951 1 21955
mp 2214 21956 3102
mp 2056 21957 3102
mp 21754 21949 21958
intro 21959
intro 21960
gen 21961
gen 21962
mp 21915 21920 21963
intro 21964
mp 21918 21919 21965
intro 21966
mp 21731 21911 21967
intro 21968
intro 21969
mp 21765 3102 3102
intro 21971
intro 21972
mp 21767 3102 21973
intro 21974
dne 21975
mp 21765 21970 21976
intro 21977
intro 21920
intro 21979
mp 21767 3102 21980
intro 21981
dne 21982
mp 21747 21978 21983
intro 21984
mp 21768 21985 3102
mp 21910 3102 21986
intro 21987
gen 21988
mp 21770 21885 21989
intro 21990
dne 21991
mp 21734 3102 21992
intro 21993
gen 21994
mp 21643 21721 21995
intro 21996
dne 21997
intro 21998
mp 21599 3102 3102
intro 22000
intro 22001
mp 21601 3102 22002
intro 22003
dne 22004
mp 21599 21999 22005
intro 22006
mp 21595 3102 3102
intro 22008
intro 22009
mp 21601 3102 22010
intro 22011
dne 22012
mp 21595 22007 22013
intro 22014
mp 21602 3102 3102
intro 22016
intro 22017
mp 21604 3102 22018
intro 22019
dne 22020
mp 21602 22015 22021
intro 22022
mp 21604 3102 8176
intro 22024
dne 22025
mp 259 22023 22026
intro 22027
mp 21605 22028 3102
mp 21637 3102 22029
intro 22030
gen 22031
mp 21607 21624 22032
intro 22033
dne 22034
gen 22035
gen 22036
gen 22037
gen 22038
mp 746 21592 22039
intro 22040
imp 729 21761
imp 1097 22042
all 22043
all 22044
imp 22045 89
all 22046
imp 22047 89
imp 294 22048
all 22049
spec 22049 5 3102
mp 8246 22051 8261
intro 22052
imp 19713 22042
all 22054
all 22055
imp 22056 89
all 22057
imp 22058 89
imp 453 22059
imp 22049 22060
all 22061
imp 2006 681
all 22063
all 22064
imp 22065 89
all 22066
imp 22067 89
imp 9820 22068
ind 22049
= 0 348
imp 22071 89
all 22072
imp 22073 89
imp 22074 89
imp 337 22075
imp 22076 89
imp 1041 22077
imp 2006 22078
all 22079
all 22080
spec 22066 0 3102
mp 22081 22082 13410
intro 22083
intro 22084
mp 22069 22070 22085
mp 294 3102 3102
imp 2056 565
imp 11481 22088
all 22089
all 22090
imp 22091 89
all 22092
imp 22093 89
imp 1068 89
all 22095
imp 729 89
all 22097
imp 22098 89
= 896 348
imp 22100 89
all 22101
imp 22102 89
imp 22103 89
imp 337 22104
imp 22105 89
imp 22106 89
all 22107
imp 22108 89
all 22109
spec 365 394 3102
spec 22110 142 22111
spec 22099 5 22112
imp 7702 21835
imp 2101 22114
all 22115
all 22116
imp 22117 89
all 22118
imp 22119 89
= 5 2975
imp 22121 89
all 22122
imp 22123 89
imp 22124 89
imp 2973 22125
imp 22126 89
imp 21943 21835
imp 713 22128
all 22129
all 22130
imp 22131 89
imp 22127 22132
imp 22133 89
imp 22134 89
all 22135
imp 8479 1777
imp 259 22137
all 22138
= 184 3135
imp 22140 89
all 22141
imp 22142 89
+ 3140 17
= 5 22144
imp 22145 89
all 22146
imp 22147 89
imp 22148 89
imp 22143 22149
imp 22150 89
= 542 2049
imp 22152 89
all 22153
imp 22154 89
imp 22155 89
imp 2047 22156
imp 22157 89
= 127 2049
imp 22159 89
all 22160
imp 22161 89
imp 22162 89
imp 2047 22163
imp 22164 89
imp 22158 22165
imp 2214 22166
all 22167
all 22168
imp 22169 89
imp 22151 22170
imp 22171 89
imp 22172 89
all 22173
imp 22174 89
imp 8479 22175
imp 22139 22176
imp 2791 22177
imp 294 8850
imp 259 22179
all 22180
= 5 13145
imp 22182 89
all 22183
imp 22184 89
imp 22185 89
imp 13144 22186
imp 22187 89
= 549 7695
imp 22189 89
all 22190
imp 22191 89
imp 22192 89
imp 7693 22193
imp 22194 89
= 127 7695
imp 22196 89
all 22197
imp 22198 89
imp 22199 89
imp 7693 22200
imp 22201 89
imp 22195 22202
imp 541 22203
all 22204
all 22205
imp 22206 89
imp 22188 22207
imp 22208 89
imp 22209 89
all 22210
imp 22211 89
imp 4266 22212
imp 22181 22213
imp 4963 22214
all 22215
= 720 551
imp 22217 89
all 22218
imp 22219 89
imp 22220 89
imp 548 22221
imp 22222 89
imp 22223 565
imp 541 22224
all 22225
all 22226
imp 22227 89
imp 537 22228
imp 22229 89
imp 22230 89
all 22231
imp 22232 89
imp 294 22233
imp 530 22234
imp 523 22235
all 22236
all 22237
spec 581 5 3102
spec 22238 127 22239
spec 22216 17 22240
spec 22178 1 22241
mp 389 22242 3102
= 8 549
imp 22244 89
all 22245
imp 22246 89
imp 22247 1777
imp 259 22248
spec 22249 1 3102
mp 259 22250 3102
imp 4346 123
imp 7520 22252
spec 140 1 3102
spec 139 127 22254
spec 22253 394 22255
mp 393 22256 3102
mp 20071 22257 3102
mp 4266 22251 22258
intro 22259
intro 22260
gen 22261
mp 401 22243 22262
= 4296 142
imp 22264 89
all 22265
imp 22266 89
imp 4418 123
imp 12801 22268
spec 139 542 22254
spec 22269 127 22270
= 8 720
imp 22272 89
all 22273
imp 22274 89
imp 7514 22275
= 8 896
imp 22277 89
all 22278
imp 22279 89
imp 2056 22280
all 22281
= 8 903
imp 22283 89
all 22284
imp 22285 89
imp 13133 22286
all 22287
all 22288
spec 586 542 3102
spec 22289 394 22290
spec 22282 17 22291
spec 22276 1 22292
mp 1068 22293 3102
mp 22247 22271 22294
mp 22267 22295 3102
mp 393 22263 22296
imp 7647 22165
imp 8713 22298
all 22299
all 22300
imp 22301 89
all 22302
imp 22303 89
spec 22302 1 3102
imp 5663 89
= 542 3226
imp 22307 89
all 22308
imp 22309 89
imp 22310 89
imp 3225 22311
imp 22312 89
= 142 3226
imp 22314 89
all 22315
imp 22316 89
imp 22317 89
imp 3225 22318
imp 22319 89
imp 22313 22320
imp 3246 22321
= 394 7695
imp 22323 89
all 22324
imp 22325 89
imp 22326 89
imp 7693 22327
imp 22328 89
imp 22195 22329
imp 2338 22330
all 22331
spec 22332 5 3102
spec 22322 1 22333
mp 713 22334 3102
imp 3392 22313
imp 3246 22336
imp 3687 22195
imp 2338 22338
all 22339
spec 22340 5 3102
spec 22337 1 22341
mp 713 22342 3102
mp 7702 22343 3102
mp 21943 22335 22344
intro 22345
spec 12803 394 12804
spec 12048 394 12049
mp 2101 22348 3102
mp 14887 22347 22349
mp 22306 22350 3102
mp 713 22346 22351
mp 21835 3102 22352
intro 22353
= 184 13596
imp 22355 89
all 22356
imp 22357 89
+ 13601 17
= 142 22359
imp 22360 89
all 22361
imp 22362 89
imp 22363 89
imp 22358 22364
imp 22365 89
subst 1399 5 394 3102 5178
* 3852 720
s 22368
= 7 22369
imp 22370 89
all 22371
imp 22372 89
* 1 22369
+ 22374 5
= 142 22375
imp 22376 89
all 22377
imp 22378 89
imp 22379 89
imp 22373 22380
imp 22381 89
= 592 3166
imp 22383 89
all 22384
imp 22385 89
+ 3171 142
= 903 22387
imp 22388 89
all 22389
imp 22390 89
imp 22391 89
imp 22386 22392
imp 22393 89
= 2983 19879
imp 22395 89
all 22396
imp 22397 89
+ 19884 394
= 949 22399
imp 22400 89
all 22401
imp 22402 89
imp 22403 89
imp 22398 22404
imp 22405 89
imp 19892 5965
imp 22406 22407
spec 20137 127 20138
spec 22408 1 22409
mp 22394 22410 3102
mp 19756 22411 3102
subst 22382 127 1 22412 3102
intro 22413
= 184 13647
imp 22415 89
all 22416
imp 22417 89
+ 13652 17
= 949 22419
imp 22420 89
all 22421
imp 22422 89
imp 22423 89
imp 22418 22424
imp 22425 89
subst 4267 394 5 22367 4269
subst 22426 5 394 22427 3102
mp 19756 22414 22428
subst 22366 394 5 22367 22429
mp 21835 3102 22430
intro 22431
mp 22306 22354 22432
intro 22433
dne 22434
intro 22435
intro 22436
gen 22437
gen 22438
mp 22117 22305 22439
intro 22440
intro 22441
mp 22131 3102 3102
intro 22443
intro 22444
mp 22133 3102 22445
intro 22446
dne 22447
mp 22131 22442 22448
intro 22449
mp 22127 3102 3102
intro 22451
intro 22452
mp 22133 3102 22453
intro 22454
dne 22455
mp 22127 22450 22456
intro 22457
mp 22134 22458 3102
mp 22304 3102 22459
intro 22460
gen 22461
mp 22136 22297 22462
intro 22463
dne 22464
mp 22120 3102 22465
intro 22466
gen 22467
mp 22096 22113 22468
intro 22469
dne 22470
mp 22094 3102 22471
intro 22472
gen 22473
mp 22047 22087 22474
intro 22475
dne 22476
intro 22477
imp 201 123
imp 6885 22479
spec 139 208 22254
spec 22480 17 22481
spec 117 1 3102
mp 117 22482 22483
mp 453 22484 3102
mp 294 22478 22485
intro 22486
intro 22487
gen 22488
mp 22062 22086 22489
mp 22050 22053 22490
intro 22491
intro 22492
intro 22493
gen 22494
gen 22495
gen 22496
gen 22497
mp 694 22041 22498
intro 22499
+ 500 5
= 22501 394
imp 22502 89
all 22503
imp 22504 89
imp 22505 89
imp 646 22506
imp 22507 89
+ 500 17
= 22509 394
imp 22510 89
all 22511
imp 22512 89
imp 22513 89
imp 490 22514
imp 22515 89
= 695 2969
imp 22517 89
all 22518
imp 22519 89
* 2969 1
+ 22521 127
= 22522 542
imp 22523 89
all 22524
imp 22525 89
imp 22526 89
imp 22520 22527
imp 22528 89
+ 22521 5
= 22530 542
imp 22531 89
all 22532
imp 22533 89
imp 22534 89
imp 20213 22535
imp 22536 89
imp 22537 768
imp 22529 22538
* 3135 1
+ 22540 17
= 22541 549
imp 22542 89
all 22543
imp 22544 89
imp 22545 89
imp 22143 22546
imp 22547 89
+ 22540 5
= 22549 549
imp 22550 89
all 22551
imp 22552 89
imp 22553 89
imp 3139 22554
imp 22555 89
imp 22556 119
imp 22548 22557
all 22558
= 617 720
imp 22560 89
all 22561
imp 22562 89
imp 22563 89
imp 616 22564
imp 22565 89
= 319 720
imp 22567 89
all 22568
imp 22569 89
imp 22570 89
imp 317 22571
imp 22572 89
imp 22573 119
imp 22566 22574
all 22575
all 22576
spec 636 142 3102
spec 22577 332 22578
spec 22559 5 22579
spec 22539 1 22580
imp 20221 22537
* 544 1
+ 22583 5
= 22584 549
imp 22585 89
all 22586
imp 22587 89
imp 22588 89
imp 548 22589
imp 22590 89
imp 558 22591
all 22592
= 720 348
imp 22594 89
all 22595
imp 22596 89
imp 22597 89
imp 337 22598
imp 22599 89
= 339 720
imp 22601 89
all 22602
imp 22603 89
imp 22604 89
imp 337 22605
imp 22606 89
imp 22600 22607
all 22608
all 22609
spec 641 142 3102
spec 22610 127 22611
spec 22593 17 22612
spec 22582 5 22613
mp 499 22614 3102
mp 22516 22581 22615
spec 22582 1 22613
mp 654 22617 3102
mp 22508 22616 22618
intro 22619
intro 22620
gen 22621
gen 22622
gen 22623
gen 22624
gen 22625
mp 661 22500 22626
intro 22627
mp 337 3102 3102
intro 22629
intro 22630
mp 354 3102 22631
intro 22632
dne 22633
mp 337 3102 22634
mp 352 3102 3102
intro 22636
intro 22637
mp 354 3102 22638
intro 22639
dne 22640
spec 22511 1 3102
* 458 5
+ 22643 17
= 22644 1
subst 4277 142 348 3102 4279
= 22644 42
= 500 491
spec 66 333 3102
spec 22648 1 22649
refl 339
law 22651
subst 22647 338 347 22650 22652
subst 22645 348 142 22646 22653
mp 340 22642 22654
intro 22655
mp 22513 3102 22656
intro 22657
gen 22658
mp 351 22641 22659
intro 22660
dne 22661
mp 343 22635 22662
intro 22663
intro 22664
gen 22665
gen 22666
gen 22667
gen 22668
mp 642 22628 22669
intro 22670
imp 603 89
all 22672
+ 598 17
= 599 22674
= 4537 4552
imp 22676 20697
spec 21512 17 21513
spec 22677 598 22678
+ 9107 142
= 22680 1
+ 11342 127
+ 9107 127
= 22682 22683
= 695 593
imp 22685 89
all 22686
imp 22687 89
+ 2218 127
= 22689 542
+ 11342 142
= 22691 542
imp 22692 219
imp 22690 22693
imp 20079 22694
= 2983 3852
imp 22696 89
all 22697
imp 22698 89
+ 2342 142
= 22700 549
* 2097 1
+ 22702 394
= 22703 549
imp 22704 219
imp 22701 22705
imp 22699 22706
all 22707
= 3705 3943
imp 22709 89
all 22710
imp 22711 89
+ 9073 394
= 22713 720
* 3852 1
+ 22715 17
= 22716 720
imp 22717 219
imp 22714 22718
imp 22712 22719
all 22720
all 22721
= 592 4037
imp 22723 89
all 22724
imp 22725 89
+ 9145 127
= 22727 896
* 3943 1
+ 22729 17
= 22730 896
imp 22731 219
imp 22728 22732
imp 22726 22733
all 22734
all 22735
all 22736
all 21444
spec 611 394 3102
spec 22738 142 22739
spec 22737 17 22740
spec 22722 127 22741
spec 22708 1 22742
spec 22695 5 22743
mp 22688 22744 3102
mp 603 22745 3102
mp 600 22746 3102
mp 123 6714 22747
= 2983 2097
imp 22749 89
all 22750
imp 22751 89
= 22680 542
= 22682 542
imp 22754 294
imp 22753 22755
imp 22752 22756
= 3705 3852
imp 22758 89
all 22759
imp 22760 89
+ 2342 394
= 22762 549
+ 22702 142
= 22764 549
imp 22765 219
imp 22763 22766
imp 22761 22767
all 22768
= 3853 3943
imp 22770 89
all 22771
imp 22772 89
+ 9073 542
= 22774 720
imp 22775 22718
imp 22773 22776
all 22777
all 22778
spec 22737 127 22740
spec 22779 17 22780
spec 22769 5 22781
spec 22757 1 22782
mp 597 22783 3102
mp 600 22784 3102
mp 603 22785 3102
mp 219 22748 22786
subst 1399 5 1 22787 5178
subst 1205 1 5 22788 3424
refl 22674
law 22790
subst 22684 5 1 22789 22791
= 1 22689
refl 602
law 22794
subst 22793 602 394 3102 22795
subst 13920 602 22674 22792 22796
subst 22681 394 22674 22797 3102
mp 22675 22679 22798
mp 5937 3102 22799
intro 22800
gen 22801
mp 22673 3102 22802
intro 22803
dne 22804
mp 37 3102 22805
intro 22806
gen 22807
mp 620 3102 22808
intro 22809
dne 22810
intro 22811
mp 628 3102 3102
intro 22813
intro 22814
mp 630 3102 22815
intro 22816
dne 22817
mp 628 22812 22818
intro 22819
mp 317 3102 3102
intro 22821
intro 22822
mp 630 3102 22823
intro 22824
dne 22825
mp 317 22820 22826
intro 22827
mp 631 22828 3102
intro 22829
mp 621 3102 3102
intro 22831
intro 22832
mp 623 3102 22833
intro 22834
dne 22835
mp 621 22830 22836
intro 22837
intro 17293
intro 22839
mp 623 3102 22840
intro 22841
dne 22842
mp 616 22838 22843
intro 22844
mp 624 22845 3102
intro 22846
intro 22847
gen 22848
gen 22849
gen 22850
gen 22851
mp 637 22671 22852
intro 22853
s 22680
+ 22855 1
= 22856 22680
imp 22857 89
all 22858
imp 22859 89
spec 196 599 3102
+ 22689 1
= 22862 22680
imp 22863 89
all 22864
imp 22865 89
= 22856 22689
imp 22867 89
all 22868
imp 22869 89
+ 9479 394
s 22871
+ 22872 1
+ 17749 142
= 22873 22874
imp 22875 89
all 22876
imp 22877 89
+ 22874 1
= 22879 5
imp 22880 89
all 22881
imp 22882 89
= 22873 5
imp 22884 89
all 22885
imp 22886 89
imp 22883 22887
imp 22878 22888
* 3852 142
+ 22890 542
s 22891
+ 22892 1
= 22893 17
imp 22894 89
all 22895
imp 22896 89
= 22893 5
imp 22898 89
all 22899
imp 22900 89
imp 123 22901
imp 22897 22902
all 22903
s 599
spec 140 22905 3102
spec 22904 602 22906
spec 22889 599 22907
+ 9107 593
+ 22909 1
= 22910 22689
imp 22911 89
all 22912
imp 22913 89
= 22856 22909
imp 22915 89
all 22916
imp 22917 89
+ 9479 2097
= 22873 22919
imp 22920 89
all 22921
imp 22922 89
+ 22919 1
= 22924 5
imp 22925 89
all 22926
imp 22927 89
imp 22928 22887
imp 22923 22929
+ 598 591
spec 22904 22931 22906
spec 22930 602 22932
+ 9107 591
+ 22934 1
= 22935 22909
imp 22936 89
all 22937
imp 22938 89
= 22856 22934
imp 22940 89
all 22941
imp 22942 89
+ 9479 593
= 22873 22944
imp 22945 89
all 22946
imp 22947 89
+ 22944 1
= 22949 5
imp 22950 89
all 22951
imp 22952 89
imp 22953 22887
imp 22948 22954
+ 598 313
spec 22904 22956 22906
spec 22955 22931 22957
= 22905 22956
= 22855 1
imp 22960 22887
spec 125 22905 3102
spec 22961 22956 22962
= 1 22934
addS 598 127
law 22965
refl 22956
law 22967
subst 22964 22956 22905 22966 22968
mp 22959 22963 22969
mp 22943 22958 22970
= 17737 9107
imp 22972 89
all 22973
imp 22974 89
+ 9479 1
= 22976 9479
imp 22977 89
all 22978
imp 22979 89
+ 9479 5
= 22949 22981
imp 22982 89
all 22983
imp 22984 89
imp 3580 22985
imp 22980 22986
+ 22890 1
= 22988 22890
imp 22989 89
all 22990
imp 22991 89
+ 22890 17
+ 22993 1
+ 22890 5
= 22994 22995
imp 22996 89
all 22997
imp 22998 89
imp 123 22999
imp 22992 23000
all 23001
+ 12963 1
= 23003 127
imp 23004 89
all 23005
imp 23006 89
+ 12963 17
+ 23008 1
= 23009 150
imp 23010 89
all 23011
imp 23012 89
imp 123 23013
imp 23007 23014
all 23015
all 23016
spec 159 598 3102
spec 23017 598 23018
spec 23002 313 23019
spec 22987 591 23020
spec 107 598 3102
mp 22975 23021 23022
mp 597 23023 3102
mp 22939 22971 23024
mp 22918 22933 23025
+ 2218 1
= 23027 22689
imp 23028 89
all 23029
imp 23030 89
= 22910 2218
imp 23032 89
all 23033
imp 23034 89
= 22924 17749
imp 23036 89
all 23037
imp 23038 89
= 17750 5
imp 23040 89
all 23041
imp 23042 89
imp 23043 22928
imp 23039 23044
+ 22890 3852
+ 23046 1
= 23047 17
imp 23048 89
all 23049
imp 23050 89
= 23047 5
imp 23052 89
all 23053
imp 23054 89
imp 123 23055
imp 23051 23056
all 23057
spec 140 22931 3102
spec 23058 601 23059
spec 23045 602 23060
* 593 183
+ 23062 1
= 23063 2218
imp 23064 89
all 23065
imp 23066 89
= 22910 23062
imp 23068 89
all 23069
imp 23070 89
* 2097 313
= 22924 23072
imp 23073 89
all 23074
imp 23075 89
+ 23072 1
= 23077 5
imp 23078 89
all 23079
imp 23080 89
imp 23081 22928
imp 23076 23082
* 591 6
spec 23058 23084 23059
spec 23083 601 23085
= 22931 23084
= 22909 1
imp 23088 22928
spec 125 22931 3102
spec 23089 23084 23090
= 1 23062
mulS 591 5
law 23093
refl 23084
law 23095
subst 23092 23084 22931 23094 23096
mp 23087 23091 23097
mp 23071 23086 23098
= 23077 2342
imp 23100 89
all 23101
imp 23102 89
imp 6741 23103
imp 9478 23104
= 3853 3852
imp 23106 89
all 23107
imp 23108 89
= 18906 9073
imp 23110 89
all 23111
imp 23112 89
imp 123 23113
imp 23109 23114
all 23115
= 3944 127
imp 23117 89
all 23118
imp 23119 89
* 3943 17
+ 23121 1
= 23122 163
imp 23123 89
all 23124
imp 23125 89
imp 123 23126
imp 23120 23127
all 23128
all 23129
spec 172 591 3102
spec 23130 591 23131
spec 23116 6 23132
spec 23105 1 23133
mp 8467 23134 8615
mp 201 23135 3102
mp 23067 23099 23136
mp 23035 23061 23137
= 602 602
spec 23029 17 3102
mp 23139 23140 22795
intro 23141
mp 23031 23138 23142
mp 22914 23026 23143
mp 22870 22908 23144
= 602 599
= 22689 1
imp 23147 22883
spec 125 602 3102
spec 23148 599 23149
= 1 22680
refl 599
law 23152
subst 23151 599 394 3102 23153
subst 23147 394 599 23154 3102
mp 23146 23150 23155
mp 22866 23145 23156
mp 22860 22861 23157
intro 23158
mp 201 23159 19582
intro 23160
dne 23161
intro 23162
intro 23163
intro 23164
gen 23165
gen 23166
gen 23167
gen 23168
gen 23169
gen 23170
mp 612 22854 23171
intro 23172
mp 219 18286 16991
subst 1205 1 5 3102 3424
mp 119 3336 23175
mp 123 3102 23176
intro 23177
mp 1321 23174 23178
intro 23179
gen 23180
gen 23181
mp 590 23173 23182
intro 23183
+ 5 347
= 23185 142
spec 7518 347 3102
* 5 458
+ 17 23188
= 23189 1
spec 6755 347 10913
subst 23190 348 142 22646 23191
mp 23186 23187 23192
intro 23193
mp 7520 3102 23194
intro 23195
gen 23196
mp 351 22641 23197
intro 23198
dne 23199
intro 23200
gen 23201
gen 23202
gen 23203
gen 23204
mp 587 23184 23205
intro 23206
* 1913 1
* 2969 17
s 23209
= 23208 23210
imp 23211 89
all 23212
imp 23213 89
imp 786 23214
all 23215
imp 23216 89
all 23217
imp 219 398
imp 259 23219
all 23220
* 13527 1
* 878 17
s 23223
= 23222 23224
imp 23225 89
all 23226
imp 23227 89
imp 453 23228
all 23229
imp 23230 89
all 23231
imp 23232 89
imp 23221 23233
imp 389 23234
spec 472 17 3102
spec 23235 5 23236
mp 523 23237 3102
mp 530 23238 3102
+ 2974 127
= 5 23240
imp 23241 89
all 23242
imp 23243 89
imp 23244 89
imp 22520 23245
imp 23246 89
imp 729 21835
imp 713 23248
all 23249
all 23250
imp 23251 89
imp 23247 23252
imp 23253 89
imp 23254 89
all 23255
imp 23256 89
s 22643
* 457 394
+ 23259 17
* 23258 23260
+ 394 23261
= 23262 492
imp 23263 89
all 23264
imp 23265 89
imp 23266 89
imp 490 23267
imp 23268 89
* 3135 127
s 23270
* 3134 549
+ 23272 142
* 23271 23273
+ 549 23274
= 23275 551
imp 23276 89
all 23277
imp 23278 89
imp 23279 89
imp 548 23280
imp 23281 89
imp 558 23282
imp 541 23283
all 23284
all 23285
imp 23286 89
imp 23269 23287
imp 23288 89
s 338
* 332 142
+ 23291 5
* 23290 23292
+ 142 23293
spec 23255 23294 3102
= 25 457
imp 23296 89
all 23297
imp 23298 89
spec 17837 332 17838
= 143 457
imp 23301 89
all 23302
imp 23303 89
imp 4346 136
imp 21408 23305
spec 6898 127 6899
spec 23306 332 23307
mp 14805 23308 3102
+ 862 1
= 23310 457
imp 23311 89
all 23312
imp 23313 89
= 143 862
imp 23315 89
all 23316
imp 23317 89
= 3114 1014
imp 23319 89
all 23320
imp 23321 89
+ 1014 1
= 23323 5
imp 23324 89
all 23325
imp 23326 89
imp 23327 4346
imp 23322 23328
spec 8139 9604 8140
spec 23329 332 23330
= 127 9604
spec 16871 9604 16872
= 1 862
spec 56 127 3102
refl 9604
law 23336
subst 23334 9604 127 23335 23337
mp 23332 23333 23338
mp 23318 23331 23339
= 23323 598
imp 23341 89
all 23342
imp 23343 89
imp 4346 23344
imp 5451 23345
= 246 593
imp 23347 89
all 23348
imp 23349 89
+ 9227 1
= 23351 2218
imp 23352 89
all 23353
imp 23354 89
imp 123 23355
imp 23350 23356
all 23357
= 23351 163
imp 23359 89
all 23360
imp 23361 89
imp 123 23362
imp 523 23363
all 23364
all 23365
spec 172 51 3102
spec 23366 183 23367
spec 23358 127 23368
spec 23346 127 23369
mp 11588 23370 11597
mp 3113 23371 4688
mp 23314 23340 23372
mp 23304 23309 23373
mp 23299 23300 23374
mp 490 3102 23375
* 1 23292
+ 23377 142
* 23378 333
+ 23379 5
= 23294 23380
spec 23264 23378 3102
s 500
* 23383 23260
+ 394 23384
* 1 23260
+ 23386 394
* 23387 458
+ 23388 17
= 23385 23389
s 22521
* 2968 542
+ 23392 5
* 23391 23393
+ 542 23394
* 1 23393
+ 23396 542
* 23397 2969
+ 23398 5
= 23395 23399
all 23400
s 22540
* 3134 17
+ 23403 5
* 23402 23404
+ 17 23405
* 1 23404
+ 23407 17
* 23408 3135
+ 23409 5
= 23406 23410
all 23411
all 23412
spec 485 332 3102
spec 23413 142 23414
spec 23401 5 23415
spec 23390 1 23416
mp 23381 23382 23417
intro 23418
mp 23266 23376 23419
intro 23420
mp 23269 3102 23421
= 22583 23274
imp 23423 89
all 23424
imp 23425 89
* 914 1
= 23427 5
imp 23428 89
all 23429
imp 23430 89
+ 720 5
= 23432 13145
imp 23433 89
all 23434
imp 23435 89
imp 23436 89
imp 13144 23437
imp 23438 89
imp 23431 23439
imp 13152 23440
+ 23392 127
* 23210 23442
= 184 7672
imp 23444 89
all 23445
imp 23446 89
+ 7677 17
= 896 23448
imp 23449 89
all 23450
imp 23451 89
imp 23452 89
imp 23447 23453
imp 23454 89
* 7672 1
= 23456 5
imp 23457 89
all 23458
imp 23459 89
+ 896 5
= 23461 23448
imp 23462 89
all 23463
imp 23464 89
imp 23465 89
imp 23447 23466
imp 23467 89
imp 23460 23468
imp 23455 23469
all 23470
* 898 1
= 23472 5
imp 23473 89
all 23474
imp 23475 89
+ 903 5
= 23477 905
imp 23478 89
all 23479
imp 23480 89
imp 23481 89
imp 902 23482
imp 23483 89
imp 23476 23484
imp 912 23485
all 23486
all 23487
+ 949 5
= 23489 492
imp 23490 89
all 23491
imp 23492 89
imp 23493 89
imp 490 23494
imp 23495 89
imp 504 23496
imp 20311 23497
all 23498
all 23499
all 23500
spec 518 542 3102
spec 23501 394 23502
spec 23488 5 23503
spec 23471 1 23504
spec 23441 23443 23505
mp 558 23506 3102
= 22583 23271
imp 23508 89
all 23509
imp 23510 89
* 3181 142
s 23512
= 23427 23513
imp 23514 89
all 23515
imp 23516 89
* 23513 5
= 23427 23518
imp 23519 89
all 23520
imp 23521 89
imp 23517 23522
= 23456 17
imp 23524 89
all 23525
imp 23526 89
= 23456 69
imp 23528 89
all 23529
imp 23530 89
imp 23527 23531
all 23532
spec 279 1913 3102
spec 23533 23210 23534
spec 23523 23442 23535
* 13501 1
= 23537 23513
imp 23538 89
all 23539
imp 23540 89
imp 4455 23541
spec 23542 5 3102
mp 541 23543 3102
mp 23511 23536 23544
mp 23426 23507 23545
intro 23546
intro 23547
gen 23548
gen 23549
mp 23286 23422 23550
intro 23551
mp 23289 23295 23552
intro 23553
mp 23257 3102 23554
intro 23555
gen 23556
mp 23218 23239 23557
intro 23558
dne 23559
intro 23560
intro 23561
intro 23562
gen 23563
gen 23564
gen 23565
gen 23566
mp 582 23207 23567
intro 23568
mp 490 3102 3102
intro 23570
intro 23571
mp 498 3102 23572
intro 23573
dne 23574
mp 490 3102 23575
mp 496 3102 3102
intro 23577
intro 23578
mp 498 3102 23579
intro 23580
dne 23581
= 4287 23240
imp 23583 89
all 23584
imp 23585 89
= 22521 17
imp 23587 89
all 23588
+ 3140 142
= 10283 23590
imp 23591 89
all 23592
imp 23593 89
* 8 2969
+ 23595 127
= 4287 23596
spec 23592 8 3102
* 18 3135
+ 23599 142
= 4552 23600
* 5 2969
+ 23602 127
refl 542
law 23604
subst 13689 542 23603 3102 23605
* 17 3135
+ 23607 142
+ 23608 1
= 23609 23600
* 3135 5
= 1 23611
refl 22521
law 23613
subst 23612 22521 17 3102 23614
subst 1501 17 22521 23615 5481
+ 23608 23611
= 23617 1
* 1 5110
* 5 5110
+ 7340 127
+ 23620 23621
+ 5 23622
+ 7273 23623
+ 23619 23624
+ 1 23625
= 1 23600
= 23600 1
+ 23620 7340
+ 5 23629
+ 7273 23630
+ 23619 23631
+ 1 23632
+ 23633 127
* 5 14439
* 17 14439
+ 23636 7345
+ 17 23637
+ 2439 23638
+ 23635 23639
+ 5 23640
+ 23641 142
= 23642 1
+ 23632 127
+ 1 23644
+ 23640 142
+ 5 23646
= 23647 8
= 23646 1
+ 23631 127
+ 23619 23650
+ 23639 142
+ 23635 23652
+ 23635 1
= 23653 23654
= 23652 1
+ 23630 127
+ 7273 23657
+ 23638 142
+ 2439 23659
= 23660 7283
= 23659 1
+ 23629 127
+ 5 23663
+ 23637 142
+ 17 23665
= 23666 25
+ 23637 1
+ 23636 7346
= 23668 23669
* 542 549
* 127 23671
+ 23672 5
+ 23673 1
+ 23672 8
= 23674 23675
all 23676
spec 23 23620 3102
spec 23677 7340 23678
spec 23670 127 23679
refl 23664
law 23681
subst 23667 23663 23622 23680 23682
+ 23638 1
+ 17 23668
= 23684 23685
spec 10860 23629 10861
spec 23686 127 23687
subst 23662 23664 23623 23683 23688
refl 23658
law 23690
subst 23661 23657 23623 23689 23691
+ 23639 1
+ 2439 23684
= 23693 23694
+ 16061 5
+ 23696 1
+ 16061 8
= 23697 23698
all 23699
spec 23 7273 3102
spec 23700 23630 23701
spec 23695 127 23702
subst 23656 23658 23624 23692 23703
refl 23651
law 23705
subst 23655 23650 23624 23704 23706
+ 23640 1
+ 23635 23693
= 23708 23709
* 17 23671
+ 23711 5
+ 23712 1
+ 23711 8
= 23713 23714
all 23715
spec 23 23619 3102
spec 23716 23631 23717
spec 23710 127 23718
subst 23649 23651 23625 23707 23719
refl 23645
law 23721
subst 23648 23644 23625 23720 23722
+ 23641 1
+ 5 23708
= 23724 23725
spec 22 23632 5058
spec 23726 127 23727
subst 23643 23645 23626 23723 23728
= 23600 4537
= 23599 1
+ 5110 394
+ 51 23732
* 13 23733
+ 14439 542
+ 51 23735
* 6803 23736
= 23737 1
+ 23619 7273
+ 1 23739
+ 23740 23630
+ 23635 2439
+ 5 23742
+ 23743 23638
= 23744 1
+ 23739 23630
+ 1 23746
+ 23742 23638
+ 5 23748
= 23749 8
+ 23742 1
+ 23635 7283
= 23751 23752
spec 23716 7273 23717
spec 23753 23630 23754
refl 23747
law 23756
subst 23750 23746 23632 23755 23757
+ 23743 1
+ 5 23751
= 23759 23760
spec 22 23739 5058
spec 23761 23630 23762
subst 23745 23747 23633 23758 23763
* 1 23733
* 5 23733
+ 23765 23766
* 5 23736
* 17 23736
+ 23768 23769
= 23770 1
+ 23740 23766
+ 23743 23769
= 23773 23759
= 23769 1
* 5 23732
+ 11066 23776
* 17 23735
+ 14156 23778
= 23779 1
+ 5 23776
+ 17 23778
= 23782 25
+ 14439 1
* 17 23784
+ 23636 70
= 23785 23786
* 127 8
+ 163 268
= 23788 23789
all 23790
spec 74 5 3102
spec 23791 5110 23792
spec 23787 394 23793
refl 23781
law 23795
subst 23783 23776 23629 23794 23796
+ 1 23778
= 23779 23798
refl 23777
law 23800
subst 23799 11066 5 17900 23801
subst 23780 23781 23630 23797 23802
* 17 246
+ 14156 70
= 23804 23805
spec 23791 51 23792
spec 23806 23732 23807
subst 23775 23777 23630 23803 23808
refl 23772
law 23810
subst 23774 23766 23630 23809 23811
+ 1 23769
= 23770 23813
= 23768 1
* 1 23732
+ 52 23816
* 5 23735
+ 11066 23818
= 23819 1
+ 1 23816
+ 5 23818
= 23822 8
* 5 23784
+ 23635 59
= 23824 23825
spec 73 5110 11076
spec 23826 394 23827
refl 23821
law 23829
subst 23823 23816 23739 23828 23830
+ 1 23818
= 23819 23832
refl 23817
law 23834
subst 23833 52 1 11084 23835
subst 23820 23821 23740 23831 23836
spec 11091 23732 11092
subst 23815 23817 23740 23837 23838
refl 23767
law 23840
subst 23814 23765 23740 23839 23841
subst 23771 23772 23741 23812 23842
* 6803 1
+ 59 70
= 23844 23845
spec 80 1 3102
spec 79 5 23847
spec 23846 23733 23848
subst 23738 23767 23741 23843 23849
subst 23738 23741 23633 23764 23850
* 13 2969
* 6803 3135
= 23853 23844
= 3135 1
+ 23732 51
+ 23735 51
= 23857 1
+ 51 394
+ 5110 23859
+ 14439 246
+ 51 23784
= 23861 23862
+ 23671 8
+ 23671 1
+ 5 23865
= 23864 23866
all 23867
spec 34 5110 3102
spec 23868 51 23869
spec 23863 394 23870
+ 5110 11023
+ 542 51
+ 14439 23873
= 23874 23784
spec 16390 51 16391
refl 23872
law 23877
subst 23875 11023 23859 23876 23878
+ 23735 1
+ 14439 3160
= 23880 23881
+ 23671 5
+ 23883 1
= 23884 23864
all 23885
spec 23 5110 3102
spec 23886 394 23887
spec 23882 51 23888
subst 23858 23872 23860 23879 23889
subst 23858 23860 23733 23871 23890
s 23732
= 1 23857
+ 23732 0
s 23894
+ 23735 0
s 23896
= 23897 208
add0 23732
law 23899
refl 23895
law 23901
subst 23898 23894 23732 23900 23902
addS 23732 0
law 23904
subst 23858 23895 23892 23903 23905
refl 23856
law 23907
subst 23893 23856 23892 23906 23908
= 3135 208
= 3134 1
* 11016 394
* 23859 542
= 23913 1
+ 394 5110
spec 16390 5110 16391
+ 1014 5110
+ 847 14439
+ 1 14439
= 23918 23919
spec 56 394 3102
refl 23917
law 23922
subst 23920 1014 394 23921 23923
* 23859 1
+ 55 1588
= 23925 23926
spec 11007 142 11008
spec 23927 394 23928
subst 23914 23917 23915 23924 23929
subst 23914 23915 23732 23916 23930
= 3134 7314
= 593 1
= 1 11023
= 11023 1
= 10571 208
add0 142
law 23937
refl 18863
law 23939
subst 23936 7206 142 23938 23940
addS 142 0
law 23942
subst 23935 18863 591 23941 23943
refl 10850
law 23945
subst 23934 10850 591 23944 23946
subst 23933 10850 11016 11026 23947
refl 2968
law 23949
subst 23932 591 11016 23948 23950
subst 23911 23912 23732 23931 23951
refl 2969
law 23953
subst 23910 2968 23732 23952 23954
subst 23855 23892 23856 23909 23955
subst 23855 23856 23733 23891 23956
refl 23852
law 23958
subst 23854 2969 23733 23957 23959
= 23599 3140
refl 23595
law 23962
subst 23961 8 13 16749 23963
subst 23731 23852 23734 23960 23964
subst 23731 23734 23633 23851 23965
refl 23596
law 23967
subst 23730 23595 23633 23966 23968
subst 23628 23634 23626 23729 23969
subst 23627 23596 23626 23970 23968
+ 23623 23740
+ 7345 142
+ 23636 23973
+ 17 23974
+ 23975 23743
= 23976 1
+ 7273 23622
+ 23619 23978
+ 1 23979
+ 5 23980
+ 2439 23974
+ 23635 23982
+ 5 23983
+ 17 23984
= 23985 1
+ 5 23979
+ 1 23987
+ 17 23983
+ 5 23989
= 23990 8
= 23989 1
+ 5 23978
+ 23619 23993
+ 17 23982
+ 23635 23995
= 23996 23654
+ 17 7283
+ 2439 25
= 23998 23999
spec 10845 7273 10846
spec 24000 23622 24001
refl 23994
law 24003
subst 23997 23993 23624 24002 24004
+ 17 23654
+ 23635 25
= 24006 24007
spec 10845 23619 10846
spec 24008 23978 24009
subst 23992 23994 23625 24005 24010
refl 23988
law 24012
subst 23991 23987 23625 24011 24013
spec 10845 1 10846
spec 32 23979 24015
subst 23986 23988 23626 24014 24016
+ 23622 23740
+ 5 24018
+ 23974 23743
+ 17 24020
= 24021 25
= 24020 1
+ 7273 23621
+ 23619 24024
+ 1 24025
+ 23620 24026
+ 2439 23973
+ 23635 24028
+ 5 24029
+ 23636 24030
= 24031 1
+ 23620 24025
+ 1 24033
+ 23636 24029
+ 5 24035
= 24036 8
= 24035 1
+ 23620 24024
+ 23619 24039
+ 23636 24028
+ 23635 24041
= 24042 23654
+ 23636 7283
+ 23636 1
+ 2439 24045
= 24044 24046
+ 23672 1
+ 5 24048
= 23675 24049
all 24050
spec 34 23620 3102
spec 24051 7273 24052
spec 24047 23621 24053
refl 24040
law 24055
subst 24043 24039 23978 24054 24056
+ 23636 23654
+ 23635 24045
= 24058 24059
spec 24051 23619 24052
spec 24060 24024 24061
subst 24038 24040 23979 24057 24062
refl 24034
law 24064
subst 24037 24033 23979 24063 24065
+ 23636 8
+ 5 24045
= 24067 24068
spec 24051 1 24052
spec 24069 24025 24070
subst 24032 24034 23980 24066 24071
+ 23621 23740
+ 23620 24073
+ 23973 23743
+ 23636 24075
= 24076 24045
= 24075 1
+ 23619 7281
+ 1 24079
+ 7340 24080
+ 2439 142
+ 23635 24082
+ 5 24083
+ 7345 24084
= 24085 1
+ 7340 24079
+ 1 24087
+ 7345 24083
+ 5 24089
= 24090 8
= 24089 1
+ 7340 7281
+ 23619 24093
+ 7345 24082
+ 23635 24095
= 24096 23654
+ 7345 7283
+ 2439 7346
= 24098 24099
+ 15993 8
+ 15993 1
+ 5 24102
= 24101 24103
all 24104
spec 34 7340 3102
spec 24105 7273 24106
spec 24100 127 24107
refl 24094
law 24109
subst 24097 24093 24024 24108 24110
+ 7345 23654
+ 23635 7346
= 24112 24113
spec 24105 23619 24106
spec 24114 7281 24115
subst 24092 24094 24025 24111 24116
refl 24088
law 24118
subst 24091 24087 24025 24117 24119
+ 7345 8
+ 5 7346
= 24121 24122
spec 24105 1 24106
spec 24123 24079 24124
subst 24086 24088 24026 24120 24125
+ 127 23740
+ 7340 24127
+ 142 23743
+ 7345 24129
= 24130 7346
= 24129 1
+ 127 23739
+ 1 24133
+ 142 23742
+ 5 24135
= 24136 8
= 24135 1
+ 23619 7294
+ 23635 7296
= 24140 23654
refl 24139
law 24142
subst 24141 7294 7281 7299 24143
+ 142 23654
+ 23635 143
= 24145 24146
spec 10906 23619 10907
spec 24147 7273 24148
subst 24138 24139 24079 24144 24149
refl 24134
law 24151
subst 24137 24133 24079 24150 24152
spec 10906 1 10907
spec 7289 23739 24154
subst 24132 24134 24080 24153 24155
refl 24128
law 24157
subst 24131 24127 24080 24156 24158
+ 23973 1
+ 7345 143
= 24160 24161
+ 15993 5
+ 24163 1
= 24164 24101
all 24165
spec 23 7340 3102
spec 24166 127 24167
spec 24162 23740 24168
subst 24078 24128 24081 24159 24169
subst 24078 24081 24026 24126 24170
refl 24074
law 24172
subst 24077 24073 24026 24171 24173
+ 23974 1
+ 23636 24160
= 24175 24176
spec 23677 23621 23678
spec 24177 23740 24178
subst 24023 24074 24027 24174 24179
subst 24023 24027 23980 24072 24180
refl 24019
law 24182
subst 24022 24018 23980 24181 24183
+ 23975 1
+ 17 24175
= 24185 24186
spec 10860 23622 10861
spec 24187 23740 24188
subst 23977 24019 23981 24184 24189
subst 23977 23981 23626 24017 24190
+ 23623 22521
+ 23975 23611
= 24193 24185
= 23611 1
* 23733 1
* 23736 5
= 24197 1
* 23732 1
+ 55 24199
* 23735 5
+ 1988 24201
= 24202 1
+ 1 24199
+ 5 24201
= 24205 8
= 24201 1
+ 14643 1588
* 14439 5
+ 24209 2817
= 24210 1
+ 23619 1588
+ 23635 2817
= 24213 23654
refl 24212
law 24215
subst 24214 1588 7273 7317 24216
= 24210 17011
= 24209 1
* 142 7273
* 394 2439
= 24221 1
* 5084 394
* 7340 1
* 5 1588
= 24224 24225
spec 85 142 14712
spec 24226 394 24227
* 1620 394
* 1586 542
= 24230 7314
refl 24229
law 24232
subst 24231 1620 5084 10967 24233
= 1 24230
spec 19608 1 19609
spec 14628 394 24236
subst 24235 24229 24220 24237 24233
subst 24222 24229 24223 24234 24238
subst 24222 24223 23619 24228 24239
* 394 2817
= 24241 1588
refl 14644
law 24243
subst 24242 1588 7273 7317 24244
* 14439 1
* 394 2819
= 24246 24247
spec 19608 394 19609
spec 24248 1 24249
subst 24219 14644 24220 24245 24250
subst 24219 24220 23619 24240 24251
refl 24208
law 24253
subst 24218 14643 23619 24252 24254
subst 24211 24212 23739 24217 24255
* 23735 1
+ 24246 2819
= 24257 24258
* 23883 1
* 23671 1
+ 24261 59
= 24260 24262
all 24263
spec 80 5110 3102
spec 24264 394 24265
spec 24259 1 24266
subst 24207 24208 23739 24256 24267
refl 24204
law 24269
subst 24206 24199 23739 24268 24270
+ 1 24201
= 24202 24272
refl 24200
law 24274
subst 24273 55 1 10996 24275
subst 24203 24204 23740 24271 24276
* 23736 1
+ 55 24257
= 24278 24279
spec 11007 23732 11008
spec 24280 1 24281
subst 24198 24200 23740 24277 24282
= 23611 64
subst 24284 2969 23733 23957 23614
subst 24195 24196 23740 24283 24285
refl 24192
law 24287
subst 24194 22521 23740 24286 24288
+ 1 23611
= 23617 24290
= 23608 1
= 23608 4537
= 23607 1
= 23607 70
refl 23602
law 24296
subst 24295 2969 23733 23957 24297
subst 24294 23766 23630 23809 24298
refl 23603
law 24300
subst 24293 23602 23630 24299 24301
subst 24292 23657 23623 23689 24302
+ 23603 22521
refl 24304
law 24305
subst 24291 23603 23623 24303 24306
subst 23618 24192 23972 24289 24307
subst 23618 23972 23626 24191 24308
subst 23618 23626 23596 23971 24309
subst 23610 22521 17 23616 24310
subst 23601 23603 542 23606 24311
mp 23597 23598 24312
intro 24313
mp 23594 3102 24314
intro 24315
gen 24316
mp 23589 3102 24317
intro 24318
dne 24319
mp 23586 3102 24320
intro 24321
gen 24322
mp 495 23582 24323
intro 24324
dne 24325
mp 509 23576 24326
intro 24327
intro 24328
intro 24329
gen 24330
gen 24331
gen 24332
gen 24333
gen 24334
mp 519 23569 24335
intro 24336
* 696 752
+ 127 24338
= 24339 1
* 1 8317
* 17 17914
* 1 24342
+ 17 929
+ 5 24344
+ 24343 24345
+ 14696 24346
+ 24341 24347
+ 64 24348
* 5 752
+ 24350 127
* 24351 591
+ 24352 17
= 1 24353
= 24353 1
+ 24343 24344
+ 14696 24356
+ 24341 24357
+ 64 24358
+ 24359 5
* 5 945
* 127 17962
* 5 24362
+ 127 5030
+ 24363 24364
+ 14598 24365
+ 24361 24366
+ 1069 24367
+ 24368 17
= 24369 1
+ 24358 5
+ 64 24371
+ 24367 17
+ 1069 24373
+ 1069 1
= 24374 24375
= 24373 1
+ 24357 5
+ 24341 24378
+ 24366 17
+ 24361 24380
+ 24361 1
= 24381 24382
= 24380 1
+ 24356 5
+ 14696 24385
+ 24365 17
+ 14598 24387
+ 14598 1
= 24388 24389
= 24387 1
+ 24344 5
+ 24343 24392
+ 24364 17
+ 24363 24394
+ 24363 1
= 24395 24396
= 24394 1
+ 5 929
+ 17 24399
+ 127 25
+ 17 128
= 24401 24402
spec 7290 5 7291
spec 24403 929 24404
+ 929 5
+ 17 24406
+ 5030 17
+ 127 24408
= 24409 128
spec 5049 5 5050
refl 24407
law 24412
subst 24410 24406 24399 24411 24413
+ 24364 1
+ 127 5047
= 24415 24416
spec 7307 929 7308
spec 24417 5 24418
subst 24398 24407 24400 24414 24419
subst 24398 24400 24345 24405 24420
refl 24393
law 24422
subst 24397 24392 24345 24421 24423
+ 24365 1
+ 24363 24415
= 24425 24426
* 142 18063
* 17 24428
+ 24429 5
+ 24430 1
+ 24429 8
= 24431 24432
all 24433
spec 23 24343 3102
spec 24434 24344 24435
spec 24427 5 24436
subst 24391 24393 24346 24424 24437
refl 24386
law 24439
subst 24390 24385 24346 24438 24440
+ 24366 1
+ 14598 24425
= 24442 24443
* 17 5110
+ 24445 5
+ 24446 1
+ 24445 8
= 24447 24448
all 24449
spec 23 14696 3102
spec 24450 24356 24451
spec 24444 5 24452
subst 24384 24386 24347 24441 24453
refl 24379
law 24455
subst 24383 24378 24347 24454 24456
+ 24367 1
+ 24361 24442
= 24458 24459
* 17 14296
+ 24461 5
+ 24462 1
+ 24461 8
= 24463 24464
all 24465
spec 23 24341 3102
spec 24466 24357 24467
spec 24460 5 24468
subst 24377 24379 24348 24457 24469
refl 24372
law 24471
subst 24376 24371 24348 24470 24472
+ 24368 1
+ 1069 24458
= 24474 24475
+ 24406 1
+ 929 8
= 24477 24478
all 24479
spec 23 64 3102
spec 24480 24358 24481
spec 24476 5 24482
subst 24370 24372 24349 24473 24483
= 24353 42
= 24352 1
+ 14696 17
+ 64 24487
* 24488 5284
+ 14598 127
+ 1069 24490
* 24491 11016
= 24492 1
+ 64 24341
+ 24494 24357
+ 1069 24361
+ 24496 1
+ 1069 24382
= 24497 24498
spec 24480 24341 24481
spec 24499 24357 24500
* 64 5284
* 24487 5284
+ 24502 24503
* 1069 11016
* 24490 11016
+ 24505 24506
= 24507 1
+ 24494 24503
+ 24496 24506
= 24510 24497
= 24506 1
+ 14696 24343
+ 24513 24344
+ 14598 24363
+ 24515 1
+ 14598 24396
= 24516 24517
spec 24450 24343 24451
spec 24518 24344 24519
* 14696 5284
* 17 5284
+ 24521 24522
* 14598 11016
* 127 11016
+ 24524 24525
= 24526 1
+ 24513 24522
+ 24515 24525
= 24529 24516
= 24525 1
+ 14156 929
+ 5289 5030
= 24533 5048
refl 24532
law 24535
subst 24534 14156 17 14157 24536
* 127 246
+ 5289 268
= 24538 24539
* 142 8
+ 761 1620
= 24541 24542
all 24543
spec 74 17 3102
spec 24544 51 24545
spec 24540 127 24546
subst 24531 24532 24344 24537 24547
refl 24528
law 24549
subst 24530 24522 24344 24548 24550
+ 1 24525
= 24526 24552
= 24524 1
* 14696 51
* 14696 127
+ 24555 24556
* 14598 51
* 14598 142
+ 24558 24559
= 24560 1
+ 14696 24556
+ 14598 24559
= 24563 24389
= 24559 1
* 929 127
* 1 24566
* 5030 142
* 5 24568
= 24569 59
spec 14764 127 14765
refl 24567
law 24572
subst 24570 24566 24342 24571 24573
* 14598 1
* 5 14762
= 24575 24576
spec 85 929 14712
spec 24577 127 24578
subst 24565 24567 24343 24574 24579
refl 24562
law 24581
subst 24564 24556 24343 24580 24582
+ 1 24559
= 24560 24584
spec 53 14696 3102
refl 24557
law 24587
subst 24585 24555 14696 24586 24588
subst 24561 24562 24513 24583 24589
* 14598 246
+ 24558 24575
= 24591 24592
* 24445 8
* 24445 5
* 24445 1
+ 24595 24596
= 24594 24597
all 24598
spec 74 14696 3102
spec 24599 51 24600
spec 24593 127 24601
subst 24554 24557 24513 24590 24602
refl 24523
law 24604
subst 24553 24521 24513 24603 24605
subst 24527 24528 24514 24551 24606
* 24490 1
+ 24575 268
= 24608 24609
* 24446 1
+ 24596 59
= 24611 24612
all 24613
spec 80 14696 3102
spec 24614 17 24615
spec 24610 5284 24616
subst 24512 24523 24514 24607 24617
subst 24512 24514 24357 24520 24618
refl 24509
law 24620
subst 24511 24503 24357 24619 24621
+ 1 24506
= 24507 24623
= 24505 1
* 64 51
* 64 127
+ 24626 24627
* 1069 51
* 1069 142
+ 24629 24630
= 24631 1
+ 64 24627
+ 1069 24630
= 24634 24375
* 1069 1
* 5 70
= 24636 24637
spec 85 5 14712
spec 24638 127 24639
refl 24633
law 24641
subst 24635 24627 24341 24640 24642
+ 1 24630
= 24631 24644
spec 53 64 3102
refl 24628
law 24647
subst 24645 24626 64 24646 24648
subst 24632 24633 24494 24643 24649
* 1069 246
+ 24629 24636
= 24651 24652
* 929 8
* 929 5
+ 24655 14734
= 24654 24656
all 24657
spec 74 64 3102
spec 24658 51 24659
spec 24653 127 24660
subst 24625 24628 24494 24650 24661
refl 24504
law 24663
subst 24624 24502 24494 24662 24664
subst 24508 24509 24495 24622 24665
* 24491 1
+ 24636 24608
= 24667 24668
* 24406 1
+ 14734 59
= 24670 24671
all 24672
spec 80 64 3102
spec 24673 24487 24674
spec 24669 5284 24675
subst 24493 24504 24495 24666 24676
subst 24493 24495 24359 24501 24677
* 24488 313
* 24491 591
= 24680 24667
refl 24679
law 24682
subst 24681 313 5284 18874 24683
* 1 591
= 24352 24685
= 24351 1
+ 64 14696
+ 24688 17
+ 1069 14598
+ 24690 1
+ 1069 24389
= 24691 24692
spec 24480 14696 24481
spec 24693 17 24694
= 24351 4552
= 24350 1
* 1 24399
* 5 25
+ 1069 59
= 24699 24700
spec 73 5 11076
spec 24701 929 24702
= 24350 59
= 752 1
= 752 42
refl 475
law 24707
subst 24706 378 929 5087 24708
subst 24705 24406 24399 24411 24709
refl 478
law 24711
subst 24704 475 24399 24710 24712
subst 24697 24698 24688 24703 24713
refl 479
law 24715
subst 24696 478 24688 24714 24716
subst 24687 24689 24488 24695 24717
refl 480
law 24719
subst 24686 479 24488 24718 24720
subst 24486 24679 24489 24684 24721
subst 24486 24489 24359 24678 24722
refl 481
law 24724
subst 24485 480 24359 24723 24725
subst 24355 24360 24349 24484 24726
subst 24354 481 24349 24727 24725
+ 24343 24399
+ 14696 24729
+ 24341 24730
+ 64 24731
+ 17 24732
+ 17 5030
+ 24363 24734
+ 14598 24735
+ 24361 24736
+ 1069 24737
+ 127 24738
= 24739 1
+ 17 24731
+ 64 24741
+ 127 24737
+ 1069 24743
= 24744 24375
= 24743 1
+ 17 24730
+ 24341 24747
+ 127 24736
+ 24361 24749
= 24750 24382
= 24749 1
+ 17 24729
+ 14696 24753
+ 127 24735
+ 14598 24755
= 24756 24389
= 24755 1
+ 24343 24400
+ 127 24734
+ 24363 24760
= 24761 24396
refl 24759
law 24763
subst 24762 24400 24345 24405 24764
+ 127 24396
+ 24363 128
= 24766 24767
spec 7290 24343 7291
spec 24768 24399 24769
subst 24758 24759 24346 24765 24770
refl 24754
law 24772
subst 24757 24753 24346 24771 24773
+ 127 24389
+ 14598 128
= 24775 24776
spec 7290 14696 7291
spec 24777 24729 24778
subst 24752 24754 24347 24774 24779
refl 24748
law 24781
subst 24751 24747 24347 24780 24782
+ 127 24382
+ 24361 128
= 24784 24785
spec 7290 24341 7291
spec 24786 24730 24787
subst 24746 24748 24348 24783 24788
refl 24742
law 24790
subst 24745 24741 24348 24789 24791
+ 127 24375
+ 1069 128
= 24793 24794
spec 7290 64 7291
spec 24795 24731 24796
subst 24740 24742 24349 24792 24797
= 24339 128
= 24338 1
+ 1 2532
+ 51 24801
* 24802 24399
+ 5 14338
+ 51 24804
* 24805 24734
= 24806 1
+ 24341 24513
+ 64 24808
+ 24399 24809
+ 24361 24515
+ 1069 24811
+ 24734 24812
= 24813 1
+ 24343 929
+ 14696 24815
+ 24341 24816
+ 64 24817
+ 5 24818
+ 24363 5030
+ 14598 24820
+ 24361 24821
+ 1069 24822
+ 17 24823
= 24824 1
+ 5 24817
+ 64 24826
+ 17 24822
+ 1069 24828
= 24829 24375
= 24828 1
+ 5 24816
+ 24341 24832
+ 17 24821
+ 24361 24834
= 24835 24382
= 24834 1
+ 5 24815
+ 14696 24838
+ 17 24820
+ 14598 24840
= 24841 24389
+ 17 24396
+ 24363 25
= 24843 24844
spec 10845 24343 10846
spec 24845 929 24846
refl 24839
law 24848
subst 24842 24838 24729 24847 24849
+ 17 24389
+ 14598 25
= 24851 24852
spec 10845 14696 10846
spec 24853 24815 24854
subst 24837 24839 24730 24850 24855
refl 24833
law 24857
subst 24836 24832 24730 24856 24858
+ 17 24382
+ 24361 25
= 24860 24861
spec 10845 24341 10846
spec 24862 24816 24863
subst 24831 24833 24731 24859 24864
refl 24827
law 24866
subst 24830 24826 24731 24865 24867
+ 17 24375
+ 1069 25
= 24869 24870
spec 10845 64 10846
spec 24871 24817 24872
subst 24825 24827 24732 24868 24873
+ 929 24809
+ 5 24875
+ 5030 24812
+ 17 24877
= 24878 25
= 24877 1
+ 929 24808
+ 64 24881
+ 5030 24811
+ 1069 24883
= 24884 24375
= 24883 1
+ 929 24513
+ 24341 24887
+ 5030 24515
+ 24361 24889
= 24890 24382
= 24889 1
+ 929 24343
+ 14696 24893
+ 5030 24363
+ 14598 24895
= 24896 24389
spec 5049 24343 5050
refl 24894
law 24899
subst 24897 24893 24815 24898 24900
+ 5030 24389
+ 14598 5047
= 24902 24903
spec 5115 14696 5116
spec 24904 24343 24905
subst 24892 24894 24816 24901 24906
refl 24888
law 24908
subst 24891 24887 24816 24907 24909
+ 5030 24382
+ 24361 5047
= 24911 24912
spec 5115 24341 5116
spec 24913 24513 24914
subst 24886 24888 24817 24910 24915
refl 24882
law 24917
subst 24885 24881 24817 24916 24918
+ 5030 24375
+ 1069 5047
= 24920 24921
spec 5115 64 5116
spec 24922 24808 24923
subst 24880 24882 24818 24919 24924
refl 24876
law 24926
subst 24879 24875 24818 24925 24927
+ 24734 1
+ 17 5047
= 24929 24930
spec 10860 929 10861
spec 24931 24809 24932
subst 24814 24876 24819 24928 24933
subst 24814 24819 24732 24874 24934
* 51 24399
* 24801 24399
+ 24936 24937
* 51 24734
* 24804 24734
+ 24939 24940
= 24941 1
+ 24399 24937
+ 24734 24940
= 24944 24929
= 24940 1
+ 24341 24343
+ 24688 24947
+ 24361 24363
+ 24690 24949
= 24950 1
+ 14696 24947
+ 64 24952
+ 14598 24949
+ 1069 24954
= 24955 24375
+ 14598 24382
+ 24361 24389
= 24957 24958
+ 24445 1
+ 5 24960
= 24448 24961
all 24962
spec 34 14696 3102
spec 24963 24341 24964
spec 24959 24343 24965
refl 24953
law 24967
subst 24956 24952 24808 24966 24968
spec 24693 24947 24694
subst 24951 24953 24809 24969 24970
* 2532 24399
+ 24698 24972
* 5 24734
* 14338 24734
+ 24974 24975
= 24976 1
+ 24688 24972
+ 24690 24975
= 24979 24691
= 24975 1
* 2532 5
* 2532 929
+ 24982 24983
* 14338 17
* 14338 5030
+ 24985 24986
= 24987 1
+ 24341 24983
+ 24361 24986
= 24990 24382
= 24986 1
* 127 929
* 1 24993
* 142 5030
* 5 24995
= 24996 59
= 24995 1
* 378 127
* 751 142
= 25000 5084
refl 24999
law 25002
subst 25001 378 929 5087 25003
= 1 25000
* 142 268
= 14683 25006
spec 14629 17 14630
spec 25007 127 25008
subst 25005 24999 24993 25009 25003
subst 24998 24999 24566 25004 25010
subst 24998 24566 24342 24571 25011
refl 24994
law 25013
subst 24997 24993 24342 25012 25014
spec 14711 929 14713
subst 24992 24994 24343 25015 25016
refl 24989
law 25018
subst 24991 24983 24343 25017 25019
+ 1 24986
= 24987 25021
= 24985 1
* 1 163
* 5 161
= 25025 59
refl 25024
law 25027
subst 25026 163 8317 14619 25028
spec 14711 5 14713
subst 25023 25024 24341 25029 25030
refl 24984
law 25032
subst 25022 24982 24341 25031 25033
subst 24988 24989 24947 25020 25034
* 14338 25
+ 24985 14709
= 25036 25037
* 1787 8
* 1787 5
* 1787 1
+ 25040 25041
= 25039 25042
all 25043
spec 74 2532 3102
spec 25044 5 25045
spec 25038 929 25046
subst 24981 24984 24947 25035 25047
refl 24978
law 25049
subst 24980 24972 24947 25048 25050
+ 1 24975
= 24976 25052
refl 24973
law 25054
subst 25053 24698 24688 24703 25055
subst 24977 24978 24948 25051 25056
* 24804 1
+ 59 14709
= 25058 25059
spec 79 2532 23847
spec 25060 24399 25061
subst 24946 24973 24948 25057 25062
subst 24946 24948 24809 24971 25063
refl 24943
law 25065
subst 24945 24937 24809 25064 25066
+ 1 24940
= 24941 25068
= 24939 1
* 51 929
+ 1988 25071
* 51 5030
+ 9227 25073
= 25074 1
+ 5 25071
+ 17 25073
= 25077 25
spec 56 929 3102
refl 25076
law 25080
subst 25078 25071 929 25079 25081
+ 1 25073
= 25074 25083
refl 25072
law 25085
subst 25084 1988 5 18848 25086
subst 25075 25076 24399 25082 25087
* 51 25
+ 9227 55
= 25089 25090
spec 12173 5 12174
spec 25091 929 25092
subst 25070 25072 24399 25088 25093
refl 24938
law 25095
subst 25069 24936 24399 25094 25096
subst 24942 24943 24810 25067 25097
* 24805 1
+ 55 25058
= 25099 25100
spec 11007 24801 11008
spec 25101 24399 25102
subst 24807 24938 24810 25098 25103
subst 24807 24810 24732 24935 25104
* 24802 475
* 24805 752
= 25107 25099
refl 25106
law 25109
subst 25108 475 24399 24710 25110
* 1 752
= 24338 25112
= 696 1
+ 24801 51
+ 24804 51
= 25116 1
+ 51 2532
+ 1 25118
spec 5038 2532 5040
+ 2532 51
+ 1 25121
+ 14338 51
+ 5 25123
= 25124 8
+ 14338 1
+ 1 14338
= 25126 25127
spec 15 2532 3102
spec 25128 51 25129
refl 25122
law 25131
subst 25125 25121 25118 25130 25132
+ 24804 1
+ 5 25126
= 25134 25135
spec 22 2532 5058
spec 25136 51 25137
subst 25117 25122 25119 25133 25138
subst 25117 25119 24802 25120 25139
s 24801
= 1 25116
+ 24801 0
s 25143
+ 24804 0
s 25145
= 25146 208
add0 24801
law 25148
refl 25144
law 25150
subst 25147 25143 24801 25149 25151
addS 24801 0
law 25153
subst 25117 25144 25141 25152 25154
refl 25115
law 25156
subst 25142 25115 25141 25155 25157
= 696 208
= 598 1
* 5284 1
* 11016 5
= 25162 1
+ 55 268
+ 1988 761
= 25165 1
+ 1 268
+ 5 761
= 25168 8
refl 25167
law 25170
subst 25169 268 2532 14718 25171
+ 1 761
= 25165 25173
refl 25164
law 25175
subst 25174 55 1 10996 25176
subst 25166 25167 24801 25172 25177
spec 18855 1 18856
subst 25163 25164 24801 25178 25179
= 598 64
refl 318
law 25182
subst 25181 313 5284 18874 25183
subst 25160 25161 24801 25180 25184
refl 474
law 25186
subst 25159 318 24801 25185 25187
subst 25114 25141 25115 25158 25188
subst 25114 25115 24802 25140 25189
refl 476
law 25191
subst 25113 474 24802 25190 25192
subst 24800 25106 24803 25111 25193
subst 24800 24803 24732 25105 25194
refl 477
law 25196
subst 24799 476 24732 25195 25197
subst 24340 24733 24349 24798 25198
subst 24340 24349 481 24728 25199
gen 25200
gen 25201
gen 25202
gen 25203
mp 486 24337 25204
intro 25205
imp 453 23214
all 25207
imp 25208 89
all 25209
imp 25210 89
imp 219 25211
all 25212
spec 25212 1 3102
mp 107 25214 18604
intro 25215
imp 317 23214
all 25217
imp 25218 89
all 25219
imp 25220 89
imp 409 25221
imp 25212 25222
all 25223
imp 11896 464
all 25225
imp 25226 89
all 25227
imp 25228 89
imp 112 25229
ind 25212
s 21413
* 25232 1
* 333 0
s 25234
= 25233 25235
imp 25236 89
all 25237
imp 25238 89
imp 11896 25239
all 25240
spec 25227 0 3102
mp 25241 25242 11910
intro 25243
intro 25244
mp 25230 25231 25245
spec 22480 5 22481
mp 117 25247 22483
mp 409 25248 3102
mp 219 3102 25249
* 3135 17
s 25251
= 23222 25252
imp 25253 89
all 25254
imp 25255 89
imp 13594 25256
all 25257
imp 25258 89
all 25259
imp 25260 89
* 414 5
= 25262 23391
imp 25263 89
all 25264
imp 25265 89
imp 25266 89
all 25267
* 544 5
= 25269 23402
imp 25270 89
all 25271
imp 25272 89
imp 25273 89
all 25274
imp 25275 89
imp 786 25276
imp 3113 25277
imp 22139 25278
imp 2791 25279
imp 4266 8850
imp 259 25281
all 25282
* 715 5
s 23427
= 25284 25285
imp 25286 89
all 25287
imp 25288 89
imp 25289 89
all 25290
imp 25291 89
imp 409 25292
imp 7520 25293
imp 25283 25294
imp 4963 25295
all 25296
imp 393 13688
imp 259 25298
all 25299
* 2043 5
* 1043 1
s 25302
= 25301 25303
imp 25304 89
all 25305
imp 25306 89
imp 25307 89
all 25308
imp 25309 89
imp 409 25310
imp 405 25311
imp 25300 25312
imp 5755 25313
all 25314
all 25315
spec 430 127 3102
spec 25316 17 25317
spec 25297 17 25318
spec 25280 5 25319
mp 389 25320 3102
mp 401 25321 3102
mp 6954 25322 6985
mp 2064 25323 3102
* 3181 17
s 25325
= 23537 25326
imp 25327 89
all 25328
imp 25329 89
imp 2597 25330
all 25331
imp 25332 89
all 25333
imp 25334 89
* 13596 1
* 22369 17
s 25337
= 25336 25338
imp 25339 89
all 25340
imp 25341 89
imp 13857 25342
all 25343
imp 25344 89
all 25345
imp 25346 89
* 142 25326
+ 25348 17
* 3181 25349
s 25350
= 23537 25351
imp 25352 89
all 25353
imp 25354 89
imp 2597 25355
all 25356
* 17 23391
+ 25358 1
spec 25345 25359 3102
* 2043 1
= 25361 5
imp 25362 89
all 25363
imp 25364 89
s 23611
* 23271 25366
* 127 25366
+ 25368 5
* 3135 25369
s 25370
= 1 25351
* 3181 1
s 25373
* 142 25374
+ 25375 1
* 3181 25376
s 25377
* 23513 25374
= 25378 25379
* 22369 1
s 25381
* 5 25382
+ 25383 1
* 22369 25384
s 25385
* 22369 5
s 25387
* 25388 25382
= 25386 25389
all 25390
spec 441 3135 3102
spec 25391 127 25392
spec 25380 5 25393
refl 25371
law 25395
subst 25372 25371 25367 25394 25396
imp 5551 89
* 23513 25326
= 23537 25399
imp 25400 89
all 25401
imp 25402 89
* 22369 394
s 25404
= 25361 25405
imp 25406 89
all 25407
imp 25408 89
* 25405 5
= 25361 25410
imp 25411 89
all 25412
imp 25413 89
imp 25409 25414
= 23472 17
imp 25416 89
all 25417
imp 25418 89
= 23472 69
imp 25420 89
all 25421
imp 25422 89
imp 25419 25423
all 25424
* 208 542
s 25426
spec 279 25427 3102
spec 25425 23271 25428
spec 25415 25366 25429
= 25336 25405
imp 25431 89
all 25432
imp 25433 89
imp 4455 25434
spec 25435 1 3102
spec 224 142 18285
spec 281 142 14892
mp 2597 25438 3102
mp 8479 25437 25439
mp 25398 25440 3102
mp 760 25436 25441
mp 23541 25430 25442
mp 25403 3102 25443
intro 25444
* 22369 127
s 25446
* 25405 25447
= 25336 25448
imp 25449 89
all 25450
imp 25451 89
subst 1205 1 142 3102 3424
* 2097 720
s 25454
* 25455 1
= 25456 5
imp 25457 89
all 25458
imp 25459 89
* 25366 23271
= 1 25399
* 23513 1
* 1 23513
= 25463 25464
spec 66 23271 3102
spec 25465 25366 25466
refl 25367
law 25468
subst 25462 25367 25461 25467 25469
* 13183 1
= 25471 25326
imp 25472 89
all 25473
imp 25474 89
= 25456 25447
imp 25476 89
all 25477
imp 25478 89
* 25447 5
= 25456 25480
imp 25481 89
all 25482
imp 25483 89
imp 25479 25484
* 3852 896
s 25486
* 25487 1
= 25488 17
imp 25489 89
all 25490
imp 25491 89
= 25488 69
imp 25493 89
all 25494
imp 25495 89
imp 25492 25496
all 25497
spec 279 13154 3102
spec 25498 25366 25499
spec 25485 23271 25500
* 13154 17
= 25502 25366
spec 25473 17 3102
mp 25503 25504 3102
intro 25505
mp 25475 25501 25506
subst 25460 25461 25367 25470 25507
subst 25452 142 1 25453 25508
mp 25403 3102 25509
intro 25510
mp 25398 25445 25511
intro 25512
dne 25513
subst 25365 25367 25371 25397 25514
intro 25515
gen 25516
mp 25357 25360 25517
intro 25518
mp 25347 3102 25519
intro 25520
gen 25521
mp 25265 3102 25522
intro 25523
dne 25524
mp 25335 3102 25525
intro 25526
gen 25527
mp 25268 25324 25528
intro 25529
dne 25530
mp 25261 3102 25531
intro 25532
gen 25533
mp 25210 25250 25534
intro 25535
dne 25536
intro 25537
intro 25538
gen 25539
mp 25224 25246 25540
mp 25213 25216 25541
intro 25542
intro 25543
gen 25544
gen 25545
mp 473 25206 25546
intro 25547
* 17 7926
+ 25549 5
* 127 25550
s 25551
= 25552 1
* 5 1361
* 1 25554
+ 2591 1069
+ 25555 25556
+ 51 25557
* 7759 7926
= 1 25559
= 25559 1
+ 51 1069
+ 51 2591
* 25562 25563
* 5034 18689
= 25565 1
+ 25555 1069
+ 25563 25567
* 5 24342
+ 25569 929
+ 18689 25570
= 25571 1
+ 2591 25567
+ 51 25573
+ 8317 25570
+ 51 25575
= 25576 246
+ 25569 1
+ 8317 25578
+ 25569 10963
= 25579 25580
+ 945 8
+ 5 18693
= 25582 25583
all 25584
spec 34 2591 3102
spec 25585 25555 25586
spec 25581 1069 25587
refl 25574
law 25589
subst 25577 25573 25557 25588 25590
+ 18689 1
+ 51 10963
= 25592 25593
spec 12143 2591 12144
spec 25594 25567 25595
subst 25572 25574 25558 25591 25596
* 51 25563
* 1069 25563
+ 25598 25599
* 51 18689
* 929 18689
+ 25601 25602
= 25603 1
+ 25563 25599
+ 18689 25602
= 25606 25592
= 25602 1
+ 1069 25555
= 930 5025
spec 15 1069 3102
spec 25610 25555 25611
* 1069 2591
+ 24629 25613
* 929 51
* 929 8317
+ 25615 25616
= 25617 1
+ 1069 25613
+ 929 25616
= 25620 930
= 25616 1
* 1 1361
* 5 25623
* 5 17914
* 17 25625
= 25626 1
* 64 1361
spec 24638 1361 24639
* 59 1361
* 69 17914
* 1 17914
= 25631 25632
refl 25630
law 25634
subst 25633 59 64 14063 25635
= 1 25631
spec 14613 1 14614
spec 84 1361 25638
subst 25637 25630 25624 25639 25635
subst 25627 25630 25628 25636 25640
subst 25627 25628 25555 25629 25641
* 17 2591
* 5 25643
* 127 8317
* 17 25645
= 25646 70
= 25645 1
* 2591 17
spec 14741 17 14742
* 70 17
* 163 127
= 25652 2532
refl 25651
law 25654
subst 25653 70 2591 10975 25655
= 1 25652
spec 14612 17 14752
subst 25657 25651 25643 25658 25655
subst 25648 25651 25649 25656 25659
subst 25648 25649 25623 25650 25660
refl 25644
law 25662
subst 25647 25643 25623 25661 25663
spec 16065 2591 16066
subst 25622 25644 25624 25664 25665
subst 25622 25624 25555 25642 25666
refl 25619
law 25668
subst 25621 25613 25555 25667 25669
+ 1 25616
= 25617 25671
spec 53 1069 3102
refl 25614
law 25674
subst 25672 24629 1069 25673 25675
subst 25618 25619 25609 25670 25676
* 929 246
+ 25615 14734
= 25678 25679
* 5030 8
+ 14600 14762
= 25681 25682
all 25683
spec 74 1069 3102
spec 25684 51 25685
spec 25680 2591 25686
subst 25608 25614 25609 25677 25687
subst 25608 25609 25567 25612 25688
refl 25605
law 25690
subst 25607 25599 25567 25689 25691
+ 1 25602
= 25603 25693
= 25601 1
* 51 2591
+ 1233 25696
* 51 8317
+ 1233 25698
= 25699 1
+ 51 25696
+ 51 25698
= 25702 246
spec 56 2591 3102
refl 25701
law 25705
subst 25703 25696 2591 25704 25706
+ 1 25698
= 25699 25708
refl 25697
law 25710
subst 25709 1233 51 12157 25711
subst 25700 25701 25563 25707 25712
spec 12169 2591 12175
subst 25695 25697 25563 25713 25714
refl 25600
law 25716
subst 25694 25598 25563 25715 25717
subst 25604 25605 25568 25692 25718
* 5034 1
+ 55 14734
= 25720 25721
spec 11007 1069 11008
spec 25722 25563 25723
subst 25566 25600 25568 25719 25724
subst 25566 25568 25558 25597 25725
* 25562 432
* 5034 7926
= 25728 25720
= 7926 1
+ 2591 51
+ 1 8317
= 10963 25732
spec 15 2591 3102
spec 25733 51 25734
s 2591
= 1 18692
= 18692 1
+ 2591 0
s 25739
= 18708 208
add0 2591
law 25742
refl 25740
law 25744
subst 25741 25739 2591 25743 25745
addS 2591 0
law 25747
subst 25738 25740 25736 25746 25748
refl 25731
law 25750
subst 25737 25731 25736 25749 25751
= 7926 208
refl 432
law 25754
subst 25753 70 2591 10975 25755
subst 25730 25736 25731 25752 25756
subst 25730 25731 25563 25735 25757
refl 25727
law 25759
subst 25729 432 25563 25758 25760
* 1 7926
= 25559 25762
= 7759 1
+ 1069 51
spec 25610 51 25611
= 1 5042
= 5042 1
+ 1069 0
s 25769
+ 929 0
s 25771
= 25772 208
add0 1069
law 25774
refl 25770
law 25776
subst 25773 25769 1069 25775 25777
addS 1069 0
law 25779
subst 25768 25770 1070 25778 25780
refl 25765
law 25782
subst 25767 25765 1070 25781 25783
= 7759 208
refl 437
law 25786
subst 25785 69 1069 14132 25787
subst 25764 1070 25765 25784 25788
subst 25764 25765 25562 25766 25789
refl 438
law 25791
subst 25763 437 25562 25790 25792
subst 25561 25727 25564 25761 25793
subst 25561 25564 25558 25726 25794
subst 25560 438 25558 25795 25792
+ 25557 51
+ 8317 929
+ 25569 25798
+ 25799 51
= 25800 1
+ 51 25556
+ 25555 25802
+ 25569 246
+ 51 25578
= 25804 25805
* 17 24362
+ 25807 8
+ 25807 1
+ 5 25809
= 25808 25810
all 25811
spec 34 25555 3102
spec 25812 51 25813
spec 25806 25556 25814
+ 25556 51
+ 25555 25816
+ 25798 51
+ 25569 25818
= 25819 25578
= 25818 1
+ 2591 25562
+ 8317 246
= 25823 25593
spec 25585 51 25586
spec 25824 1069 25825
+ 2591 25765
+ 8317 5042
= 25828 10963
refl 25827
law 25830
subst 25829 25765 25562 25766 25831
+ 25798 1
+ 8317 930
= 25833 25834
+ 945 5
+ 25836 1
= 25837 25582
all 25838
spec 23 2591 3102
spec 25839 1069 25840
spec 25835 51 25841
subst 25821 25827 25822 25832 25842
subst 25821 25822 25802 25826 25843
refl 25817
law 25845
subst 25820 25816 25802 25844 25846
+ 25799 1
+ 25569 25833
= 25848 25849
+ 25807 5
+ 25851 1
= 25852 25808
all 25853
spec 23 25555 3102
spec 25854 25556 25855
spec 25850 51 25856
subst 25801 25817 25803 25847 25857
subst 25801 25803 25558 25815 25858
s 25557
= 1 25800
+ 25557 0
s 25862
+ 25799 0
s 25864
= 25865 208
add0 25557
law 25867
refl 25863
law 25869
subst 25866 25862 25557 25868 25870
addS 25557 0
law 25872
subst 25801 25863 25860 25871 25873
refl 25797
law 25875
subst 25861 25797 25860 25874 25876
= 25552 208
= 25551 1
* 1 1069
+ 25880 5
+ 1 25881
* 17 25882
* 5 929
+ 25884 17
+ 5 25885
* 127 25886
= 25887 1
* 17 25881
+ 70 25889
* 127 25885
+ 163 25891
= 25892 1
+ 2591 25889
+ 8317 25891
= 25895 10963
= 25891 1
* 17 25880
+ 25898 69
* 127 25884
+ 25900 378
= 25901 1
+ 25555 69
+ 25569 378
= 25904 25578
refl 25903
law 25906
subst 25905 69 1069 14132 25907
+ 1 378
= 25901 25909
= 25900 1
* 17 1069
* 1 25912
* 5 24993
= 25914 59
= 24993 1
* 1069 17
spec 16065 17 16066
* 69 17
= 24999 2532
refl 25919
law 25921
subst 25920 69 1069 14132 25922
= 1 24999
spec 16075 17 16076
subst 25924 25919 25912 25925 25922
subst 25916 25919 25917 25923 25926
subst 25916 25917 25554 25918 25927
refl 25913
law 25929
subst 25915 25912 25554 25928 25930
* 2591 1069
spec 14741 1069 14742
* 70 1069
* 163 929
= 25935 14696
refl 25934
law 25937
subst 25936 70 2591 10975 25938
= 1 25935
spec 14612 1069 14752
subst 25940 25934 25898 25941 25938
subst 25911 25934 25932 25939 25942
subst 25911 25932 25913 25933 25943
subst 25911 25913 25555 25931 25944
refl 25899
law 25946
subst 25910 25898 25555 25945 25947
subst 25902 25903 25567 25908 25948
+ 25884 1
* 127 25950
+ 25900 268
= 25951 25952
spec 24544 25880 24545
spec 25953 5 25954
subst 25897 25899 25567 25949 25955
refl 25894
law 25957
subst 25896 25889 25567 25956 25958
+ 1 25891
= 25892 25960
refl 25890
law 25962
subst 25961 70 2591 10975 25963
subst 25893 25894 25573 25959 25964
spec 24544 1 24545
spec 23790 25881 25966
subst 25888 25890 25573 25965 25967
subst 25888 25573 25557 25588 25968
= 25551 268
= 25550 1
+ 25881 1
+ 25885 5
= 25973 1
+ 25880 13
+ 25884 8
+ 5 25950
= 25976 25977
* 17 5030
+ 25979 8
+ 25979 1
+ 5 25981
= 25980 25982
all 25983
spec 34 25880 3102
spec 25984 1 25985
spec 25978 5 25986
+ 25880 8
+ 25884 18
= 25989 25950
refl 25988
law 25991
subst 25990 8 13 16749 25992
+ 25885 1
+ 25884 25
= 25994 25995
+ 25979 5
+ 25997 1
= 25998 25980
all 25999
spec 23 25880 3102
spec 26000 5 26001
spec 25996 1 26002
subst 25974 25988 25975 25993 26003
subst 25974 25975 25882 25987 26004
= 25550 13
= 25549 1
* 5 25563
* 17 18689
= 26009 1
+ 5 25880
spec 6755 25880 10913
* 5 2591
+ 11066 26013
* 17 8317
+ 14156 26015
= 26016 1
+ 5 26013
+ 17 26015
= 26019 25
= 26015 1
* 64 17
spec 24638 17 24639
* 59 17
* 69 127
= 26025 2532
refl 26024
law 26027
subst 26026 59 64 14063 26028
= 1 26025
spec 84 17 25638
subst 26030 26024 26013 26031 26028
subst 26021 26024 26022 26029 26032
subst 26021 26022 25880 26023 26033
refl 26018
law 26035
subst 26020 26013 25880 26034 26036
+ 1 26015
= 26016 26038
refl 26014
law 26040
subst 26039 11066 5 17900 26041
subst 26017 26018 26011 26037 26042
spec 23806 2591 23807
subst 26010 26014 26011 26043 26044
subst 26010 26011 25881 26012 26045
= 25549 70
refl 433
law 26048
subst 26047 432 25563 25758 26049
subst 26007 26008 25881 26046 26050
refl 434
law 26052
subst 26006 433 25881 26051 26053
subst 25971 25972 25882 26005 26054
refl 435
law 26056
subst 25970 434 25882 26055 26057
subst 25879 25883 25557 25969 26058
refl 436
law 26060
subst 25878 435 25557 26059 26061
subst 25553 25860 25797 25877 26062
subst 25553 25797 25558 25859 26063
subst 25553 25558 438 25796 26064
gen 26065
gen 26066
gen 26067
mp 442 25548 26068
intro 26069
* 878 5
* 13154 1
s 26072
= 26071 26073
imp 26074 89
all 26075
imp 26076 89
imp 26077 89
all 26078
imp 26079 89
= 58 394
imp 26081 89
all 26082
spec 22138 208 3102
mp 250 26084 4870
spec 6802 127 6808
+ 208 5
= 26087 17
spec 451 5 3102
+ 6 17
= 26090 1
+ 51 13
+ 183 5
= 1 26093
= 26093 1
+ 5282 5
= 26096 1
+ 51 18
= 26098 246
refl 5037
law 26100
subst 26099 8 13 16749 26101
spec 19485 1 19486
subst 26097 5037 26092 26102 26103
= 26093 13
refl 7
law 26106
subst 26105 6 5097 10927 26107
subst 26095 12141 26092 26104 26108
subst 26094 7 26092 26109 26107
+ 246 5
spec 12142 5 19107
= 26090 42
refl 26087
law 26114
subst 26113 208 246 5145 26115
subst 26091 26111 26092 26112 26116
subst 26091 26092 7 26110 26117
subst 26091 7 17 3102 26118
mp 26088 26089 26119
intro 26120
mp 453 26086 26121
mp 17981 26122 3102
mp 786 26085 26123
* 2954 5
s 25471
= 26125 26126
imp 26127 89
all 26128
imp 26129 89
imp 26130 89
all 26131
imp 26132 89
* 878 1
* 877 877
* 877 26135
s 26136
= 26134 26137
imp 26138 89
all 26139
= 246 877
imp 26141 89
all 26142
imp 26143 89
spec 376 410 3102
spec 11594 394 11595
mp 11588 26146 11597
mp 4963 26147 3102
mp 26144 26145 26148
* 3120 5
s 25456
= 26150 26151
imp 26152 89
all 26153
imp 26154 89
imp 26155 89
all 26156
imp 26157 89
* 591 2953
* 18230 26159
+ 26160 5
* 2954 26161
= 26162 26126
imp 26163 89
all 26164
imp 26165 89
* 313 877
* 10473 26167
+ 26168 1
spec 26156 26169 3102
* 878 26169
* 13154 26168
s 26172
= 26171 26173
spec 26164 26168 3102
= 26162 1
* 878 26168
+ 26177 26134
* 2954 26160
+ 26179 26125
= 26180 1
+ 26177 26137
* 2953 2953
* 2953 26183
s 26184
+ 26179 26185
= 26186 1
* 543 26168
s 26188
+ 26177 26189
* 913 26160
s 26191
+ 26179 26192
= 26193 1
+ 878 543
* 26195 26168
s 26196
+ 2954 913
* 26198 26160
s 26199
* 1 26160
s 26201
= 26200 26202
= 1 13183
= 13183 1
+ 313 183
* 26206 542
s 26207
+ 591 313
* 26209 549
s 26210
= 26211 1
+ 877 543
s 26213
= 1 26198
+ 2954 1
+ 2953 1
s 26217
= 26216 26218
spec 11 877 3102
spec 26219 543 26220
refl 26195
law 26222
subst 26215 26195 26214 26221 26223
= 26211 208
* 26209 1
+ 601 318
= 26226 26227
+ 593 5
* 26229 1
+ 11342 59
= 26230 26231
all 26232
spec 80 313 3102
spec 26233 183 26234
spec 26228 542 26235
refl 26208
law 26237
subst 26225 26207 26213 26236 26238
subst 26212 26214 26195 26224 26239
s 15945
= 13183 26241
+ 313 17
s 26243
= 1 26209
addS 313 17
law 26246
refl 26206
law 26248
subst 26245 26206 26244 26247 26249
= 593 208
+ 591 127
= 1 26252
refl 26243
law 26254
subst 26253 26243 142 3102 26255
refl 591
law 26257
subst 26251 142 26243 26256 26258
subst 23933 26244 26206 26250 26259
refl 13154
law 26261
subst 26242 591 26206 26260 26262
subst 26205 26208 26195 26240 26263
subst 26204 13154 26195 26264 26262
refl 26197
law 26266
subst 26203 26195 13154 26265 26267
+ 26177 26188
s 26269
+ 26179 26191
s 26271
= 26272 208
= 1 26199
* 26198 1
* 2954 1
* 913 1
+ 26276 26277
= 26275 26278
+ 3120 5
* 26280 1
* 3120 1
+ 26282 59
= 26281 26283
all 26284
spec 80 878 3102
spec 26285 543 26286
spec 26279 26168 26287
refl 26196
law 26289
subst 26274 26196 26269 26288 26290
refl 26270
law 26292
subst 26273 26269 26196 26291 26293
addS 26177 26188
law 26295
subst 26194 26270 26197 26294 26296
subst 26194 26197 26173 26268 26297
+ 26179 208
= 26186 26299
= 1 26191
= 26191 1
* 183 10473
* 542 26167
* 26303 26304
* 549 26159
* 1 26306
= 26307 26184
* 313 18230
= 1 26309
= 26309 1
* 313 2007
* 591 12413
= 26313 601
refl 26312
law 26315
subst 26314 2007 542 3102 26316
+ 25884 8317
+ 1069 26318
+ 5 26319
= 1 26313
= 26313 1
+ 5 1069
* 5284 26323
* 11016 24344
= 26325 1
+ 26323 26318
+ 24344 1
+ 17 930
= 26328 26329
spec 10860 1069 10861
spec 26330 26318 26331
* 51 26323
* 127 26323
+ 26333 26334
* 51 24344
* 142 24344
+ 26336 26337
= 26338 1
+ 26323 26334
+ 24344 26337
= 26341 26328
= 26337 1
+ 8317 25884
spec 18695 25884 18696
* 127 1069
+ 163 26346
* 142 929
+ 161 26348
= 26349 1
+ 8317 26346
+ 945 26348
= 26352 18693
= 26348 1
* 5 378
* 17 751
= 26356 70
refl 26355
law 26358
subst 26357 378 929 5087 26359
* 8317 17
spec 14609 17 14615
* 163 17
* 161 127
= 26364 2532
refl 26363
law 26366
subst 26365 163 8317 14619 26367
= 1 26364
spec 14625 17 14631
subst 26369 26363 26346 26370 26367
subst 26354 26363 26361 26368 26371
subst 26354 26361 26355 26362 26372
subst 26354 26355 25884 26360 26373
refl 26351
law 26375
subst 26353 26346 25884 26374 26376
+ 1 26348
= 26349 26378
refl 26347
law 26380
subst 26379 163 8317 14619 26381
subst 26350 26351 26344 26377 26382
* 142 25
+ 161 1620
= 26384 26385
spec 5313 5 5314
spec 26386 1069 26387
subst 26343 26347 26344 26383 26388
subst 26343 26344 26318 26345 26389
refl 26340
law 26391
subst 26342 26334 26318 26390 26392
+ 1 26337
= 26338 26394
= 26336 1
* 51 1069
+ 1988 26397
+ 9227 25071
= 26399 1
+ 5 26397
+ 17 25071
= 26402 25
spec 56 1069 3102
refl 26401
law 26405
subst 26403 26397 1069 26404 26406
+ 1 25071
= 26399 26408
refl 26398
law 26410
subst 26409 1988 5 18848 26411
subst 26400 26401 26323 26407 26412
spec 25091 1069 25092
subst 26396 26398 26323 26413 26414
refl 26335
law 26416
subst 26395 26333 26323 26415 26417
subst 26339 26340 26327 26393 26418
spec 18855 26323 18856
subst 26326 26335 26327 26419 26420
subst 26326 26327 26320 26332 26421
* 5284 2007
* 11016 12413
= 26424 18853
= 12413 1
* 5282 5
* 5284 17
= 26428 1
+ 1988 69
+ 9227 378
= 26431 1
+ 5 69
+ 17 378
= 26434 25
refl 26433
law 26436
subst 26435 69 1069 14132 26437
= 26431 25909
refl 26430
law 26440
subst 26439 1988 5 18848 26441
subst 26432 26433 26323 26438 26442
= 25161 25164
spec 11007 17 11008
spec 26444 5 26445
subst 26429 26430 26323 26443 26446
= 12413 2591
refl 2007
law 26449
subst 26448 183 5282 5342 26450
subst 26426 26427 26323 26447 26451
refl 26423
law 26453
subst 26425 2007 26323 26452 26454
* 1 12413
= 26313 26456
subst 26457 313 5284 18874 26316
subst 26322 26423 26324 26455 26458
subst 26322 26324 26320 26422 26459
subst 26321 26312 26320 26460 26316
* 5282 18831
+ 17 945
* 5284 26463
= 26464 1
+ 1069 25884
+ 18831 26466
+ 929 25979
+ 26463 26468
= 26469 1
+ 8317 26466
+ 5 26471
+ 945 26468
+ 17 26473
= 26474 25
= 26473 1
+ 1069 26344
+ 945 25979
+ 929 26478
= 26479 930
refl 26477
law 26481
subst 26480 26344 26318 26345 26482
+ 945 930
+ 929 18693
= 26484 26485
+ 14296 8
+ 14296 1
+ 5 26488
= 26487 26489
all 26490
spec 34 8317 3102
spec 26491 1069 26492
spec 26486 25884 26493
subst 26476 26477 26319 26483 26494
refl 26472
law 26496
subst 26475 26471 26319 26495 26497
+ 26463 1
+ 17 18693
= 26499 26500
spec 10860 8317 10861
spec 26501 26466 26502
subst 26470 26472 26320 26498 26503
* 51 18831
* 17 18831
+ 26505 26506
* 51 26463
* 127 26463
+ 26508 26509
= 26510 1
+ 18831 26506
+ 26463 26509
= 26513 26499
= 26509 1
+ 69 26015
* 127 945
+ 378 26517
= 26518 1
+ 1069 26015
+ 929 26517
= 26521 930
= 26517 1
* 1069 127
spec 16065 127 16066
* 378 142
= 26526 5084
refl 26025
law 26528
subst 26527 69 1069 14132 26529
= 1 26526
spec 16075 127 16076
subst 26531 26025 26015 26532 26529
subst 26523 26025 26524 26530 26533
subst 26523 26524 25884 26525 26534
refl 26520
law 26536
subst 26522 26015 25884 26535 26537
+ 1 26517
= 26518 26539
refl 26516
law 26541
subst 26540 69 1069 14132 26542
subst 26519 26520 26466 26538 26543
* 127 25
+ 378 268
= 26545 26546
spec 24544 5 24545
spec 26547 8317 26548
subst 26515 26516 26466 26544 26549
refl 26512
law 26551
subst 26514 26506 26466 26550 26552
+ 1 26509
= 26510 26554
= 26508 1
+ 1988 25698
* 51 945
+ 9227 26558
= 26559 1
+ 5 25698
+ 17 26558
= 26562 25
spec 56 8317 3102
refl 26561
law 26565
subst 26563 25698 8317 26564 26566
+ 1 26558
= 26559 26568
refl 26557
law 26570
subst 26569 1988 5 18848 26571
subst 26560 26561 18831 26567 26572
spec 25091 8317 25092
subst 26556 26557 18831 26573 26574
refl 26507
law 26576
subst 26555 26505 18831 26575 26577
subst 26511 26512 26467 26553 26578
spec 26444 18831 26445
subst 26465 26507 26467 26579 26580
subst 26465 26467 26320 26504 26581
* 5282 10473
* 5284 18230
= 26584 25161
refl 26583
law 26586
subst 26585 10473 18831 18878 26587
* 1 18230
= 26309 26589
refl 26303
law 26591
subst 26590 183 5282 5342 26592
subst 26311 26583 26462 26588 26593
subst 26311 26462 26320 26582 26594
subst 26311 26320 26312 26461 26595
subst 26311 26312 877 26317 26596
subst 26310 26303 877 26597 26592
* 2953 1
= 26599 26184
= 1 26306
= 26306 1
* 542 313
* 26603 877
* 549 591
* 26605 2953
* 1 2953
= 26606 26607
spec 15946 313 15947
refl 26604
law 26610
subst 26608 26603 877 26609 26611
= 1 26606
* 26605 1
* 549 601
= 26614 26615
spec 15972 313 15973
spec 26616 877 26617
subst 26613 26604 26304 26618 26611
subst 26602 26604 26135 26612 26619
refl 26304
law 26621
subst 26601 26304 26135 26620 26622
refl 26136
law 26624
subst 26600 26135 26304 26623 26625
subst 26308 877 26303 26598 26626
* 18230 1
* 913 26628
* 26309 5732
= 26629 26630
* 7671 59
* 598 5783
= 26632 26633
all 26634
* 9107 59
* 2218 70
= 26636 26637
all 26638
all 26639
spec 384 183 3102
spec 26640 542 26641
spec 26635 10473 26642
spec 26631 26167 26643
subst 26302 26305 26136 26627 26644
refl 26188
law 26646
subst 26301 26188 26136 26645 26647
refl 26182
law 26649
subst 26300 26136 26188 26648 26650
subst 26187 26190 26173 26298 26651
+ 26179 1
= 26180 26653
refl 26178
law 26655
subst 26654 26134 26137 3102 26656
subst 26181 26182 26173 26652 26657
+ 26160 1
* 2954 26659
+ 26179 26276
= 26660 26661
* 3120 8
+ 26150 26282
= 26663 26664
all 26665
spec 74 878 3102
spec 26666 26168 26667
spec 26662 1 26668
subst 26176 26178 26173 26658 26669
mp 26174 26175 26670
intro 26671
mp 26166 26170 26672
intro 26673
mp 26158 3102 26674
intro 26675
gen 26676
mp 26140 26149 26677
intro 26678
dne 26679
mp 26133 3102 26680
intro 26681
gen 26682
mp 26083 26124 26683
intro 26684
dne 26685
mp 26080 3102 26686
intro 26687
gen 26688
mp 408 3102 26689
intro 26690
dne 26691
intro 26692
intro 26693
intro 26694
intro 26695
gen 26696
gen 26697
gen 26698
gen 26699
mp 431 26070 26700
intro 26701
* 751 69
= 26703 1
* 127 83
* 127 69
* 142 26706
= 26707 1
* 127 24637
* 161 163
= 1 26710
spec 14625 70 14631
refl 380
law 26713
subst 26711 380 26709 26712 26714
= 26707 1620
= 26706 1
* 17 163
= 1 26718
= 26718 1
= 26718 70
refl 24637
law 26722
subst 26721 70 2591 10975 26723
subst 26720 26013 25880 26034 26724
subst 26719 24637 25880 26725 26723
* 17 64
= 26346 1
* 1 69
= 26355 59
refl 26729
law 26731
subst 26730 69 1069 14132 26732
* 2591 5
spec 14741 5 14742
* 70 5
= 26363 2591
refl 26736
law 26738
subst 26737 70 2591 10975 26739
= 1 26363
spec 14612 5 14752
subst 26741 26736 26727 26742 26739
subst 26728 26736 26734 26740 26743
subst 26728 26734 26729 26735 26744
subst 26728 26729 25880 26733 26745
= 26706 268
refl 83
law 26748
subst 26747 59 64 14063 26749
subst 26717 26727 25880 26746 26750
subst 26717 25880 24637 26726 26751
refl 26705
law 26753
subst 26716 83 24637 26752 26754
subst 26708 26709 380 26715 26755
spec 25007 59 25008
subst 26704 26705 380 26756 26757
gen 26758
gen 26759
gen 26760
gen 26761
mp 385 26702 26762
intro 26763
* 17 1361
s 26765
= 2245 26766
imp 26767 89
all 26768
imp 26769 89
s 59
* 6 26771
= 26772 371
spec 26768 26771 3102
s 64
* 208 26775
* 1 17727
s 26777
= 26776 26778
* 6 5
s 26780
* 4879 26781
= 26782 1
+ 17727 26777
+ 17727 26784
+ 17727 26785
+ 1 26786
+ 1 26787
+ 1 26788
+ 51 26789
+ 51 26790
* 208 18182
s 26792
* 6 1243
s 26794
= 1 26795
= 26795 1
+ 26790 51
+ 369 370
+ 369 26799
+ 369 26800
+ 5 26801
+ 5 26802
+ 5 26803
+ 51 26804
+ 26805 51
= 26806 1
+ 26789 51
+ 51 26808
+ 26804 51
+ 51 26810
= 26811 246
= 26810 1
+ 51 26788
+ 1 26814
spec 5038 26788 5040
+ 26788 51
+ 1 26817
+ 26803 51
+ 5 26819
= 26820 8
= 26819 1
+ 51 26787
+ 1 26823
spec 5038 26787 5040
+ 26787 51
+ 1 26826
+ 26802 51
+ 5 26828
= 26829 8
= 26828 1
+ 51 26786
+ 1 26832
spec 5038 26786 5040
+ 26786 51
+ 1 26835
+ 26801 51
+ 5 26837
= 26838 8
= 26837 1
+ 51 26785
+ 17727 26841
+ 369 246
= 26843 19209
spec 19200 51 19201
spec 26844 26785 26845
+ 26785 51
+ 17727 26847
+ 26800 51
+ 369 26849
= 26850 1249
= 26849 1
+ 51 26784
+ 17727 26853
spec 26844 26784 26845
+ 26784 51
+ 17727 26856
+ 26799 51
+ 369 26858
= 26859 1249
= 26858 1
+ 51 26777
+ 17727 26862
spec 26844 26777 26845
+ 26777 51
+ 17727 26865
+ 370 51
+ 369 26867
= 26868 1249
+ 370 1
+ 1 370
= 26870 26871
spec 15 26777 3102
spec 26872 51 26873
refl 26866
law 26875
subst 26869 26865 26862 26874 26876
+ 26799 1
+ 369 26870
= 26878 26879
+ 1361 5
+ 26881 1
= 26882 19197
all 26883
spec 23 17727 3102
spec 26884 26777 26885
spec 26880 51 26886
subst 26861 26866 26863 26877 26887
subst 26861 26863 26853 26864 26888
refl 26857
law 26890
subst 26860 26856 26853 26889 26891
+ 26800 1
+ 369 26878
= 26893 26894
spec 26884 26784 26885
spec 26895 51 26896
subst 26852 26857 26854 26892 26897
subst 26852 26854 26841 26855 26898
refl 26848
law 26900
subst 26851 26847 26841 26899 26901
+ 26801 1
+ 369 26893
= 26903 26904
spec 26884 26785 26885
spec 26905 51 26906
subst 26840 26848 26842 26902 26907
subst 26840 26842 26832 26846 26908
refl 26836
law 26910
subst 26839 26835 26832 26909 26911
+ 26802 1
+ 5 26903
= 26913 26914
spec 22 26786 5058
spec 26915 51 26916
subst 26831 26836 26833 26912 26917
subst 26831 26833 26823 26834 26918
refl 26827
law 26920
subst 26830 26826 26823 26919 26921
+ 26803 1
+ 5 26913
= 26923 26924
spec 22 26787 5058
spec 26925 51 26926
subst 26822 26827 26824 26922 26927
subst 26822 26824 26814 26825 26928
refl 26818
law 26930
subst 26821 26817 26814 26929 26931
+ 26804 1
+ 5 26923
= 26933 26934
spec 22 26788 5058
spec 26935 51 26936
subst 26813 26818 26815 26932 26937
subst 26813 26815 26790 26816 26938
refl 26809
law 26940
subst 26812 26808 26790 26939 26941
+ 26805 1
+ 51 26933
= 26943 26944
spec 12143 26789 12144
spec 26945 51 26946
subst 26807 26809 26791 26942 26947
s 26790
= 1 26806
+ 26790 0
s 26951
+ 26805 0
s 26953
= 26954 208
add0 26790
law 26956
refl 26952
law 26958
subst 26955 26951 26790 26957 26959
addS 26790 0
law 26961
subst 26807 26952 26949 26960 26962
refl 26798
law 26964
subst 26950 26798 26949 26963 26965
= 26795 208
= 26794 1
* 246 19101
+ 5 369
+ 5 26970
+ 51 26971
* 5097 26972
= 26973 1
+ 1 26785
+ 19101 26975
+ 5 26800
+ 26972 26977
= 26978 1
+ 19100 26975
+ 51 26980
+ 26971 26977
+ 51 26982
= 26983 246
= 26982 1
+ 19099 26975
+ 1 26986
+ 26970 26977
+ 5 26988
= 26989 8
= 26988 1
+ 17727 26975
+ 1 26992
+ 369 26977
+ 5 26994
= 26995 8
spec 19196 26785 19202
refl 26993
law 26998
subst 26996 26992 26787 26997 26999
+ 26970 1
= 27001 19195
spec 22 17727 5058
spec 27002 26975 27003
subst 26991 26993 26788 27000 27004
refl 26987
law 27006
subst 26990 26986 26788 27005 27007
+ 26971 1
+ 5 27001
= 27009 27010
spec 22 19099 5058
spec 27011 26975 27012
subst 26985 26987 26789 27008 27013
refl 26981
law 27015
subst 26984 26980 26789 27014 27016
+ 26972 1
+ 51 27009
= 27018 27019
spec 12143 19100 12144
spec 27020 26975 27021
subst 26979 26981 26790 27017 27022
* 51 19101
* 1 19101
+ 27024 27025
* 51 26972
* 5 26972
+ 27027 27028
= 27029 1
+ 19101 27025
+ 26972 27028
= 27032 27018
= 27028 1
* 1 19100
+ 52 27035
* 5 26971
+ 11066 27037
= 27038 1
+ 1 27035
+ 5 27037
= 27041 8
= 27037 1
* 1 19099
+ 17727 27044
* 5 26970
+ 369 27046
= 27047 1249
* 5 8
+ 369 59
= 27049 27050
spec 73 1 11076
spec 27051 17727 27052
refl 27045
law 27054
subst 27048 27044 26784 27053 27055
spec 27051 19099 27052
subst 27043 27045 26785 27056 27057
refl 27040
law 27059
subst 27042 27035 26785 27058 27060
+ 1 27037
= 27038 27062
refl 27036
law 27064
subst 27063 52 1 11084 27065
subst 27039 27040 26975 27061 27066
spec 11091 19100 11092
subst 27034 27036 26975 27067 27068
refl 27031
law 27070
subst 27033 27025 26975 27069 27071
+ 1 27028
= 27029 27073
= 27027 1
* 51 19100
+ 1233 27076
* 51 26971
+ 1233 27078
= 27079 1
+ 51 27076
+ 51 27078
= 27082 246
= 27078 1
* 51 19099
+ 55 27085
* 51 26970
+ 1988 27087
= 27088 1
+ 1 27085
+ 5 27087
= 27091 8
= 27087 1
* 51 17727
+ 55 27094
* 51 369
+ 1988 27096
= 27097 1
+ 1 27094
+ 5 27096
= 27100 8
spec 56 17727 3102
refl 27099
law 27103
subst 27101 27094 17727 27102 27104
+ 1 27096
= 27097 27106
refl 27095
law 27108
subst 27107 55 1 10996 27109
subst 27098 27099 19099 27105 27110
spec 12173 1 12174
spec 12172 17727 27112
subst 27093 27095 19099 27111 27113
refl 27090
law 27115
subst 27092 27085 19099 27114 27116
+ 1 27087
= 27088 27118
refl 27086
law 27120
subst 27119 55 1 10996 27121
subst 27089 27090 19100 27117 27122
spec 12172 19099 27112
subst 27084 27086 19100 27123 27124
refl 27081
law 27126
subst 27083 27076 19100 27125 27127
+ 1 27078
= 27079 27129
refl 27077
law 27131
subst 27130 1233 51 12157 27132
subst 27080 27081 19101 27128 27133
spec 12169 19100 12175
subst 27075 27077 19101 27134 27135
refl 27026
law 27137
subst 27074 27024 19101 27136 27138
subst 27030 27031 26976 27072 27139
spec 11006 19101 19154
subst 26974 27026 26976 27140 27141
subst 26974 26976 26790 27023 27142
* 246 18182
* 5097 1243
= 27145 11004
refl 27144
law 27147
subst 27146 18182 19101 19170 27148
* 1 1243
= 26794 27150
refl 26792
law 27152
subst 27151 208 246 5145 27153
subst 26968 27144 26969 27149 27154
subst 26968 26969 26790 27143 27155
refl 26793
law 27157
subst 26967 26792 26790 27156 27158
subst 26797 26949 26798 26966 27159
subst 26797 26798 26791 26948 27160
subst 26796 26793 26791 27161 27158
+ 51 19099
* 12139 27163
+ 51 5097
+ 51 26970
* 27165 27166
= 27167 1
+ 1 26975
+ 51 27169
+ 27163 27170
+ 5 26977
+ 51 27172
+ 27166 27173
= 27174 1
+ 19099 27170
+ 51 27176
+ 26970 27173
+ 51 27178
= 27179 246
= 27178 1
+ 17727 27170
+ 1 27182
+ 369 27173
+ 5 27184
= 27185 8
= 27184 1
+ 17727 27169
+ 51 27188
+ 369 27172
+ 51 27190
= 27191 246
= 27190 1
spec 19196 26975 19202
subst 27193 26993 26788 27000 27194
refl 27189
law 27196
subst 27192 27188 26788 27195 27197
spec 26844 27169 26845
subst 27187 27189 26814 27198 27199
refl 27183
law 27201
subst 27186 27182 26814 27200 27202
spec 27002 27170 27003
subst 27181 27183 26815 27203 27204
subst 27181 26815 26790 26816 27205
refl 27177
law 27207
subst 27180 27176 26790 27206 27208
+ 27166 1
+ 51 27001
= 27210 27211
spec 12143 19099 12144
spec 27212 27170 27213
subst 27175 27177 26791 27209 27214
* 51 27163
* 246 27163
+ 27216 27217
* 51 27166
* 5097 27166
+ 27219 27220
= 27221 1
+ 27163 27217
+ 27166 27220
= 27224 27210
= 27220 1
+ 1 26784
+ 27163 27227
+ 5 26799
+ 27166 27229
= 27230 1
+ 19099 27227
+ 51 27232
+ 26970 27229
+ 51 27234
= 27235 246
= 27234 1
+ 17727 27227
+ 1 27238
+ 369 27229
+ 5 27240
= 27241 8
spec 19196 26784 19202
refl 27239
law 27244
subst 27242 27238 26975 27243 27245
spec 27002 27227 27003
subst 27237 27239 27169 27246 27247
refl 27233
law 27249
subst 27236 27232 27169 27248 27250
spec 27212 27227 27213
subst 27231 27233 27170 27251 27252
* 1 27163
+ 27216 27254
* 5 27166
+ 27219 27256
= 27257 1
+ 27163 27254
+ 27166 27256
= 27260 27210
= 27256 1
+ 52 27044
+ 11066 27046
= 27264 1
+ 1 27044
+ 5 27046
= 27267 8
refl 27266
law 27269
subst 27268 27044 26784 27053 27270
+ 1 27046
= 27264 27272
refl 27263
law 27274
subst 27273 52 1 11084 27275
subst 27265 27266 27227 27271 27276
spec 11091 19099 11092
subst 27262 27263 27227 27277 27278
refl 27259
law 27280
subst 27261 27254 27227 27279 27281
+ 1 27256
= 27257 27283
= 27219 1
+ 1233 27085
+ 1233 27087
= 27287 1
+ 51 27085
+ 51 27087
= 27290 246
refl 27289
law 27292
subst 27291 27085 19099 27114 27293
= 27287 27118
refl 27286
law 27296
subst 27295 1233 51 12157 27297
subst 27288 27289 27163 27294 27298
spec 12169 19099 12175
subst 27285 27286 27163 27299 27300
refl 27255
law 27302
subst 27284 27216 27163 27301 27303
subst 27258 27259 27228 27282 27304
spec 11006 27163 19154
subst 27226 27255 27228 27305 27306
subst 27226 27228 27170 27253 27307
refl 27223
law 27309
subst 27225 27217 27170 27308 27310
+ 1 27220
= 27221 27312
refl 27218
law 27314
subst 27313 27216 27163 27301 27315
subst 27222 27223 27171 27311 27316
* 27165 1
+ 55 11004
= 27318 27319
spec 11007 246 11008
spec 27320 27163 27321
subst 27168 27218 27171 27317 27322
subst 27168 27171 26791 27215 27323
* 208 1
s 27325
* 12139 27326
* 27165 26781
= 27328 27318
= 26781 1
+ 19099 51
+ 26970 51
= 27332 1
+ 1 19172
spec 5038 17727 5040
+ 1 19217
+ 5 19219
= 27337 8
refl 27336
law 27339
subst 27338 19217 19172 19218 27340
spec 27002 51 27003
subst 27333 27336 27334 27341 27342
subst 27333 27334 27163 27335 27343
s 19099
= 1 27332
+ 19099 0
s 27347
+ 26970 0
s 27349
= 27350 208
add0 19099
law 27352
refl 27348
law 27354
subst 27351 27347 19099 27353 27355
addS 19099 0
law 27357
subst 27333 27348 27345 27356 27358
refl 27331
law 27360
subst 27346 27331 27345 27359 27361
= 26781 208
= 26780 1
* 246 1
* 5097 5
= 27366 1
+ 55 17727
+ 1988 369
= 27369 19121
refl 27368
law 27371
subst 27370 55 1 10996 27372
spec 11006 1 19154
subst 27367 27368 19099 27373 27374
= 26780 64
refl 27325
law 27377
subst 27376 208 246 5145 27378
subst 27364 27365 19099 27375 27379
refl 27326
law 27381
subst 27363 27325 19099 27380 27382
subst 27330 27345 27331 27362 27383
subst 27330 27331 27163 27344 27384
refl 27327
law 27386
subst 27329 27326 27163 27385 27387
* 1 26781
= 26782 27389
s 208
= 4879 1
+ 246 51
+ 5097 51
= 27394 1
+ 51 5123
+ 51 5126
= 27397 246
refl 27396
law 27399
subst 27398 5123 246 5125 27400
spec 12142 51 19107
subst 27395 27396 12139 27401 27402
s 246
= 1 27394
+ 246 0
s 27406
+ 5097 0
s 27408
= 27409 208
add0 246
law 27411
refl 27407
law 27413
subst 27410 27406 246 27412 27414
addS 246 0
law 27416
subst 27395 27407 27404 27415 27417
refl 27393
law 27419
subst 27405 27393 27404 27418 27420
= 4879 208
refl 27391
law 27423
subst 27422 208 246 5145 27424
subst 27392 27404 27393 27421 27425
subst 27392 27393 12139 27403 27426
* 27391 27326
refl 27428
law 27429
subst 27390 27391 12139 27427 27430
subst 26783 27327 27164 27388 27431
subst 26783 27164 26791 27324 27432
subst 26783 26791 26793 27162 27433
subst 26779 208 5 17254 27434
mp 26773 26774 27435
intro 27436
mp 26770 3102 27437
intro 27438
gen 27439
mp 211 17247 27440
intro 27441
dne 27442
intro 27443
gen 27444
mp 377 26764 27445
intro 27446
spec 213 1 3102
mp 207 27448 9772
intro 27449
gen 27450
mp 368 27447 27451
intro 27452
imp 346 89
all 27454
= 22501 17
imp 27456 89
all 27457
imp 27458 89
imp 27459 89
imp 646 27460
imp 27461 89
imp 27462 89
all 27463
imp 27464 89
* 208 5
spec 330 27466 3102
spec 27465 17 27467
imp 654 89
all 27469
imp 27470 89
spec 27469 1 3102
imp 22508 654
* 411 1
+ 27474 5
= 27475 542
imp 27476 89
all 27477
imp 27478 89
imp 27479 89
imp 1032 27480
imp 27481 89
imp 27482 1041
all 27483
= 339 549
imp 27485 89
all 27486
imp 27487 89
imp 27488 89
imp 337 27489
imp 27490 89
= 549 348
imp 27492 89
all 27493
imp 27494 89
imp 27495 89
imp 337 27496
imp 27497 89
imp 27491 27498
all 27499
all 27500
spec 359 127 3102
spec 27501 17 27502
spec 27484 5 27503
spec 27473 1 27504
mp 346 27505 3102
mp 355 27472 27506
intro 27507
mp 27471 3102 27508
intro 27509
gen 27510
mp 27455 27468 27511
intro 27512
dne 27513
gen 27514
gen 27515
gen 27516
mp 366 27453 27517
intro 27518
mp 345 3102 22631
intro 27520
dne 27521
mp 337 3102 27522
mp 343 3102 3102
intro 27524
intro 27525
mp 345 3102 27526
intro 27527
dne 27528
spec 494 1 3102
= 1 22644
subst 27531 339 142 3102 22652
subst 5986 339 348 22653 27532
mp 349 27530 27533
intro 27534
mp 496 3102 27535
intro 27536
gen 27537
mp 342 27529 27538
intro 27539
dne 27540
mp 352 27523 27541
intro 27542
intro 27543
gen 27544
gen 27545
gen 27546
gen 27547
mp 360 27519 27548
intro 27549
= 319 183
imp 27551 89
all 27552
imp 27553 89
imp 27554 89
imp 317 27555
imp 27556 89
imp 27557 89
all 27558
imp 27559 89
imp 329 27560
all 27561
= 17255 0
imp 27563 89
all 27564
imp 27565 89
imp 27566 89
imp 9777 27567
imp 27568 89
imp 27569 89
all 27570
imp 27571 89
ind 329
+ 58 0
= 27574 0
imp 27575 89
all 27576
imp 27577 89
imp 27578 89
imp 250 27579
imp 27580 89
spec 27570 0 3102
mp 250 3102 4870
* 208 0
+ 27584 0
= 27585 0
spec 27576 0 3102
* 6 0
+ 27588 0
= 27589 1
mul0 208
law 27591
add0 27584
law 27593
subst 27590 27584 0 27592 27594
mp 27586 27587 27595
intro 27596
mp 27578 27583 27597
intro 27598
mp 27581 27582 27599
intro 27600
mp 27572 27573 27601
+ 601 5
= 27603 313
imp 27604 89
all 27605
imp 27606 89
imp 27607 89
imp 13594 27608
imp 27609 89
imp 27610 89
all 27611
imp 27612 89
mp 323 3102 3102
intro 27614
intro 27615
mp 325 3102 27616
intro 27617
dne 27618
+ 11342 5
= 27620 591
imp 27621 89
all 27622
imp 27623 89
imp 27624 89
imp 2597 27625
imp 27626 89
imp 27627 89
all 27628
imp 27629 89
= 6 313
imp 27631 89
= 5004 591
imp 27633 89
all 27634
imp 27635 89
+ 601 183
= 27637 313
imp 27638 89
all 27639
imp 27640 89
imp 27641 89
imp 27636 27642
imp 27643 89
spec 27628 6 3102
imp 10912 89
imp 27646 19029
imp 6741 27647
spec 225 6 3102
spec 27648 313 27649
mp 19713 27650 3102
mp 27632 27651 3102
mp 27636 3102 27652
+ 318 6
= 27654 183
spec 27639 1 3102
+ 598 183
= 27657 1
s 319
s 22674
= 27660 208
refl 27659
law 27662
subst 27661 319 17 3102 27663
addS 318 5
law 27665
subst 27658 27659 183 27664 27666
mp 27655 27656 27667
intro 27668
mp 27641 27653 27669
intro 27670
mp 27644 27645 27671
intro 27672
mp 27630 3102 27673
intro 27674
+ 601 0
= 27676 313
imp 27677 89
all 27678
imp 27679 89
imp 27680 89
imp 5451 27681
imp 27682 89
spec 27628 0 3102
mp 5451 3102 5453
* 313 208
+ 27686 0
= 27687 183
spec 27678 208 3102
+ 23084 0
= 27690 1
+ 318 313
= 22931 1
+ 64 1
+ 64 183
= 27694 27695
= 1 183
refl 6
law 27698
subst 27697 6 313 3102 27699
subst 5455 313 6 27700 5468
+ 58 6
refl 27702
law 27703
subst 27696 6 313 27701 27704
subst 27693 27654 183 27667 27705
mulS 313 1
law 27707
add0 27686
law 27709
subst 27691 27686 27692 27708 27710
subst 27691 27692 183 27706 27711
mp 27688 27689 27712
intro 27713
mp 27680 27685 27714
intro 27715
mp 27683 27684 27716
intro 27717
mp 27630 3102 27718
intro 27719
mp 27632 27675 27720
intro 27721
dne 27722
mp 27630 3102 27723
intro 27724
gen 27725
mp 322 27619 27726
intro 27727
dne 27728
intro 27729
mp 325 3102 22823
intro 27731
dne 27732
mp 317 27730 27733
mp 27613 3102 27734
intro 27735
gen 27736
mp 328 3102 27737
intro 27738
dne 27739
intro 27740
gen 27741
mp 27562 27602 27742
gen 27743
mp 331 27550 27744
intro 27745
imp 19034 298
imp 259 27747
all 27748
imp 27749 302
imp 27750 89
imp 27751 89
imp 259 27752
imp 27753 89
imp 27754 89
all 27755
imp 27756 89
imp 310 27757
all 27758
imp 1479 298
imp 259 27760
all 27761
imp 27762 215
imp 27763 89
imp 27764 89
imp 259 27765
imp 27766 89
imp 27767 89
all 27768
imp 27769 89
ind 310
= 59 183
imp 27772 89
all 27773
imp 27774 89
imp 1479 27775
imp 259 27776
all 27777
imp 117 89
imp 27778 27779
imp 27780 89
imp 27781 89
imp 250 27782
imp 27783 89
spec 27768 208 3102
= 246 0
imp 27786 89
all 27787
imp 27788 89
spec 196 0 3102
spec 10073 1 10074
spec 10072 0 27791
mp 259 27792 3102
mp 1479 27793 3102
mp 27789 27790 27794
intro 27795
dne 27796
intro 27797
intro 27798
gen 27799
mp 27778 3102 27800
mp 117 27801 22483
intro 27802
mp 27781 27583 27803
intro 27804
mp 27784 27785 27805
intro 27806
mp 27770 27771 27807
= 8 591
imp 27809 89
all 27810
imp 27811 89
imp 27812 298
imp 259 27813
all 27814
imp 27815 18016
imp 27816 89
imp 27817 89
imp 259 27818
imp 27819 89
imp 27820 89
all 27821
imp 27822 89
* 5 183
= 246 27824
imp 27825 89
all 27826
imp 27827 89
* 17 313
= 59 27829
imp 27830 89
all 27831
imp 27832 89
imp 19034 27833
imp 259 27834
all 27835
= 128 27824
imp 27837 89
all 27838
imp 27839 89
imp 27840 89
imp 27836 27841
imp 27842 89
imp 27843 89
imp 27828 27844
imp 27845 89
spec 27821 19164 3102
spec 265 6 8323
mp 259 27848 3102
spec 250 5 3102
mp 17207 27849 27850
mp 27828 3102 27851
imp 27697 89
spec 14141 183 14143
imp 393 446
imp 259 27855
spec 27856 1 3102
mp 259 27857 3102
spec 281 17 14892
spec 224 183 18285
mp 19034 27860 3102
mp 27853 27861 3102
mp 317 27859 27862
mp 294 27858 27863
mp 298 27854 27864
mp 27833 3102 27865
intro 27866
= 64 27824
spec 27831 5 3102
= 2591 27829
subst 1205 1 183 3102 3424
* 1 313
= 318 27872
spec 66 183 3102
spec 27873 5 27874
subst 27870 183 1 27871 27875
mp 27868 27869 27876
intro 27877
mp 27833 3102 27878
intro 27879
mp 27853 27867 27880
intro 27881
dne 27882
intro 27883
intro 27884
gen 27885
mp 27836 3102 27886
= 8 27824
imp 27888 89
all 27889
imp 27890 89
spec 18356 1 18357
spec 6897 19164 27892
mp 136 27893 3102
spec 289 1 3102
spec 288 6 27895
mp 17207 27896 27850
mp 27891 27894 27897
mp 27840 27887 27898
intro 27899
mp 27843 27852 27900
intro 27901
mp 27846 27847 27902
intro 27903
intro 27904
mp 303 3102 9969
intro 27906
dne 27907
mp 136 27905 27908
intro 27909
mp 301 3102 3102
intro 27911
intro 27912
mp 303 3102 27913
intro 27914
dne 27915
mp 301 27910 27916
intro 27917
mp 304 3102 3102
intro 27919
intro 27920
mp 306 3102 27921
intro 27922
dne 27923
mp 304 27918 27924
intro 27925
mp 306 3102 8176
intro 27927
dne 27928
mp 259 27926 27929
intro 27930
mp 307 27931 3102
mp 27823 3102 27932
intro 27933
gen 27934
mp 309 3102 27935
intro 27936
dne 27937
intro 27938
gen 27939
mp 27759 27808 27940
gen 27941
mp 312 27746 27942
intro 27943
+ 14156 1
= 27945 69
imp 27946 89
all 27947
imp 27948 89
= 25 14156
imp 27950 89
all 27951
imp 27952 89
= 128 5289
imp 27954 89
all 27955
imp 27956 89
+ 5289 1
= 27958 5
imp 27959 89
all 27960
imp 27961 89
imp 27962 136
imp 27957 27963
spec 6898 11066 6899
spec 27964 59 27965
= 5 11066
spec 3334 11066 3335
= 1 14156
refl 11066
law 27970
subst 27969 11066 5 17900 27971
mp 27967 27968 27972
mp 27953 27966 27973
= 27958 163
imp 27975 89
all 27976
imp 27977 89
imp 259 27978
imp 6954 27979
= 162 761
imp 27981 89
all 27982
imp 27983 89
imp 123 27984
imp 3113 27985
all 27986
spec 18010 5 18011
spec 27987 51 27988
spec 27980 1 27989
mp 8246 27990 8261
mp 259 27991 3102
mp 27949 27974 27992
intro 27993
gen 27994
gen 27995
mp 290 27944 27996
intro 27997
+ 5321 1
= 27999 5126
imp 28000 89
all 28001
imp 28002 89
= 7305 18
imp 28004 89
all 28005
imp 28006 89
imp 28007 6895
all 28008
spec 181 5 3102
spec 28009 1 28010
spec 179 51 28011
= 184 5126
imp 28013 89
all 28014
imp 28015 89
= 27999 183
imp 28017 89
all 28018
imp 28019 89
+ 5323 1
= 28021 313
imp 28022 89
all 28023
imp 28024 89
= 28021 5
imp 28026 89
all 28027
imp 28028 89
imp 6741 28029
imp 28025 28030
+ 10850 1
= 28032 17
imp 28033 89
all 28034
imp 28035 89
= 28032 5
imp 28037 89
all 28038
imp 28039 89
imp 123 28040
imp 28036 28041
all 28042
spec 140 5126 3102
spec 28043 6 28044
spec 28031 5123 28045
= 5126 6
imp 10916 28029
spec 125 5126 3102
spec 28048 6 28049
subst 27697 6 5097 10927 27699
subst 10916 5097 6 28051 10914
mp 28047 28050 28052
mp 28020 28046 28053
= 7 5126
imp 28055 89
all 28056
imp 28057 89
spec 17834 5123 17835
mp 188 28059 3102
= 208 5123
spec 18546 5123 18547
subst 5127 5123 246 5125 5143
subst 5002 246 5123 28063 5145
mp 28061 28062 28064
mp 28058 28060 28065
mp 28016 28054 28066
mp 28003 28012 28067
intro 28068
gen 28069
gen 28070
mp 283 27998 28071
intro 28072
= 1620 378
imp 28074 89
all 28075
imp 28076 89
* 127 64
= 28078 69
spec 28075 64 3102
* 142 1069
= 28081 1
* 268 5
* 761 17
= 28084 2591
refl 28083
law 28086
subst 28085 268 17 3102 28087
= 1 28084
spec 14724 5 14725
subst 28089 28083 28078 28090 28087
subst 28082 28083 69 28088 28091
mp 28079 28080 28092
intro 28093
mp 28077 3102 28094
intro 28095
gen 28096
mp 271 3102 28097
intro 28098
dne 28099
intro 28100
gen 28101
gen 28102
gen 28103
mp 280 28073 28104
intro 28105
+ 1233 1
= 28107 69
imp 28108 89
all 28109
imp 28110 89
= 28107 5
imp 28112 89
all 28113
imp 28114 89
imp 28115 259
imp 1237 28116
spec 10073 1233 10074
spec 28117 59 28118
= 51 1233
imp 7589 259
spec 125 51 3102
spec 28121 1233 28122
mp 28120 28123 19269
mp 1237 28119 28124
= 28107 163
imp 28126 89
all 28127
imp 28128 89
imp 259 28129
imp 523 28130
= 23351 761
imp 28132 89
all 28133
imp 28134 89
imp 123 28135
imp 389 28136
all 28137
spec 23366 5 23367
spec 28138 51 28139
spec 28131 1 28140
mp 255 28141 3102
mp 259 28142 3102
mp 28111 28125 28143
intro 28144
intro 28145
gen 28146
gen 28147
mp 267 28106 28148
intro 28149
gen 17215
mp 251 28150 28151
intro 28152
= 236 235
= 235 14576
imp 28155 14928
imp 17981 28156
= 14576 236
imp 28158 767
imp 6895 28159
all 28160
spec 241 5 3102
spec 28161 17 28162
spec 28157 1 28163
mp 405 28164 18020
* 127 6
= 1 28166
refl 235
law 28168
subst 28167 235 236 3102 28169
mp 28154 28165 28170
subst 1399 5 17 28171 5178
mp 37 3102 28172
intro 28173
= 14576 235
imp 28175 5937
imp 147 28176
* 142 208
= 28178 236
imp 28179 6012
imp 16802 28180
all 28181
spec 241 17 3102
spec 28182 5 28183
spec 28177 1 28184
mp 132 28185 3102
mp 237 28186 3102
mp 37 3102 28187
intro 28188
mp 18015 28174 28189
intro 28190
dne 28191
intro 28192
gen 28193
gen 28194
gen 28195
mp 245 28153 28196
intro 28197
= 19164 0
= 142 143
= 1 7206
refl 5328
law 28202
subst 28201 5328 127 6642 28203
subst 28200 0 1 7069 28204
subst 5965 128 17 3102 28205
intro 28206
= 27694 0
= 24375 0
imp 28209 206
spec 233 64 3102
spec 28210 1 28211
+ 1069 5
= 28213 1
= 1 27824
mulS 1 5
law 28216
refl 19164
law 28218
subst 28215 19164 27694 28217 28219
subst 28214 19164 0 3102 28220
mp 28208 28212 28221
mp 206 28207 28222
intro 28223
+ 28166 19164
+ 28166 0
= 28225 28226
+ 1 27824
= 28228 5129
= 27824 0
imp 28229 28230
+ 1 27829
= 28232 13
= 27829 5
imp 28233 28234
all 28235
spec 46 19164 3102
spec 28236 0 28237
spec 28231 28166 28238
* 142 183
+ 28240 27824
= 28241 1
* 128 6
* 3827 183
= 28244 1
* 17 6
= 5243 1
+ 28240 0
= 1 28248
add0 28166
law 28250
refl 28226
law 28252
subst 28249 28226 28166 28251 28253
= 1 28240
refl 28166
law 28256
subst 28255 28166 28246 3102 28257
subst 28247 28166 28226 28254 28258
= 28244 19529
refl 28243
law 28261
subst 28260 128 17 3102 28262
subst 28245 28246 28226 28259 28263
+ 8317 127
+ 64 28265
+ 1 28266
= 1 28244
* 4552 5097
* 6715 5282
= 28270 1
+ 1 64
+ 28272 28265
+ 26323 1
+ 5 24375
= 28274 28275
spec 22 64 5058
spec 28276 28265 28277
* 1 5097
* 127 5097
+ 28279 28280
* 5 5282
* 142 5282
+ 28282 28283
= 28284 1
+ 28272 28280
+ 26323 28283
= 28287 28274
= 28283 1
+ 127 8317
spec 4538 8317 4539
+ 5289 163
+ 5291 161
= 28293 1
+ 127 163
+ 142 161
= 28296 143
refl 28295
law 28298
subst 28297 163 8317 14619 28299
= 28293 18846
refl 28292
law 28302
subst 28301 5289 127 5302 28303
subst 28294 28295 28290 28300 28304
spec 5309 5 5315
subst 28289 28292 28290 28305 28306
subst 28289 28290 28265 28291 28307
refl 28286
law 28309
subst 28288 28280 28265 28308 28310
+ 1 28283
= 28284 28312
= 28282 1
+ 52 64
+ 11066 1069
+ 1 1069
= 28316 28317
refl 28315
law 28319
subst 28318 52 1 11084 28320
spec 11091 5 11092
subst 28314 28315 28272 28321 28322
refl 28281
law 28324
subst 28313 28279 28272 28323 28325
subst 28285 28286 28273 28311 28326
* 6715 1
+ 59 1620
= 28328 28329
spec 79 127 23847
spec 28330 5097 28331
subst 28271 28281 28273 28327 28332
subst 28271 28273 28267 28278 28333
* 4552 6
* 6715 183
= 28336 28328
refl 28335
law 28338
subst 28337 6 5097 10927 28339
spec 4538 1 4539
subst 28260 128 4552 28341 28262
subst 28245 28335 28269 28340 28342
subst 28245 28269 28267 28334 28343
subst 28268 28243 28267 28344 28262
+ 28265 28272
+ 945 142
+ 28347 26323
= 28348 1
+ 64 127
+ 1 28350
+ 8317 28351
+ 1069 142
+ 5 28353
+ 945 28354
= 28355 1
+ 8317 28350
+ 1 28357
+ 945 28353
+ 5 28359
= 28360 8
+ 945 24375
+ 1069 18693
= 28362 28363
spec 26491 64 26492
spec 28364 127 28365
refl 28358
law 28367
subst 28361 28357 28266 28366 28368
spec 26491 1 26492
spec 25584 28350 28370
subst 28356 28358 28267 28369 28371
+ 127 28272
+ 8317 28373
+ 142 26323
+ 945 28375
= 28376 18693
= 28375 1
+ 127 64
+ 1 28379
+ 142 1069
+ 5 28381
= 28382 8
spec 4538 64 4539
refl 28380
law 28385
subst 28383 28379 28350 28384 28386
spec 7289 64 24154
subst 28378 28380 28351 28387 28388
refl 28374
law 28390
subst 28377 28373 28351 28389 28391
+ 28347 1
+ 945 143
= 28393 28394
+ 14296 5
+ 28396 1
= 28397 26487
all 28398
spec 23 8317 3102
spec 28399 127 28400
spec 28395 28272 28401
subst 28349 28374 28352 28392 28402
subst 28349 28352 28267 28372 28403
+ 28265 19164
+ 28347 27824
= 28406 28393
= 27824 1
= 27824 59
subst 28409 6 5097 10927 28219
subst 28408 28279 28272 28323 28410
refl 28405
law 28412
subst 28407 19164 28272 28411 28413
= 28241 28228
= 28240 1
= 28240 1620
subst 28417 6 5097 10927 28257
subst 28416 28280 28265 28308 28418
refl 28225
law 28420
subst 28415 28166 28265 28419 28421
subst 28242 28405 28346 28414 28422
subst 28242 28346 28267 28404 28423
subst 28242 28267 28243 28345 28424
subst 28242 28243 28226 28264 28425
mp 28227 28239 28426
mp 28199 28224 28427
mp 5937 3102 28428
intro 28429
gen 28430
mp 131 3102 28431
intro 28432
dne 28433
intro 28434
intro 28435
gen 28436
gen 28437
gen 28438
mp 242 28198 28439
intro 28440
+ 5 208
= 28442 0
imp 28443 4872
imp 232 28444
all 28445
= 5129 0
imp 28447 5847
ind 232
mp 28448 28449 5895
= 9 0
nz 8
law 28452
s 18
= 28454 1
+ 17 6
= 1 28456
addS 5 1
law 28458
refl 28442
law 28460
subst 28457 28442 9 28459 28461
subst 28455 28442 0 3102 28462
mp 28451 28453 28463
intro 28464
dne 28465
intro 28466
intro 28467
gen 28468
mp 28446 28450 28469
gen 28470
mp 234 28441 28471
intro 28472
spec 6750 1 6751
spec 6805 5 28474
spec 12803 1 12804
mp 123 28476 3102
mp 202 28477 3102
mp 201 28475 28478
mp 219 28479 3102
mp 6830 6831 28480
intro 28481
dne 28482
intro 28483
intro 28484
gen 28485
gen 28486
mp 230 28473 28487
intro 28488
mp 207 27448 3102
spec 1292 1 3102
+ 591 5
= 28492 1
subst 4536 150 17 3102 4542
subst 1501 17 150 28494 5481
= 28492 143
+ 51 4552
+ 127 208
+ 142 6
= 1 28499
= 28499 1
+ 142 5097
= 28502 1
+ 51 3827
= 28504 246
refl 11019
law 28506
subst 28505 128 4552 28341 28507
spec 10902 1 10908
subst 28503 11019 28497 28508 28509
= 28499 143
refl 28498
law 28512
subst 28511 208 246 5145 28513
subst 28501 11018 28497 28510 28514
subst 28500 28498 28497 28515 28513
+ 5284 1
+ 11016 5
= 28518 1
+ 11016 1
= 28520 10901
spec 12143 127 12144
spec 28521 1 28522
subst 28519 11019 28497 28508 28523
= 28492 13
refl 695
law 28526
subst 28525 313 5284 18874 28527
subst 28493 28517 28497 28524 28528
subst 28493 28497 28498 28516 28529
subst 28496 208 5 17254 28530
subst 28493 150 17 28495 28531
mp 3078 28491 28532
intro 28533
mp 1294 3102 28534
intro 28535
gen 28536
mp 211 28490 28537
intro 28538
dne 28539
mp 3081 3102 28540
intro 28541
= 127 128
subst 28543 0 1 7069 7075
subst 7061 25 5 3102 28544
mp 37 3102 28545
intro 28546
dne 28547
mp 3081 3102 28548
intro 28549
mp 207 28542 28550
intro 28551
dne 28552
mp 3081 3102 28553
intro 28554
gen 28555
mp 122 3102 28556
intro 28557
dne 28558
intro 28559
intro 28560
gen 28561
gen 28562
mp 226 28489 28563
intro 28564
= 8 183
imp 28566 89
all 28567
imp 28568 89
imp 1160 28569
all 28570
imp 221 28571
all 28572
imp 112 89
imp 28574 1479
all 28575
ind 221
mp 112 3102 9713
intro 28578
dne 28579
intro 28580
gen 28581
mp 28576 28577 28582
spec 189 17 8480
spec 18017 1 3102
imp 665 21392
spec 190 17 3102
spec 28586 1 28587
mp 136 28588 3102
subst 3152 208 5 17254 28589
mp 3081 3102 28590
intro 28591
mp 302 28585 28592
mp 294 28584 28593
subst 27812 208 5 17254 28594
mp 14819 3102 28595
intro 28596
gen 28597
mp 211 28490 28598
intro 28599
dne 28600
mp 28569 3102 28601
intro 28602
spec 112 6 3102
subst 19034 0 1 7069 28604
mp 28569 3102 28605
intro 28606
mp 207 28603 28607
intro 28608
dne 28609
intro 28610
gen 28611
intro 28612
gen 28613
mp 28573 28583 28614
mp 222 28565 28615
intro 28616
imp 4872 89
= 6 208
imp 28619 89
all 28620
imp 28621 89
imp 28618 28622
imp 213 28623
all 28624
imp 5847 89
imp 4866 89
all 28627
imp 28628 89
imp 28626 28629
ind 213
mp 5847 3102 4817
intro 28632
dne 28633
intro 28634
mp 28630 28631 28635
= 208 208
spec 28620 1 3102
mp 28637 28638 5170
intro 28639
intro 28640
intro 28641
gen 28642
mp 28625 28636 28643
mp 214 28617 28644
intro 28645
mp 201 28475 3102
spec 125 1 3102
spec 124 5 28648
mp 1205 28649 6614
mp 219 28647 28650
mp 6830 6831 28651
intro 28652
intro 28653
gen 28654
gen 28655
mp 205 28646 28656
intro 28657
nz 1
law 28659
= 28442 5131
= 5149 5129
= 6 0
imp 28662 28663
+ 1 183
= 28665 13
= 183 5
imp 28666 28667
all 28668
spec 46 208 3102
spec 28669 0 28670
spec 28664 5 28671
= 28456 1
subst 26095 5 5131 7177 3102
+ 17 5097
= 28675 1
spec 10841 1 10847
subst 28676 5037 26092 26102 28677
= 28456 25
subst 28679 208 246 5145 28461
subst 28673 5036 26092 28678 28680
subst 28673 26092 7 26110 28681
subst 28673 7 5131 28674 28682
mp 28661 28672 28683
mp 4872 28660 28684
mp 89 3102 28685
intro 28686
gen 28687
mp 194 3102 28688
intro 28689
dne 28690
intro 28691
gen 28692
mp 197 28658 28693
intro 28694
spec 17830 1 3102
= 4741 208
subst 1399 5 25 7047 5178
= 4741 1
+ 51 42
s 25
= 1 4742
= 4742 1
+ 42 51
= 10835 1
+ 1 5282
spec 5038 17 5040
+ 1 5321
= 10849 8
refl 28708
law 28710
subst 28709 5321 5282 5322 28711
= 6832 10843
spec 22 17 5058
spec 28713 51 28714
subst 28705 28708 28706 28712 28715
subst 28705 28706 28700 28707 28716
s 42
= 1 10835
+ 42 0
s 28720
= 10869 208
add0 42
law 28723
refl 28721
law 28725
subst 28722 28720 42 28724 28726
addS 42 0
law 28728
subst 28705 28721 28718 28727 28729
refl 28704
law 28731
subst 28719 28704 28718 28730 28732
= 4742 208
refl 28701
law 28735
subst 28734 25 42 4555 28736
subst 28703 28718 28704 28733 28737
subst 28703 28704 28700 28717 28738
subst 28702 28701 28700 28739 28736
+ 5284 5
= 28741 1
= 10894 246
refl 10840
law 28744
subst 28743 25 42 4555 28745
= 28517 11019
spec 12143 17 12144
spec 28747 1 28748
subst 28742 10840 28700 28746 28749
= 4741 13
refl 184
law 28752
subst 28751 183 5282 5342 28753
subst 28699 19484 28700 28750 28754
subst 28699 28700 28701 28740 28755
subst 28697 25 5 28698 28756
mp 185 28696 28757
intro 28758
mp 17832 3102 28759
intro 28760
gen 28761
mp 122 3102 28762
intro 28763
dne 28764
intro 28765
gen 28766
gen 28767
mp 191 28695 28768
intro 28769
spec 145 1 3102
+ 128 5
= 28772 18
= 7305 128
= 3827 127
imp 28774 28775
= 6961 8
= 4569 5
imp 28777 28778
all 28779
spec 40 128 3102
spec 28780 17 28781
spec 28776 5 28782
+ 3827 17
= 28784 1
+ 1 2742
+ 148 5
= 1 28787
= 28787 1
+ 2694 5
= 28790 1
+ 5 4552
spec 32 127 24015
+ 17 3827
= 28794 25
refl 10843
law 28796
subst 28795 128 4552 28341 28797
spec 10858 1 10862
subst 28791 10843 28792 28798 28799
subst 28791 28792 28786 28793 28800
= 28787 13
refl 174
law 28803
subst 28802 150 2742 4540 28804
subst 28789 6832 28786 28801 28805
subst 28788 174 28786 28806 28804
+ 4552 5
+ 6715 17
= 28809 1
+ 1 150
+ 5 148
= 28812 8
refl 28811
law 28814
subst 28813 150 2742 4540 28815
+ 6715 1
= 28817 7288
spec 22 127 5058
spec 28818 5 28819
subst 28810 28811 28786 28816 28820
= 28784 42
refl 28772
law 28823
subst 28822 128 4552 28341 28824
subst 28785 28808 28786 28821 28825
subst 28785 28786 174 28807 28826
subst 28785 174 18 3102 28827
mp 28773 28783 28828
mp 129 28771 28829
intro 28830
mp 147 3102 28831
intro 28832
gen 28833
mp 177 3102 28834
intro 28835
dne 28836
intro 28837
gen 28838
gen 28839
gen 28840
mp 182 28770 28841
intro 28842
= 18775 161
imp 28844 89
all 28845
imp 28846 89
= 18787 14580
imp 28848 89
all 28849
imp 28850 89
+ 8317 1620
+ 14580 28852
= 28853 161
spec 28849 28852 3102
+ 945 64
+ 18642 28856
= 28857 2532
= 1 4287
refl 505
law 28860
subst 28859 505 142 3102 28861
subst 4277 142 505 28862 4279
* 4287 5
+ 945 28864
+ 18642 28865
* 4287 1
= 28866 28867
= 1 3827
refl 128
law 28870
subst 28869 128 17 3102 28871
subst 1501 17 128 28872 5481
= 28866 1
+ 8317 14296
+ 7273 28875
+ 64 28876
* 505 128
* 4287 3827
= 1 28879
= 28879 1
* 6722 4552
+ 17 542
* 28883 6715
= 28884 1
+ 64 8317
+ 7273 14296
+ 28886 28887
+ 1069 945
+ 2439 14306
+ 28889 28890
= 28891 1
+ 8317 28887
+ 64 28893
+ 945 28890
+ 1069 28895
= 28896 24375
+ 945 7283
+ 2439 18693
= 28898 28899
spec 26491 7273 26492
spec 28900 14296 28901
refl 28894
law 28903
subst 28897 28893 28876 28902 28904
+ 28889 1
= 28906 28363
spec 24480 8317 24481
spec 28907 28887 28908
subst 28892 28894 28877 28905 28909
* 5 4552
* 394 4552
+ 28911 28912
* 17 6715
* 542 6715
+ 28914 28915
= 28916 1
+ 28886 28912
+ 28889 28915
= 28919 28906
= 28915 1
+ 1588 14580
+ 2817 18642
= 28923 1
+ 7273 14580
+ 2439 18642
= 28926 7283
spec 7315 127 7316
refl 28925
law 28929
subst 28927 14580 14296 28928 28930
+ 1 18642
= 28923 28932
refl 28922
law 28934
subst 28933 1588 7273 7317 28935
subst 28924 28925 28887 28931 28936
* 542 8
+ 2817 2819
= 28938 28939
spec 17042 1 17043
spec 28940 127 28941
subst 28921 28922 28887 28937 28942
refl 28918
law 28944
subst 28920 28912 28887 28943 28945
+ 1 28915
= 28916 28947
= 28914 1
+ 59 8317
+ 69 945
= 28951 18694
refl 28950
law 28953
subst 28952 59 64 14063 28954
spec 23791 1 23792
spec 72 127 28956
subst 28949 28950 28886 28955 28957
refl 28913
law 28959
subst 28948 28911 28886 28958 28960
subst 28917 28918 28888 28946 28961
* 28883 1
+ 70 2819
= 28963 28964
* 150 1
+ 268 59
= 28966 28967
all 28968
spec 80 5 3102
spec 28969 394 28970
spec 28965 4552 28971
subst 28885 28913 28888 28962 28972
subst 28885 28888 28877 28910 28973
* 6722 128
* 28883 3827
= 28976 28963
refl 28975
law 28978
subst 28977 128 4552 28341 28979
* 1 3827
= 28879 28981
spec 16390 5 16391
refl 28878
law 28984
subst 28982 505 6722 28983 28985
subst 28881 28975 28882 28980 28986
subst 28881 28882 28877 28974 28987
subst 28880 28878 28877 28988 28985
+ 7273 8317
+ 64 28990
+ 14296 28991
+ 2439 945
+ 1069 28993
+ 14306 28994
= 28995 1
+ 14296 28990
+ 64 28997
+ 14306 28993
+ 1069 28999
= 29000 24375
= 28999 1
+ 14296 8317
+ 7273 29003
+ 14306 945
+ 2439 29005
= 29006 7283
+ 14306 1
+ 1 14306
= 29008 29009
spec 15 14296 3102
spec 29010 8317 29011
refl 29004
law 29013
subst 29007 29003 28875 29012 29014
+ 14306 7283
+ 2439 29008
= 29016 29017
+ 14402 8
+ 14402 1
+ 5 29020
= 29019 29021
all 29022
spec 34 14296 3102
spec 29023 7273 29024
spec 29018 8317 29025
subst 29002 29004 28876 29015 29026
refl 28998
law 29028
subst 29001 28997 28876 29027 29029
+ 14306 24375
+ 1069 29008
= 29031 29032
spec 29023 64 29024
spec 29033 28990 29034
subst 28996 28998 28877 29030 29035
* 505 1
+ 8317 29037
+ 14296 29038
+ 14306 28865
= 29040 29008
= 28865 1
+ 64 7273
+ 8317 29043
+ 1069 2439
+ 945 29045
= 29046 1
+ 8317 7273
+ 64 29048
+ 945 2439
+ 1069 29050
= 29051 24375
spec 18695 7273 18696
refl 29049
law 29054
subst 29052 29048 28990 29053 29055
spec 28364 7273 28365
subst 29047 29049 28991 29056 29057
= 28865 18693
= 28864 1
* 6722 1
* 28883 5
= 29062 1
+ 59 1588
+ 69 2817
= 29065 1
+ 64 1588
+ 1069 2817
= 29068 24375
refl 29067
law 29070
subst 29069 1588 7273 7317 29071
= 29065 17011
refl 29064
law 29074
subst 29073 59 64 14063 29075
subst 29066 29067 29043 29072 29076
spec 28965 1 28971
subst 29063 29064 29043 29077 29078
= 28864 64
refl 29037
law 29081
subst 29080 505 6722 28983 29082
subst 29060 29061 29043 29079 29083
refl 29038
law 29085
subst 29059 29037 29043 29084 29086
subst 29042 29044 28991 29058 29087
refl 29039
law 29089
subst 29041 29038 28991 29088 29090
+ 1 28865
= 28866 29092
+ 14580 29038
refl 29094
law 29095
subst 29093 14580 14296 28928 29096
subst 28874 29039 28992 29091 29097
subst 28874 28992 28877 29036 29098
subst 28874 28877 28878 28989 29099
subst 28868 128 17 28873 29100
subst 28858 505 142 28863 29101
mp 28854 28855 29102
intro 29103
mp 28851 3102 29104
intro 29105
gen 29106
mp 131 3102 29107
intro 29108
dne 29109
mp 28847 3102 29110
intro 29111
gen 29112
mp 146 3102 29113
intro 29114
dne 29115
intro 29116
intro 29117
gen 29118
gen 29119
gen 29120
gen 29121
mp 173 28843 29122
intro 29123
= 4272 148
imp 29125 89
all 29126
imp 29127 89
+ 2300 1
= 29129 4271
imp 29130 89
all 29131
imp 29132 89
+ 4271 8
= 29134 148
spec 29131 8 3102
+ 2300 18
= 29137 4552
= 29137 4288
= 29137 1
+ 5 4544
+ 1 29141
+ 505 128
+ 4287 3827
= 1 29144
= 29144 1
+ 6722 4552
+ 28883 6715
= 29148 1
+ 1 4544
+ 5 29150
spec 32 4544 24015
+ 394 4552
+ 5 29153
+ 542 6715
+ 17 29155
= 29156 25
= 29155 1
+ 1 4271
+ 5 2300
= 29160 8
spec 16390 127 16391
refl 29159
law 29163
subst 29161 4271 4544 29162 29164
+ 549 8
+ 5 4296
= 29166 29167
all 29168
spec 34 394 3102
spec 29169 1 29170
spec 16279 127 29171
subst 29158 29159 29150 29165 29172
refl 29154
law 29174
subst 29157 29153 29150 29173 29175
+ 28883 1
+ 17 3160
= 29177 29178
spec 10860 394 10861
spec 29179 4552 29180
subst 29149 29154 29151 29176 29181
subst 29149 29151 29142 29152 29182
+ 6722 128
+ 28883 3827
= 29185 29177
refl 29184
law 29187
subst 29186 128 4552 28341 29188
+ 1 3827
= 29144 29190
refl 29143
law 29192
subst 29191 505 6722 28983 29193
subst 29146 29184 29147 29189 29194
subst 29146 29147 29142 29183 29195
subst 29145 29143 29142 29196 29193
+ 4544 13
+ 7248 6803
= 29199 1
+ 1 6722
+ 127 29201
+ 5 28883
+ 142 29203
= 29204 1
+ 127 6722
+ 1 29206
+ 142 28883
+ 5 29208
= 29209 8
+ 142 25
= 29211 10857
spec 10906 5 10907
spec 29212 394 29213
refl 29207
law 29215
subst 29210 29206 29141 29214 29216
spec 7289 6722 24154
subst 29205 29207 29142 29217 29218
+ 394 13
+ 127 29220
+ 542 6803
+ 142 29222
= 29223 143
= 29222 1
+ 1 505
+ 5 4287
= 29227 8
refl 29226
law 29229
subst 29228 505 6722 28983 29230
spec 16279 5 29171
subst 29225 29226 29201 29231 29232
refl 29221
law 29234
subst 29224 29220 29201 29233 29235
+ 7248 1
+ 142 3160
= 29237 29238
= 16794 10903
all 29240
spec 23 127 3102
spec 29241 394 29242
spec 29239 13 29243
subst 29200 29221 29202 29236 29244
subst 29200 29202 29142 29219 29245
+ 4544 8
+ 7248 18
= 29248 29237
refl 29247
law 29250
subst 29249 8 13 16749 29251
+ 1 18
= 29137 29253
refl 29134
law 29255
subst 29254 4271 4544 29162 29256
subst 29140 29247 29198 29252 29257
subst 29140 29198 29142 29246 29258
subst 29140 29142 29143 29197 29259
subst 29139 128 17 28873 29260
subst 29138 505 142 28863 29261
mp 29135 29136 29262
intro 29263
mp 29133 3102 29264
intro 29265
gen 29266
mp 131 3102 29267
intro 29268
dne 29269
mp 29128 3102 29270
intro 29271
gen 29272
mp 146 3102 29273
intro 29274
dne 29275
intro 29276
intro 29277
gen 29278
gen 29279
gen 29280
gen 29281
mp 160 29124 29282
intro 29283
= 7287 17
spec 18000 8 3102
+ 394 18
= 29287 1
= 29287 13
= 1 4569
subst 29290 3827 127 3102 21716
subst 5551 127 3827 29291 20870
+ 1 6715
+ 4569 5
= 1 29294
= 29294 1
+ 6853 5
= 29297 1
+ 5 4537
spec 32 142 24015
+ 17 505
= 29301 25
spec 7355 1 7356
refl 7288
law 29304
subst 29302 143 4537 29303 29305
+ 17 3114
= 6854 29307
spec 10860 142 10861
spec 29308 1 29309
subst 29298 7288 29299 29306 29310
subst 29298 29299 29293 29300 29311
= 29294 13
spec 7355 5 7356
refl 7305
law 29315
subst 29313 3827 6715 29314 29316
subst 29296 28817 29293 29312 29317
subst 29295 7305 29293 29318 29316
+ 142 13
+ 394 6803
= 29321 1
+ 5 4569
= 29323 8
refl 29190
law 29325
subst 29324 3827 6715 29314 29326
spec 16280 1 16281
spec 10905 5 29328
subst 29322 29190 29293 29327 29329
= 29287 3114
refl 7287
law 29332
subst 29331 8 13 16749 29333
subst 29288 29320 29293 29330 29334
subst 29288 29293 7305 29319 29335
subst 29289 3827 127 29292 29336
subst 29288 128 17 28873 29337
mp 29285 29286 29338
intro 29339
mp 18002 3102 29340
intro 29341
gen 29342
mp 131 3102 29343
intro 29344
dne 29345
mp 6895 3102 29346
intro 29347
gen 29348
mp 131 3102 29349
intro 29350
dne 29351
intro 29352
intro 29353
gen 29354
gen 29355
gen 29356
mp 141 29284 29357
intro 29358
= 5131 1
spec 121 0 3102
= 5326 1
subst 29362 5 1 3102 7174
mp 29360 29361 29363
intro 29364
intro 29365
gen 29366
gen 29367
mp 126 29359 29368
intro 29369
= 5123 208
spec 115 51 3102
subst 2890 208 246 5145 5170
subst 5128 246 208 29373 5125
mp 29371 29372 29374
intro 29375
gen 29376
mp 118 29370 29377
intro 29378
spec 110 1 3102
mp 3 29380 15385
intro 29381
gen 29382
mp 113 29379 29383
intro 29384
= 5129 1
spec 105 0 3102
mp 29386 29387 5135
intro 29388
gen 29389
mp 108 29385 29390
intro 29391
* 1 0
= 29393 0
spec 100 0 3102
mul0 1
law 29396
mp 29394 29395 29397
intro 29398
gen 29399
mp 103 29392 29400
intro 29401
spec 95 1 3102
mp 56 29403 10996
intro 29404
gen 29405
mp 98 29402 29406
intro 29407
spec 90 51 3102
mp 53 29409 11084
intro 29410
gen 29411
mp 93 29408 29412
intro 29413
* 69 208
* 17 236
= 29415 29416
imp 84 29417
all 29418
* 59 0
* 5 29393
= 29420 29421
ind 84
* 69 0
= 29424 1
= 5902 70
= 1 5898
refl 29393
law 29428
subst 29427 29393 0 29397 29429
refl 5898
law 29431
subst 29426 0 29393 29430 29432
= 1 5902
subst 29434 5898 0 5910 29432
subst 4809 5898 29421 29433 29435
mul0 59
law 29437
subst 29425 0 29421 29436 29438
mp 29422 29423 29439
* 378 6
= 29441 1
+ 82 69
* 378 5
+ 29444 378
= 29445 1
+ 83 69
+ 26706 378
= 29448 1
+ 59 5
* 17 29450
+ 69 17
* 127 29452
= 29453 268
= 1 28246
mulS 5 1
law 29456
refl 236
law 29458
subst 29455 236 29450 29457 29459
refl 29451
law 29461
subst 29454 29450 236 29460 29462
= 1 29453
* 127 818
+ 26706 268
= 29465 29466
spec 24544 59 24545
spec 29467 5 29468
subst 29464 29451 29447 29469 29462
subst 29449 29451 29416 29463 29470
= 29445 25909
refl 29443
law 29473
subst 29472 82 83 3102 29474
subst 29446 29447 29416 29471 29475
mulS 69 1
law 29477
subst 29442 29443 29416 29476 29478
intro 29479
gen 29480
mp 29419 29440 29481
gen 29482
gen 29483
mp 87 29414 29484
intro 29485
* 2715 5
= 29487 1
* 1 18
* 5 2715
= 29490 1
+ 2591 64
+ 8317 1069
= 29493 1
+ 70 64
+ 163 1069
= 29496 800
spec 66 1 3102
spec 65 5 29498
refl 29495
law 29500
subst 29497 64 59 29499 29501
= 29493 28317
spec 65 17 29498
refl 29492
law 29505
subst 29503 2591 70 29504 29506
subst 29494 29495 77 29502 29507
spec 11075 5 11077
subst 29491 29492 77 29508 29509
* 2715 1
* 1 2715
= 29511 29512
spec 66 18 3102
spec 29513 1 29514
subst 29488 29489 77 29510 29515
gen 29516
gen 29517
gen 29518
mp 81 29486 29519
intro 29520
* 17 28442
+ 69 235
= 29522 29523
imp 72 29524
all 29525
* 5 5129
+ 59 5898
= 29527 29528
ind 72
* 17 5131
= 29531 1
+ 59 0
+ 69 0
= 29534 818
refl 29533
law 29536
subst 29535 0 5898 29435 29537
= 1 29534
add0 59
law 29540
subst 29539 29533 59 29541 29537
subst 7785 29533 29528 29538 29542
= 29531 70
refl 29527
law 29545
subst 29544 5129 1 5135 29546
subst 29532 59 29528 29543 29547
mp 29529 29530 29548
* 127 28456
= 29550 1
* 17 9
* 127 28454
= 29553 1
+ 68 17
* 127 18
+ 29556 127
= 29557 1
+ 71 17
+ 378 163
+ 29560 127
= 29561 1
+ 70 17
+ 69 29563
+ 163 127
+ 378 29565
= 29566 787
mulS 17 1
law 29568
subst 28167 235 29563 29569 28169
refl 29564
law 29571
subst 29567 29563 235 29570 29572
+ 29560 1
+ 378 800
= 29574 29575
+ 5019 1
+ 751 8
= 29577 29578
all 29579
spec 23 69 3102
spec 29580 70 29581
spec 29576 17 29582
subst 29562 29564 29523 29573 29583
= 29557 4552
refl 29555
law 29586
subst 29585 68 71 3102 29587
subst 29558 29559 29523 29584 29588
mulS 17 8
law 29590
subst 29554 29555 29523 29589 29591
= 29550 268
refl 29522
law 29594
subst 29593 28442 9 28459 29595
subst 29551 29552 29523 29592 29596
intro 29597
gen 29598
mp 29526 29549 29599
gen 29600
gen 29601
mp 75 29521 29602
intro 29603
= 236 27466
imp 65 29605
all 29606
= 29393 48
ind 65
= 5898 1
subst 29610 0 48 21249 29397
mp 29608 29609 29611
= 28246 1
= 29452 1
+ 64 5
= 1 12813
spec 62 1 3102
spec 61 5 29617
refl 27466
law 29619
subst 29616 27466 29615 29618 29620
= 29452 42
refl 29450
law 29623
subst 29622 59 64 3102 29624
subst 29614 29615 27466 29621 29625
subst 29613 29450 27466 29626 29457
intro 29627
gen 29628
mp 29607 29612 29629
gen 29630
mp 67 29604 29631
intro 29632
* 6 208
+ 236 208
= 29634 29635
imp 61 29636
all 29637
+ 29393 0
= 27584 29639
ind 61
= 27588 1
= 1 5899
add0 29393
law 29644
refl 29639
law 29646
subst 29643 29639 29393 29645 29647
subst 4809 29393 29639 29648 29430
subst 29642 0 29639 29649 27592
mp 29640 29641 29650
* 183 6
= 29652 1
+ 2007 183
= 29654 1
+ 60 6
+ 69 5
+ 29657 183
= 29658 1
+ 60 5
s 29660
+ 29657 17
s 29662
= 29663 1
+ 29450 1
s 29665
+ 29452 5
s 29667
= 29668 1
+ 29450 208
+ 29452 6
= 29671 5149
refl 29670
law 29673
subst 29672 29450 236 29460 29674
= 1 29671
addS 29450 1
law 29677
subst 29676 29670 29666 29678 29674
subst 29669 29670 29635 29675 29679
= 29663 208
+ 29657 1
+ 818 5
= 29682 29683
+ 475 1
+ 787 5
= 29685 29686
all 29687
spec 29 59 3102
spec 29688 1 29689
spec 29684 5 29690
refl 29661
law 29692
subst 29681 29660 29665 29691 29693
subst 29664 29666 29635 29680 29694
addS 60 5
law 29696
subst 29659 29661 29635 29695 29697
= 29654 28665
subst 29699 58 60 3102 27704
subst 29655 29656 29635 29698 29700
mulS 6 1
law 29702
subst 29653 27702 29635 29701 29703
intro 29704
gen 29705
mp 29638 29651 29706
gen 29707
mp 63 29633 29708
intro 29709
* 51 208
= 29711 208
imp 56 29712
all 29713
* 51 0
= 29715 0
ind 56
mul0 51
law 29718
mp 29716 29717 29719
* 51 6
= 29721 1
+ 55 51
+ 1988 51
= 29724 1
+ 55 0
s 29726
+ 1988 0
s 29728
= 29729 1
subst 18551 55 1 3102 18553
= 29729 208
add0 55
law 29733
refl 29727
law 29735
subst 29732 29726 55 29734 29736
subst 29730 18542 208 29731 29737
addS 55 0
law 29739
subst 29725 29727 208 29738 29740
mulS 51 1
law 29742
subst 29722 29723 208 29741 29743
intro 29744
gen 29745
mp 29714 29720 29746
mp 57 29710 29747
intro 29748
= 11066 1
+ 29393 1
+ 5898 5
= 29752 1
= 29752 13
refl 29751
law 29755
subst 29754 29393 0 29397 29756
subst 29753 2 1 15385 29757
mulS 1 0
law 29759
subst 29750 29751 1 29758 29760
gen 29761
mp 54 29749 29762
intro 29763
* 0 208
= 29765 0
imp 49 29766
all 29767
= 1227 0
ind 49
mp 29769 29770 19255
* 0 6
= 29772 1
+ 48 0
+ 2768 0
= 29775 1
add0 48
law 29777
subst 29776 48 0 3102 29778
mulS 0 1
law 29780
subst 29773 29774 0 29779 29781
intro 29782
gen 29783
mp 29768 29771 29784
mp 50 29764 29785
intro 29786
= 128 25
imp 29788 5937
= 143 8
imp 29790 6012
all 29791
spec 40 17 3102
spec 29792 5 29793
spec 29789 1 29794
= 2742 1
spec 14 5 5124
subst 29796 13 8 29797 3102
subst 7054 42 8 29798 4555
mp 36 29795 29799
intro 29800
gen 29801
gen 29802
gen 29803
mp 47 29787 29804
intro 29805
+ 17 208
= 29807 28442
imp 29808 37
imp 38 29809
all 29810
= 5131 5129
imp 29812 119
ind 38
subst 29362 5129 1 5135 3102
subst 768 5131 1 29815 7177
intro 29816
mp 29813 29814 29817
= 28701 9
inj 25 8
law 29820
= 10830 1
subst 29822 28442 9 28459 3102
= 1 10830
addS 17 1
law 29825
refl 29807
law 29827
subst 29824 29807 28701 29826 29828
subst 28703 29807 9 29823 29829
mp 29819 29821 29830
mp 36 3102 29831
intro 29832
intro 29833
gen 29834
mp 29811 29818 29835
gen 29836
gen 29837
mp 41 29806 29838
intro 29839
+ 127 18
= 29841 1
+ 2715 5
= 29843 1
+ 6803 1
= 2732 24402
spec 10860 17 10861
spec 29846 1 29847
= 29843 13
refl 19
law 29850
subst 29849 18 6803 6813 29851
subst 29844 29845 31 29848 29852
= 1 29843
+ 2715 1
= 29855 24401
spec 7307 5 7308
spec 29856 1 29857
subst 29854 19 20 29858 29851
subst 29842 19 31 29853 29859
gen 29860
gen 29861
gen 29862
mp 35 29840 29863
intro 29864
+ 17 13
+ 150 17
= 1 29867
spec 7307 1 7308
spec 10859 5 29869
refl 26
law 29871
subst 29868 26 29866 29870 29872
= 29841 128
refl 20
law 29875
subst 29874 8 13 16749 29876
subst 29842 29866 26 29873 29877
subst 29844 20 26 29878 29858
gen 29879
gen 29880
gen 29881
mp 30 29865 29882
intro 29883
+ 18 208
+ 17 28442
= 29885 29886
imp 21 29887
all 29888
+ 8 0
+ 5 5129
= 29890 29891
ind 21
+ 18 0
= 29894 1
= 18 25
= 1 5131
refl 5129
law 29898
subst 29897 5129 1 5135 29899
subst 29896 1 5129 29900 7179
add0 8
law 29902
subst 29895 8 29891 29901 29903
mp 29892 29893 29904
+ 2715 6
= 29906 1
s 19
s 29843
= 29909 1
s 20
s 29841
= 29912 1
+ 17 9
+ 127 28454
= 29915 128
refl 29914
law 29917
subst 29916 9 28442 28462 29918
= 1 29915
addS 17 8
law 29921
subst 29920 29914 29911 29922 29918
subst 29913 29914 29886 29919 29923
= 29909 208
refl 29908
law 29926
subst 29925 19 20 3102 29927
subst 29910 29911 29886 29924 29928
addS 18 1
law 29930
subst 29907 29908 29886 29929 29931
intro 29932
gen 29933
mp 29889 29905 29934
gen 29935
gen 29936
mp 24 29884 29937
intro 29938
= 28442 26087
imp 14 29940
all 29941
= 5129 2
ind 14
= 1 16784
refl 2
law 29946
subst 29945 2 1 15385 29947
subst 29360 1 2 29948 5135
mp 29943 29944 29949
s 13
= 1 26090
spec 11 1 3102
spec 10 5 29953
subst 29952 26087 29951 29954 26115
= 28454 208
refl 9
law 29957
subst 29956 8 13 3102 29958
subst 28455 29951 26087 29955 29959
subst 28673 9 26087 29960 28459
intro 29961
gen 29962
mp 29942 29950 29963
gen 29964
mp 16 29939 29965
intro 29966
+ 6 208
s 28442
= 29968 29969
imp 10 29970
all 29971
+ 208 0
= 29973 5130
ind 10
+ 6 0
= 29976 1
subst 28619 1 5129 29900 5170
add0 208
law 29979
subst 29977 208 5130 29978 29980
mp 29974 29975 29981
+ 183 6
= 29983 1
s 7
s 26093
= 29986 1
s 9
s 28454
= 29989 208
refl 29988
law 29991
subst 29990 9 28442 28462 29992
= 29986 208
refl 29985
law 29995
subst 29994 7 9 3102 29996
subst 29987 29988 29969 29993 29997
addS 6 1
law 29999
subst 29984 29985 29969 29998 30000
intro 30001
gen 30002
mp 29972 29982 30003
gen 30004
mp 12 29967 30005
intro 30006
+ 0 208
= 30008 208
imp 3 30009
all 30010
= 5905 0
ind 3
mp 30012 30013 5907
+ 0 6
= 30015 1
s 2
s 16784
= 30018 208
refl 30017
law 30020
subst 30019 2 1 3102 30021
addS 0 1
law 30023
subst 30016 30017 208 30022 30024
intro 30025
gen 30026
mp 30011 30014 30027
mp 4 30007 30028"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n5 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8)))) → False)) → False))))) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((((n1 = 0) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False)))) → False)) → False) → ((((n1 = 0) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False))))) → False)) → False)) → ((((((n1 = 0) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False))))) → False)) → False) → ((((n1 = 0) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False)))) → False)) → False)) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((((n1 = 0) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False)))) → False)) → False) → (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False))))) → (((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False)))) → ((((n1 = 0) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False)))) → False)) → False)) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((n1 = 0) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False)))) → False)) → False) → ((n1 = 0) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((((n2 = 0) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False)))) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False)))) → False)) → False) → (((((n2 = 0) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False)))) → False)) → False) → (((((n1 * n2) = 0) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = (n1 * n2)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False)))) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((((n1 = 0) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False)))) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (((((n2 = 0) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False)))) → False)) → False) → ((((n2 = 0) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False)))) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((((n1 = 0) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False)))) → False)) → False) → False) → (((n1 = 0) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 = 0) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n1 = 0) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4)))) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False)))) → False)) → False) → (((((n3 * n1) = 0) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4)))) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = (n3 * n1)) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ n0)) → False)) → False)))) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((((n1 = 0) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False)))) → False)) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n8 * n9))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n8) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n5) → False)) → False) → False)) → False))))) → ((((n6 = 0) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n7) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n7)))) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n5) → False)) → False)))) → False)) → False)))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((((n1 * n2) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, (((n1 * n4) = (Nat.succ n0)) → False)) → False) → (n3 = (Nat.succ n2))) → (((((∀ n4 : Nat, (((n1 * n4) = (Nat.succ n0)) → False)) → False) → False) → (n3 = n2)) → False)) → False) → ((((n1 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((((n1 * n3) + n4) = (Nat.succ n0)) → False)) → False) → False)) → False)) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n8) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n12)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((n11 = (n9 + n13)) → ((((n12 = (n10 + n14)) → (((((∀ n15 : Nat, (((n13 + n15) = n14) → False)) → False) → (((n8 = n7) → ((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n14) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → ((((∀ n8 : Nat, (((n5 + n8) = n6) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n6) → False)) → False)) → False)) → False)))))))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∃ n7 : Nat, ((n5 * n7) = n6)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((n1 = 0) → False) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))) → (((n1 = 0) → False) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n1)) → (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))))) ∧ ((((n1 = 0) → False) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n1)) → (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0))))))) → (((n1 = 0) → False) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((n1 = 0) → False) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))) → (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))) ∧ ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0))))) → (((n1 = 0) → False) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((n1 = 0) → False) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))) → ((n1 = 0) → False)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → False) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = 0) → False) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n0))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → False) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)))))) → ((((n2 = 0) → False) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)))))) → ((((n1 * n2) = 0) → False) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, ((n3 * n4) = (n1 * n2))) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n0))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (((n1 = 0) → False) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 + n3) = n1)) → ((((n2 = 0) → False) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)))))) → (((n2 = 0) → False) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n1))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((n1 = 0) → False) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))) → False) → (((n1 = 0) → False) → (∃ n2 : Nat, ((n0 + n2) = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 = 0) → False) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → ((((n1 = 0) → False) ∧ (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n4)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4))))) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)))))) → ((((n3 * n1) = 0) → False) ∧ (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n4)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4))))) → ((∃ n5 : Nat, ((n4 * n5) = (n3 * n1))) → (∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ n0)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → ((((n1 = 0) → False) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n8 * n9))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n8)) ∧ (∃ n9 : Nat, (((Nat.succ n8) + n9) = n5))))))) → (((n6 = 0) → False) ∧ (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n7)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n7)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n7))))) → ((∃ n8 : Nat, ((n7 * n8) = n6)) → (∃ n8 : Nat, (((Nat.succ n7) + n8) = n5)))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (((n1 * n2) + n4) = n0))))) → ((((∃ n4 : Nat, ((n1 * n4) = (Nat.succ n0))) → (n3 = (Nat.succ n2))) ∧ (((∃ n4 : Nat, ((n1 * n4) = (Nat.succ n0))) → False) → (n3 = n2))) → (((n1 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (((n1 * n3) + n4) = (Nat.succ n0)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n8) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n12)))) → (∃ n13 : Nat, (∃ n14 : Nat, ((n11 = (n9 + n13)) ∧ ((n12 = (n10 + n14)) ∧ ((∃ n15 : Nat, ((n13 + n15) = n14)) ∧ ((n8 = n7) → (∃ n15 : Nat, (((Nat.succ n13) + n15) = n14)))))))))))))))))) → ((∃ n8 : Nat, ((n5 + n8) = n6)) ∧ ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) → (∃ n8 : Nat, (((Nat.succ n5) + n8) = n6))))))))))))))))))) :=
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
