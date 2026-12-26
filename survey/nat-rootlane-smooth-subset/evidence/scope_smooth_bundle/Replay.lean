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
imp 906 10"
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
hyp
mp 1969 2691 2691
mp 1987 2691 2691
mp 2394 2691 2691
mp 2397 2691 2691
mp 2414 2691 2691
mp 2425 2691 2691
mp 2429 2691 2691
mp 2434 2691 2691
mp 2438 2691 2691
mp 2610 2691 2691
mp 2623 2691 2691
mp 2660 2702 2691
intro 2703
mp 2663 2701 2704
intro 2705
mp 2666 2700 2706
intro 2707
mp 2669 2699 2708
intro 2709
mp 2672 2698 2710
intro 2711
mp 2675 2697 2712
intro 2713
mp 2678 2696 2714
intro 2715
mp 2681 2695 2716
intro 2717
mp 2684 2694 2718
intro 2719
mp 2687 2693 2720
intro 2721
mp 2690 2692 2722
intro 2723
intro 2724
= 128 127
imp 2726 89
all 2727
imp 2728 89
= 143 142
imp 2730 89
all 2731
imp 2732 89
* 591 549
s 2734
= 7 2735
imp 2736 89
all 2737
imp 2738 89
* 1 2735
+ 2740 5
= 720 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
imp 2739 2746
imp 2747 89
imp 2748 2409
imp 2733 2749
= 25 394
imp 2751 89
all 2752
imp 2753 89
imp 298 760
imp 1211 2755
all 2756
imp 2757 89
imp 207 2758
imp 2759 89
imp 2056 2760
imp 2754 2761
all 2762
* 2010 720
s 2764
= 7 2765
imp 2766 89
all 2767
imp 2768 89
* 1 2765
+ 2770 5
= 896 2771
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
imp 2769 2776
imp 2777 89
imp 2778 2760
imp 541 2779
all 2780
imp 2763 2781
all 2782
= 2 142
imp 2784 89
all 2785
imp 2786 89
* 51 549
s 2788
= 7 2789
imp 2790 89
all 2791
imp 2792 89
* 1 2789
+ 2794 5
= 720 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2793 2800
imp 2801 89
imp 2802 2409
imp 2787 2803
all 2804
ind 2763
= 846 2789
imp 2807 89
all 2808
imp 2809 89
+ 2794 51
= 720 2811
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
imp 2810 2816
imp 2817 89
* 51 720
s 2819
= 184 2820
imp 2821 89
all 2822
imp 2823 89
* 1 2820
+ 2825 17
= 896 2826
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
imp 2824 2831
imp 2832 89
= 7 2820
imp 2834 89
all 2835
imp 2836 89
+ 2825 5
= 896 2838
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
imp 2837 2843
imp 2844 89
imp 2845 119
imp 2833 2846
* 51 896
s 2848
= 184 2849
imp 2850 89
all 2851
imp 2852 89
* 1 2849
+ 2854 17
= 903 2855
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 2853 2860
imp 2861 89
= 7 2849
imp 2863 89
all 2864
imp 2865 89
+ 2854 5
= 903 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2866 2872
imp 2873 89
imp 2874 119
imp 2862 2875
all 2876
* 313 903
s 2878
= 184 2879
imp 2880 89
all 2881
imp 2882 89
* 1 2879
+ 2884 17
= 949 2885
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 2883 2890
imp 2891 89
= 7 2879
imp 2893 89
all 2894
imp 2895 89
+ 2884 5
= 949 2897
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 2896 2902
imp 2903 89
imp 2904 119
imp 2892 2905
all 2906
all 2907
= 956 492
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
imp 490 2913
imp 2914 89
= 956 647
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 646 2920
imp 2921 89
imp 2922 119
imp 2915 2923
all 2924
all 2925
all 2926
spec 660 549 2691
spec 2927 542 2928
spec 2908 0 2929
spec 2877 1 2930
spec 2847 51 2931
mp 2802 2932 2691
mp 2818 2933 2691
refl 1
law 2935
subst 1205 1 51 2934 2936
imp 1471 786
imp 1211 2938
all 2939
= 51 0
imp 2941 89
= 0 51
= 246 51
imp 2944 89
all 2945
imp 2946 89
= 0 1
imp 2948 89
imp 259 2949
spec 204 0 2691
spec 2950 51 2951
spec 250 0 2691
mp 2947 2952 2953
refl 51
law 2955
subst 1203 51 0 2691 2956
mp 2943 2954 2957
intro 2958
mp 2942 2691 2959
= 51 1
imp 2961 89
imp 1120 2962
spec 204 51 2691
spec 2963 1 2964
mp 1120 2691 2691
intro 2966
intro 2967
mp 1210 2691 2968
intro 2969
dne 2970
mp 1120 2965 2971
subst 1205 1 51 2691 2936
mp 2961 2972 2973
intro 2974
spec 1472 1 2691
mp 1471 2976 2691
mp 1203 2975 2977
intro 2978
dne 2979
intro 2980
intro 2981
gen 2982
mp 2940 2960 2983
intro 2984
subst 2760 51 1 2937 2985
intro 2986
intro 2987
gen 2988
mp 2805 2806 2989
= 7 898
imp 2991 89
all 2992
imp 2993 89
+ 904 5
= 903 2995
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
imp 2994 3000
imp 3001 89
imp 3002 89
all 3003
* 183 903
s 3005
= 7 3006
imp 3007 89
all 3008
imp 3009 89
* 1 3006
+ 3011 5
= 949 3012
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
imp 3010 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
= 956 348
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 337 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
all 3032
spec 365 720 2691
spec 3033 549 3034
spec 3022 5 3035
= 7 542
imp 3037 89
all 3038
imp 3039 89
imp 446 3040
imp 1211 3041
all 3042
imp 3043 89
imp 1340 3044
imp 3045 89
* 591 720
s 3047
= 7 3048
imp 3049 89
all 3050
imp 3051 89
* 1 3048
+ 3053 5
= 896 3054
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
imp 3052 3059
imp 3060 89
imp 3061 89
all 3062
* 183 896
s 3064
= 7 3065
imp 3066 89
all 3067
imp 3068 89
* 1 3065
+ 3070 5
= 903 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 3069 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
= 949 348
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 337 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
all 3091
spec 365 549 2691
spec 3092 542 3093
spec 3081 17 3094
= 7 549
imp 3096 89
all 3097
imp 3098 89
imp 527 3099
imp 1211 3100
all 3101
imp 3102 89
imp 1760 3103
imp 3104 89
= 7 720
imp 3106 89
all 3107
imp 3108 89
imp 298 3109
imp 1211 3110
all 3111
imp 3112 89
imp 207 3113
imp 3114 89
* 2108 903
s 3116
= 695 3117
imp 3118 89
all 3119
imp 3120 89
* 1 3117
+ 3122 127
= 949 3123
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 3121 3128
imp 3129 89
= 2624 3117
imp 3131 89
all 3132
imp 3133 89
+ 3122 69
= 949 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
imp 3134 3140
imp 3141 89
s 378
+ 3143 1
= 3144 951
imp 3145 89
all 3146
imp 3147 89
+ 957 378
= 956 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
imp 3148 3154
imp 3155 89
= 7 951
imp 3157 89
all 3158
imp 3159 89
+ 957 5
= 956 3161
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
imp 3160 3166
imp 3167 89
= 69 1
imp 3168 3169
imp 3156 3170
s 2097
* 3172 956
s 3173
= 184 3174
imp 3175 89
all 3176
imp 3177 89
v n13
* 1 3174
+ 3180 17
= 3179 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 3178 3186
imp 3187 89
= 7 3174
imp 3189 89
all 3190
imp 3191 89
+ 3180 5
= 3179 3193
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
imp 3192 3198
imp 3199 89
imp 3200 119
imp 3188 3201
all 3202
* 313 3179
s 3204
= 184 3205
imp 3206 89
all 3207
imp 3208 89
v n14
* 1 3205
+ 3211 17
= 3210 3212
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
imp 3209 3217
imp 3218 89
= 7 3205
imp 3220 89
all 3221
imp 3222 89
+ 3211 5
= 3210 3224
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 3223 3229
imp 3230 89
imp 3231 119
imp 3219 3232
all 3233
all 3234
v n15
= 3236 492
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 490 3241
imp 3242 89
= 3236 647
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 646 3248
imp 3249 89
imp 3250 119
imp 3243 3251
all 3252
all 3253
all 3254
spec 660 903 2691
spec 3255 896 3256
spec 3235 313 3257
spec 3203 59 3258
spec 3171 17 3259
* 591 903
s 3261
= 184 3262
imp 3263 89
all 3264
imp 3265 89
* 1 3262
+ 3267 17
= 949 3268
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
imp 3266 3273
imp 3274 89
= 592 549
imp 3276 89
all 3277
imp 3278 89
+ 593 1
= 3280 720
imp 3281 89
all 3282
imp 3283 89
* 593 949
s 3285
= 695 3286
imp 3287 89
all 3288
imp 3289 89
* 1 3286
+ 3291 127
= 956 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
imp 3290 3297
imp 3298 89
* 593 896
s 3300
= 7 3301
imp 3302 89
all 3303
imp 3304 89
* 1 3301
+ 3306 5
= 903 3307
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
imp 3305 3312
imp 3313 89
s 163
+ 3315 1
= 3316 951
imp 3317 89
all 3318
imp 3319 89
+ 957 163
= 956 3321
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
imp 3320 3326
imp 3327 89
imp 3314 3328
imp 3299 3329
imp 3284 3330
+ 2097 1
= 3332 896
imp 3333 89
all 3334
imp 3335 89
* 2097 956
s 3337
= 184 3338
imp 3339 89
all 3340
imp 3341 89
* 1 3338
+ 3343 17
= 3179 3344
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
imp 3342 3349
imp 3350 89
* 2097 903
s 3352
= 7 3353
imp 3354 89
all 3355
imp 3356 89
* 1 3353
+ 3358 5
= 949 3359
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
imp 3357 3364
imp 3365 89
= 2624 3174
imp 3367 89
all 3368
imp 3369 89
+ 3180 69
= 3179 3371
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
imp 3370 3376
imp 3377 89
imp 3366 3378
imp 3351 3379
imp 3336 3380
all 3381
= 695 903
imp 3383 89
all 3384
imp 3385 89
* 313 949
s 3387
= 7 3388
imp 3389 89
all 3390
imp 3391 89
* 1 3388
+ 3393 5
= 956 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 3392 3399
imp 3400 89
* 1072 3179
s 3402
= 2624 3403
imp 3404 89
all 3405
imp 3406 89
* 1 3403
+ 3408 69
= 3210 3409
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
imp 3407 3414
imp 3415 89
imp 3401 3416
imp 3219 3417
imp 3386 3418
all 3419
all 3420
spec 3421 127 2691
spec 3382 5 3422
spec 3331 1 3423
mp 3279 3424 2691
mp 3275 3425 2691
mp 3061 3426 2691
mp 3142 3260 3427
mp 3130 3428 2691
imp 298 3099
imp 1211 3430
all 3431
imp 3432 89
imp 207 3433
imp 3434 89
imp 446 3099
imp 1211 3436
all 3437
imp 3438 89
imp 1340 3439
imp 3440 89
imp 527 3109
imp 1211 3442
all 3443
imp 3444 89
imp 1760 3445
imp 3446 89
= 70 0
imp 3448 89
= 59 161
imp 3450 89
all 3451
imp 3452 89
imp 3453 3109
imp 1211 3454
all 3455
imp 3456 89
imp 3449 3457
imp 3458 89
imp 3115 3459
imp 3447 3460
= 7 896
imp 3462 89
all 3463
imp 3464 89
imp 446 3465
imp 1211 3466
all 3467
imp 3468 89
imp 1340 3469
imp 3470 89
imp 298 3465
imp 1211 3472
all 3473
imp 3474 89
imp 207 3475
imp 3476 89
imp 1836 3465
imp 1211 3478
all 3479
imp 3480 89
imp 100 3481
imp 3482 89
imp 3477 3483
imp 3471 3484
all 3485
spec 2424 394 2691
spec 3486 5 3487
spec 3461 1 3488
= 143 549
imp 3490 89
all 3491
imp 3492 89
+ 394 1
= 3494 720
imp 3495 89
all 3496
imp 3497 89
= 7 3286
imp 3499 89
all 3500
imp 3501 89
+ 3291 5
= 956 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
imp 3502 3508
imp 3509 89
imp 3510 3115
imp 3498 3511
spec 3512 5 2691
= 143 591
imp 3514 89
all 3515
imp 3516 89
= 3494 593
imp 3518 89
all 3519
imp 3520 89
= 3280 5
imp 3522 89
all 3523
imp 3524 89
= 3494 5
imp 3526 89
all 3527
imp 3528 89
imp 3525 3529
imp 3521 3530
+ 542 1
= 3532 17
imp 3533 89
all 3534
imp 3535 89
= 3532 5
imp 3537 89
all 3538
imp 3539 89
imp 123 3540
imp 3536 3541
all 3542
spec 140 127 2691
spec 3543 313 3544
spec 3531 542 3545
spec 117 127 2691
mp 3517 3546 3547
mp 3279 3548 2691
mp 3493 3513 3549
mp 3275 3550 2691
mp 3441 3489 3551
imp 3099 3115
imp 259 3553
spec 2428 394 2691
spec 3554 1 3555
imp 3040 89
imp 259 3557
imp 3099 89
imp 259 3559
imp 3560 89
imp 3314 3561
imp 3284 3562
= 184 896
imp 3564 89
all 3565
imp 3566 89
imp 3109 89
imp 259 3568
imp 3569 89
imp 3019 3570
imp 3567 3571
all 3572
spec 3573 127 2691
spec 3563 1 3574
mp 3279 3575 2691
mp 3061 3576 2691
mp 259 2691 2691
intro 3578
intro 3579
mp 3558 3577 3580
intro 3581
dne 3582
mp 259 3556 3583
mp 3040 2691 2691
intro 3585
intro 3586
mp 3558 3577 3587
intro 3588
dne 3589
mp 3040 3584 3590
mp 3435 3552 3591
subst 3115 59 17 3429 3592
mp 3105 2691 3593
intro 3594
gen 3595
mp 3063 3095 3596
intro 3597
dne 3598
mp 3046 2691 3599
intro 3600
gen 3601
mp 3004 3036 3602
intro 3603
dne 3604
intro 3605
intro 3606
gen 3607
intro 3608
gen 3609
mp 2783 2990 3610
spec 2763 17 3611
spec 2750 1 3612
spec 107 17 2691
mp 2729 3613 3614
mp 1068 3615 2691
intro 3616
intro 3617
intro 3618
intro 3619
gen 3620
gen 3621
gen 3622
gen 3623
gen 3624
gen 3625
gen 3626
mp 2660 2725 3627
intro 3628
imp 527 1811
all 3630
imp 1154 89
imp 3631 3632
imp 3632 3631
imp 3634 89
imp 3633 3635
imp 3636 89
imp 1867 3637
spec 2618 5 2691
spec 3638 1 3639
mp 1405 3640 2691
mp 2613 2691 2691
intro 3642
intro 3643
mp 2615 3641 3644
intro 3645
dne 3646
= 184 17
imp 3648 89
all 3649
imp 3650 89
spec 196 5 2691
= 25 17
imp 3653 89
all 3654
imp 3655 89
= 695 127
imp 3657 89
all 3658
imp 3659 89
= 695 5
imp 3661 89
all 3662
imp 3663 89
imp 136 3664
imp 3660 3665
= 592 17
imp 3667 89
all 3668
imp 3669 89
= 592 5
imp 3671 89
all 3672
imp 3673 89
imp 123 3674
imp 3670 3675
all 3676
spec 140 6 2691
spec 3677 5 3678
spec 3666 5 3679
mp 1972 2691 2691
intro 3681
intro 3682
mp 1974 2691 3683
intro 3684
dne 3685
spec 1971 5 3686
mp 1405 3687 2691
mp 944 3688 2691
mp 3651 3680 3689
spec 107 5 2691
mp 3656 3690 3691
mp 3651 3652 3692
intro 3693
mp 2611 3647 3694
intro 3695
intro 3696
gen 3697
gen 3698
mp 2623 3629 3699
intro 3700
= 51 5
spec 2963 5 2964
mp 1221 2691 2691
intro 3704
intro 3705
mp 1404 2691 3706
intro 3707
dne 3708
mp 1221 3703 3709
refl 5
law 3711
subst 1399 5 51 2691 3712
mp 3702 3710 3713
intro 3714
spec 1812 5 2691
spec 92 5 2691
mp 1427 3716 3717
mp 944 3718 2691
mp 1201 3715 3719
intro 3720
intro 3721
mp 2612 2691 3722
mp 1864 2691 2691
intro 3724
intro 3725
mp 1866 2691 3726
intro 3727
dne 3728
spec 1863 1 3729
mp 446 3730 2691
mp 1204 3731 2691
subst 446 1 17 3732 2691
mp 272 2691 3733
intro 3734
dne 3735
intro 3736
intro 3737
gen 3738
intro 3739
mp 2613 3723 3740
intro 3741
intro 3742
gen 3743
gen 3744
mp 2619 3701 3745
intro 3746
= 0 2591
* 5 127
= 246 3749
imp 3750 89
all 3751
imp 3752 89
spec 2950 2591 2951
spec 266 1 2691
spec 265 17 3755
* 5 896
s 3757
+ 3758 1
= 3759 2012
imp 3760 89
all 3761
imp 3762 89
+ 2017 3757
= 142 3764
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
imp 3763 3769
imp 3770 89
imp 355 3771
imp 2214 3772
all 3773
all 3774
imp 3775 2233
imp 3776 89
imp 3777 89
imp 2002 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 259
* 5 903
s 3788
+ 3789 1
= 3790 2012
imp 3791 89
all 3792
imp 3793 89
+ 2017 3788
= 142 3795
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
imp 3794 3800
imp 3801 89
imp 355 3802
imp 713 3803
all 3804
all 3805
imp 3806 2085
imp 3807 89
imp 3808 89
imp 2002 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 259
all 3818
spec 2561 127 2691
= 0 127
imp 3821 89
imp 2949 259
imp 112 3823
spec 225 0 2691
spec 3824 127 3825
spec 112 127 2691
mp 2787 3826 3827
refl 0
law 3829
subst 206 0 127 2691 3830
mp 1713 2691 3831
intro 3832
mp 3822 3828 3833
mp 389 3820 3834
spec 3819 5 3835
spec 3787 1 3836
mp 2576 3837 2691
mp 259 3756 3838
= 0 17
imp 3840 89
= 2 127
imp 3842 89
all 3843
imp 3844 89
spec 3824 17 3825
spec 112 17 2691
mp 3845 3846 3847
mp 1760 2691 2691
intro 3849
intro 3850
mp 2589 2691 3851
intro 3852
dne 3853
subst 206 0 17 2691 3830
mp 780 3854 3855
intro 3856
mp 3841 3848 3857
mp 523 3839 3858
mp 3753 3754 3859
= 1 3749
refl 2591
law 3862
subst 3861 2591 0 2691 3863
mp 3748 3860 3864
intro 3865
mp 2593 2691 3866
imp 3540 201
imp 713 3868
= 695 17
imp 3870 89
all 3871
imp 3872 89
imp 123 3664
imp 3873 3874
all 3875
spec 140 208 2691
spec 3876 142 3877
spec 3869 591 3878
imp 398 3040
imp 1211 3880
all 3881
imp 3882 89
imp 2584 3883
mp 3882 2691 2691
intro 3885
intro 3886
mp 3884 2691 3887
intro 3888
dne 3889
spec 3881 1 3890
mp 1211 3891 2691
imp 1126 527
imp 1795 3893
imp 3893 1795
imp 3895 89
imp 3894 3896
= 70 163
imp 3898 89
all 3899
imp 3900 89
= 70 127
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 3906 944
imp 3901 3907
imp 3907 3901
imp 3909 89
imp 3908 3910
imp 3911 89
imp 1405 3912
spec 1877 1 2691
spec 1876 5 3914
spec 3913 127 3915
mp 1211 3916 2691
mp 3894 2691 2691
intro 3918
intro 3919
mp 3897 3917 3920
intro 3921
dne 3922
mp 1795 3923 2691
mp 1126 3924 2691
mp 527 3892 3925
mp 760 3879 3926
spec 117 142 2691
mp 3521 3927 3928
mp 2597 2691 3929
intro 3930
= 3280 593
imp 3932 89
all 3933
imp 3934 89
= 3332 5
imp 3936 89
all 3937
imp 3938 89
imp 3939 201
imp 2101 3940
spec 3876 591 3877
spec 3941 591 3942
= 8 394
imp 3944 89
all 3945
imp 3946 89
spec 190 1 2691
spec 189 142 3948
= 142 0
imp 3950 89
spec 1347 1 2691
spec 1346 142 3952
imp 3775 2275
imp 3954 89
imp 3955 89
imp 2002 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 2338 3803
all 3965
all 3966
= 695 2343
imp 3968 89
all 3969
imp 3970 89
+ 2348 127
= 17 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
imp 3971 3977
imp 3978 89
imp 3979 89
imp 3967 3980
imp 3981 89
imp 3982 89
imp 2002 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
= 70 542
imp 3992 89
all 3993
imp 3994 89
imp 944 3995
imp 3991 3996
* 5 949
s 3998
+ 3999 1
= 4000 2012
imp 4001 89
all 4002
imp 4003 89
+ 2017 3998
= 142 4005
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
imp 4004 4010
imp 4011 89
imp 355 4012
imp 713 4013
all 4014
all 4015
imp 4016 2085
imp 4017 89
imp 4018 89
imp 2002 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
= 268 549
imp 4028 89
all 4029
imp 4030 89
imp 1154 4031
imp 4027 4032
all 4033
* 5 956
s 4035
+ 4036 1
= 4037 2012
imp 4038 89
all 4039
imp 4040 89
+ 2017 4035
= 142 4042
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
imp 4041 4047
imp 4048 89
imp 355 4049
imp 713 4050
all 4051
all 4052
imp 4053 2085
imp 4054 89
imp 4055 89
imp 2002 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
= 268 720
imp 4065 89
all 4066
imp 4067 89
imp 1154 4068
imp 4064 4069
all 4070
all 4071
imp 1211 4072
spec 2582 142 2691
spec 4073 1 4074
mp 1211 4075 2691
spec 4034 17 4076
spec 3997 5 4077
mp 3964 4078 2691
mp 298 4079 2691
mp 398 3953 4080
mp 3951 4081 2691
mp 3947 3949 4082
mp 2597 3943 4083
spec 107 591 2691
mp 3935 4084 4085
mp 2597 2691 4086
intro 4087
mp 1126 3931 4088
intro 4089
dne 4090
intro 4091
intro 4092
gen 4093
mp 2600 3867 4094
intro 4095
intro 4096
intro 4097
intro 4098
gen 4099
gen 4100
gen 4101
gen 4102
mp 2610 3747 4103
intro 4104
imp 2101 2517
all 4106
all 4107
imp 4108 2199
imp 4109 89
imp 4110 89
imp 2002 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 2577
all 4120
imp 2579 4121
all 4122
imp 2006 2487
all 4124
all 4125
imp 4126 2173
imp 4127 89
imp 4128 89
imp 2002 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 944 3905
imp 4137 4138
all 4139
ind 2579
= 70 51
imp 4142 89
all 4143
imp 4144 89
spec 1472 5 2691
imp 2006 2517
all 4147
all 4148
imp 4149 2173
imp 4150 89
imp 4151 89
imp 2002 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4160 1203
spec 2470 17 2691
spec 4161 1 4162
mp 4137 4163 2691
subst 1154 1 51 4164 2691
mp 4145 4146 4165
mp 1201 3715 4166
intro 4167
dne 4168
intro 4169
intro 4170
gen 4171
mp 4140 4141 4172
* 1 142
= 5 4174
imp 4175 89
imp 3786 4176
imp 4177 89
imp 4178 89
all 4179
s 549
= 184 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 3772
all 4186
all 4187
* 948 5
s 4189
= 695 4190
imp 4191 89
all 4192
imp 4193 89
* 1 4190
+ 4195 127
= 17 4196
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
imp 4194 4201
imp 4202 89
imp 4203 89
imp 4188 4204
imp 4205 89
imp 4206 89
imp 2002 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
* 1 394
= 5 4216
imp 4217 89
imp 3991 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4215 4223
imp 2101 3803
all 4225
all 4226
imp 4227 2199
imp 4228 89
imp 4229 89
imp 2002 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 2214 4013
all 4239
all 4240
imp 4241 2233
imp 4242 89
imp 4243 89
imp 2002 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
* 1 542
= 5 4253
imp 4254 89
imp 4252 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4238 4260
all 4261
spec 2542 127 2691
spec 4262 5 4263
spec 4224 1 4264
mp 4119 4265 2691
= 1620 394
imp 4267 89
all 4268
imp 4269 89
= 1620 5
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
* 5 394
= 1620 4276
imp 4277 89
all 4278
imp 4279 89
imp 4275 4270
imp 4280 4281
imp 4281 4280
imp 4283 89
imp 4282 4284
= 846 142
imp 4286 89
all 4287
imp 4288 89
= 1 142
imp 1204 4290
imp 398 4291
all 4292
imp 4293 89
imp 4289 4294
imp 4295 89
= 846 394
imp 4297 89
all 4298
imp 4299 89
= 1 394
imp 1204 4301
imp 1777 4302
all 4303
imp 4304 89
imp 4300 4305
imp 4306 89
= 1588 69
imp 4308 89
all 4309
imp 4310 89
= 1588 17
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
= 1588 5
imp 4317 89
all 4318
imp 4319 89
imp 4316 4320
imp 4311 4321
imp 4321 4311
imp 4323 89
imp 4322 4324
imp 4325 89
imp 4307 4326
= 846 542
imp 4328 89
all 4329
imp 4330 89
= 59 549
imp 4332 89
all 4333
imp 4334 89
= 1 542
imp 1204 4336
imp 4335 4337
all 4338
imp 4339 89
imp 4331 4340
imp 4341 89
* 542 1
= 4343 69
imp 4344 89
all 4345
imp 4346 89
= 4343 17
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
= 4343 5
imp 4353 89
all 4354
imp 4355 89
imp 4352 4356
imp 4347 4357
imp 4357 4347
imp 4359 89
imp 4358 4360
imp 4361 89
imp 4342 4362
all 4363
spec 1877 127 2691
spec 4364 1 4365
spec 4327 142 4366
mp 4296 4367 2691
mp 4282 2691 2691
intro 4369
intro 4370
mp 4285 4368 4371
intro 4372
dne 4373
subst 4320 5 4174 2691 2691
mp 4280 4374 4375
mp 4275 4376 2691
mp 4270 2691 4377
intro 4378
= 1588 542
imp 4380 89
all 4381
imp 4382 89
imp 4320 4383
imp 3991 4384
spec 4385 1 2691
mp 3786 4386 2691
mp 4274 4387 2691
mp 4270 2691 4388
intro 4389
mp 4275 4379 4390
intro 4391
dne 4392
intro 4393
mp 4175 2691 2691
intro 4395
intro 4396
mp 4177 2691 4397
intro 4398
dne 4399
mp 4175 4394 4400
intro 4401
mp 3786 2691 2691
intro 4403
intro 4404
mp 4177 2691 4405
intro 4406
dne 4407
mp 3786 4402 4408
intro 4409
mp 4178 4410 2691
mp 4270 2691 4411
intro 4412
gen 4413
mp 4180 4266 4414
intro 4415
dne 4416
intro 4417
intro 4418
gen 4419
intro 4420
gen 4421
mp 4123 4173 4422
intro 4423
gen 4424
gen 4425
mp 2583 4105 4426
intro 4427
imp 2501 259
all 4429
imp 2559 4430
all 4431
imp 2468 259
all 4433
ind 2559
imp 4137 1203
spec 2470 5 2691
spec 4436 1 4437
mp 2468 4438 2691
subst 1205 1 51 4439 2936
spec 107 51 2691
subst 259 51 1 4440 4441
intro 4442
gen 4443
mp 4434 4435 4444
imp 4185 2517
all 4446
all 4447
imp 4448 4204
imp 4449 89
imp 4450 89
imp 2002 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 2338 3772
all 4460
all 4461
imp 4462 3980
imp 4463 89
imp 4464 89
imp 2002 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 4176
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4459 4478
imp 2101 3772
all 4480
all 4481
imp 4482 2199
imp 4483 89
imp 4484 89
imp 2002 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 2214 3803
all 4494
all 4495
imp 4496 2233
imp 4497 89
imp 4498 89
imp 2002 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 4218
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4493 4512
all 4513
spec 2542 17 2691
spec 4514 5 4515
spec 4479 1 4516
mp 2501 4517 2691
mp 2533 2691 2691
intro 4519
intro 4520
mp 2535 2691 4521
intro 4522
dne 4523
subst 1399 5 2532 4524 3712
spec 265 127 3755
imp 4473 259
spec 4527 1 2691
mp 2531 2691 2691
intro 4529
intro 4530
mp 2535 2691 4531
intro 4532
dne 4533
mp 2531 4528 4534
mp 259 4526 4535
mp 389 4536 2691
subst 259 2532 5 4525 4537
mp 255 2691 4538
intro 4539
gen 4540
mp 2538 4518 4541
intro 4542
dne 4543
intro 4544
gen 4545
intro 4546
gen 4547
mp 4432 4445 4548
intro 4549
gen 4550
mp 2562 4428 4551
intro 4552
= 17 4174
imp 4554 89
imp 4473 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 3567 3803
all 4561
all 4562
* 4181 5
s 4564
= 695 4565
imp 4566 89
all 4567
imp 4568 89
* 1 4565
+ 4570 127
= 17 4571
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
imp 4569 4576
imp 4577 89
imp 4578 89
imp 4563 4579
imp 4580 89
imp 4581 89
imp 2002 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
= 127 4216
imp 4591 89
imp 4590 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
* 593 17
s 4598
= 7 4599
imp 4600 89
all 4601
imp 4602 89
* 1 4599
+ 4604 5
= 127 4605
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
imp 4603 4610
imp 4611 89
imp 4612 89
all 4613
= 394 348
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
imp 337 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
all 4624
spec 365 5 2691
spec 4625 1 4626
spec 363 127 4627
= 184 903
imp 4629 89
all 4630
imp 4631 89
imp 4632 4013
all 4633
all 4634
s 720
* 4636 5
s 4637
= 695 4638
imp 4639 89
all 4640
imp 4641 89
* 1 4638
+ 4643 127
= 17 4644
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 4642 4649
imp 4650 89
imp 4651 89
imp 4635 4652
imp 4653 89
imp 4654 89
imp 2002 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
= 142 4253
imp 4664 89
imp 4663 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
spec 4668 1 2691
= 142 1995
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 1993 4676
imp 4677 89
= 542 348
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 337 4683
imp 4684 89
= 542 3764
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
imp 3763 4690
imp 4691 89
imp 4685 4692
imp 2338 4693
all 4694
all 4695
= 184 2343
imp 4697 89
all 4698
imp 4699 89
+ 2348 17
= 142 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 4700 4706
imp 4707 89
imp 4708 89
imp 4696 4709
imp 4710 89
imp 4711 89
imp 4678 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
spec 4588 17 2691
* 51 17
s 4719
= 846 4720
imp 4721 89
all 4722
imp 4723 89
* 1 4720
+ 4725 51
= 127 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 4724 4731
imp 4732 89
* 2010 142
s 4734
= 2504 4735
imp 4736 89
all 4737
imp 4738 89
* 1 4735
+ 4740 2502
= 394 4741
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
imp 4739 4746
imp 4747 89
imp 2071 4748
imp 2214 4749
all 4750
all 4751
imp 4752 4613
imp 4753 89
imp 4754 89
imp 4733 4755
imp 4756 89
spec 4715 5 2691
mp 4733 2691 2691
= 695 4636
imp 4760 89
all 4761
imp 4762 89
= 7 414
imp 4764 89
all 4765
imp 4766 89
* 1 414
+ 4768 5
= 542 4769
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
imp 4767 4774
imp 4775 89
* 1072 394
s 4777
= 3759 4778
imp 4779 89
all 4780
imp 4781 89
* 1 4778
+ 4783 3757
= 542 4784
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
imp 4782 4789
imp 4790 89
imp 4776 4791
imp 4763 4792
s 896
= 184 4794
imp 4795 89
all 4796
imp 4797 89
* 2010 542
s 4799
= 3790 4800
imp 4801 89
all 4802
imp 4803 89
* 1 4800
+ 4805 3788
= 549 4806
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
imp 4804 4811
imp 4812 89
imp 558 4813
imp 4798 4814
all 4815
spec 4816 5 2691
spec 4793 1 4817
+ 549 1
= 4819 4181
imp 4820 89
all 4821
imp 4822 89
= 695 720
imp 4824 89
all 4825
imp 4826 89
+ 720 1
= 4828 5
imp 4829 89
all 4830
imp 4831 89
imp 4832 3664
imp 4827 4833
spec 3677 542 3678
spec 4834 2097 4835
mp 2214 4836 2691
spec 117 542 2691
mp 4823 4837 4838
mp 4185 4818 4839
mp 2071 4840 2691
intro 4841
intro 4842
gen 4843
gen 4844
mp 4752 2691 4845
mp 4612 4846 2691
intro 4847
mp 4754 4759 4848
intro 4849
mp 4757 4758 4850
intro 4851
mp 4717 4718 4852
intro 4853
mp 4590 2691 4854
* 948 17
s 4856
= 2441 4857
imp 4858 89
all 4859
imp 4860 89
* 1 4857
+ 4862 2439
= 127 4863
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
imp 4861 4868
imp 4869 89
= 592 4857
imp 4871 89
all 4872
imp 4873 89
+ 4862 142
= 127 4875
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
imp 4874 4880
imp 4881 89
* 3172 127
s 4883
= 3280 4884
imp 4885 89
all 4886
imp 4887 89
* 1 4884
+ 4889 394
= 142 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
imp 4888 4895
imp 4896 89
= 7 4884
imp 4898 89
all 4899
imp 4900 89
+ 4889 5
= 142 4902
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 4901 4907
imp 4908 89
= 142 1
imp 4909 4910
imp 4897 4911
s 4181
* 4913 142
s 4914
= 184 4915
imp 4916 89
all 4917
imp 4918 89
* 1 4915
+ 4920 17
= 394 4921
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
imp 4919 4926
imp 4927 89
= 7 4915
imp 4929 89
all 4930
imp 4931 89
+ 4920 5
= 394 4933
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
imp 4932 4938
imp 4939 89
imp 4940 119
imp 4928 4941
all 4942
= 184 414
imp 4944 89
all 4945
imp 4946 89
+ 4768 17
= 542 4948
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
imp 4947 4953
imp 4954 89
imp 4776 119
imp 4955 4956
all 4957
all 4958
= 549 492
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 490 4964
imp 4965 89
= 549 647
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
imp 646 4971
imp 4972 89
imp 4973 119
imp 4966 4974
all 4975
all 4976
all 4977
spec 660 17 2691
spec 4978 5 4979
spec 4959 591 4980
spec 4943 127 4981
spec 4912 4216 4982
mp 4882 4983 2691
= 3332 2097
imp 4985 89
all 4986
imp 4987 89
* 2097 127
s 4989
= 7 4990
imp 4991 89
all 4992
imp 4993 89
* 1 4990
+ 4995 5
= 142 4996
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
imp 4994 5001
imp 5002 89
= 2474 4884
imp 5004 89
all 5005
imp 5006 89
+ 4889 2472
= 142 5008
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 5007 5013
imp 5014 89
imp 5003 5015
imp 4988 5016
imp 4185 4749
all 5018
spec 5019 142 2691
spec 5017 1 5020
mp 3935 5021 4085
mp 4612 5022 2691
mp 4870 4984 5023
mp 4591 4855 5024
intro 5025
mp 4594 4671 5026
intro 5027
mp 4670 2691 5028
intro 5029
gen 5030
mp 4614 4628 5031
intro 5032
dne 5033
intro 5034
mp 2198 2691 2691
intro 5036
intro 5037
mp 2491 2691 5038
intro 5039
dne 5040
mp 2198 5035 5041
intro 5042
mp 2490 2691 2691
intro 5044
intro 5045
mp 2491 2691 5046
intro 5047
dne 5048
mp 2490 5043 5049
intro 5050
mp 2492 2691 2691
intro 5052
intro 5053
mp 2494 2691 5054
intro 5055
dne 5056
mp 2492 5051 5057
intro 5058
mp 2002 2691 2691
intro 5060
intro 5061
mp 2494 2691 5062
intro 5063
dne 5064
mp 2002 5059 5065
intro 5066
mp 2495 5067 2691
mp 4597 2691 5068
intro 5069
gen 5070
mp 2497 2691 5071
intro 5072
dne 5073
mp 4560 2691 5074
intro 5075
gen 5076
mp 2500 2691 5077
intro 5078
dne 5079
intro 5080
gen 5081
gen 5082
gen 5083
mp 2543 4553 5084
intro 5085
= 17 51
= 592 4720
imp 5088 89
all 5089
imp 5090 89
+ 4725 142
= 127 5092
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
imp 5091 5097
imp 5098 89
= 7 4720
imp 5100 89
all 5101
imp 5102 89
+ 4725 5
= 127 5104
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 5103 5109
imp 5110 89
= 127 1
imp 5111 5112
imp 5099 5113
* 51 127
s 5115
= 184 5116
imp 5117 89
all 5118
imp 5119 89
* 1 5116
+ 5121 17
= 142 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
imp 5120 5127
imp 5128 89
= 7 5116
imp 5130 89
all 5131
imp 5132 89
+ 5121 5
= 142 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5133 5139
imp 5140 89
imp 5141 119
imp 5129 5142
all 5143
= 542 492
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
imp 490 5149
imp 5150 89
= 542 647
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
imp 646 5156
imp 5157 89
imp 5158 119
imp 5151 5159
all 5160
all 5161
all 5162
spec 660 5 2691
spec 5163 1 5164
spec 658 0 5165
spec 5144 17 5166
spec 5114 51 5167
mp 2172 5168 2691
mp 2002 5169 2691
intro 5170
mp 2172 2691 2691
intro 5172
intro 5173
mp 2458 2691 5174
intro 5175
dne 5176
mp 2172 5171 5177
intro 5178
mp 2457 2691 2691
intro 5180
intro 5181
mp 2458 2691 5182
intro 5183
dne 5184
mp 2457 5179 5185
intro 5186
mp 2459 2691 2691
intro 5188
intro 5189
mp 2461 2691 5190
intro 5191
dne 5192
mp 2459 5187 5193
intro 5194
mp 2461 2691 5062
intro 5196
dne 5197
mp 2002 5195 5198
intro 5199
mp 2462 5200 2691
mp 5087 2691 5201
intro 5202
gen 5203
mp 2464 2691 5204
intro 5205
dne 5206
mp 1201 2691 5207
intro 5208
gen 5209
mp 2467 2691 5210
intro 5211
dne 5212
intro 5213
gen 5214
gen 5215
mp 2471 5086 5216
intro 5217
imp 453 2409
imp 259 5219
spec 2428 5 2691
spec 5220 1 5221
spec 3824 1 3825
spec 112 1 2691
mp 112 5223 5224
subst 206 0 1 2691 3830
mp 206 2691 5226
intro 5227
mp 2949 5225 5228
mp 259 5222 5229
imp 302 453
spec 589 5 2691
spec 5231 1 5232
mp 215 5233 2691
mp 409 5230 5234
mp 1975 2691 5235
intro 5236
dne 5237
intro 5238
intro 5239
gen 5240
gen 5241
mp 2438 5218 5242
intro 5243
mp 207 2691 2691
intro 5245
intro 5246
mp 2408 2691 5247
intro 5248
dne 5249
mp 207 2691 5250
imp 3529 201
imp 541 5252
spec 3876 127 3877
spec 5253 17 5254
imp 446 760
imp 1211 5256
all 5257
imp 5258 89
imp 1340 5259
mp 5258 2691 2691
intro 5261
intro 5262
mp 5260 2691 5263
intro 5264
dne 5265
spec 5257 1 5266
mp 1211 5267 2691
mp 298 5268 2691
mp 786 5255 5269
mp 147 5270 2691
intro 5271
intro 5272
gen 5273
mp 1972 5251 5274
intro 5275
intro 5276
intro 5277
gen 5278
gen 5279
gen 5280
mp 2434 5244 5281
intro 5282
spec 2950 1 2951
mp 259 5284 2691
subst 1205 1 0 2691 2936
mp 2948 5285 5286
intro 5287
mp 207 2691 5288
= 7 183
imp 5290 89
all 5291
imp 5292 89
imp 3664 201
imp 616 5294
spec 3876 6 3877
spec 5295 17 5296
spec 189 5 3948
spec 1346 5 3952
mp 298 5299 2691
= 0 5
spec 2950 5 2951
mp 255 5302 2691
subst 1399 5 0 2691 3712
mp 5301 5303 5304
intro 5305
mp 1340 5300 5306
mp 219 5298 5307
mp 5293 5297 5308
mp 2064 5309 2691
intro 5310
intro 5311
gen 5312
mp 1972 5289 5313
intro 5314
intro 5315
intro 5316
gen 5317
gen 5318
mp 2429 5283 5319
intro 5320
= 0 59
spec 2950 59 2951
= 246 163
imp 5324 89
all 5325
imp 5326 89
imp 259 5327
imp 523 5328
spec 266 5 2691
spec 5329 1 5330
imp 5301 89
= 2 17
imp 5333 89
all 5334
imp 5335 89
spec 3824 5 3825
spec 112 5 2691
mp 5336 5337 5338
mp 1340 2691 2691
intro 5340
intro 5341
mp 2402 2691 5342
intro 5343
dne 5344
subst 206 0 5 2691 3830
mp 781 5345 5346
intro 5347
mp 5332 5339 5348
mp 255 5331 5349
mp 206 5250 5226
intro 5351
mp 2949 5225 5352
mp 259 5350 5353
mp 263 5323 5354
= 1 69
refl 59
law 5357
subst 5356 59 0 2691 5358
mp 5322 5355 5359
intro 5360
mp 100 2691 5361
imp 1170 298
imp 1836 5363
imp 5363 1836
imp 5365 89
imp 5364 5366
= 70 761
imp 5368 89
all 5369
imp 5370 89
= 70 142
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 5376 944
imp 5371 5377
imp 5377 5371
imp 5379 89
imp 5378 5380
imp 5381 89
imp 1405 5382
spec 1876 17 3914
spec 5383 5 5384
mp 1211 5385 2691
mp 5364 2691 2691
intro 5387
intro 5388
mp 5367 5386 5389
intro 5390
dne 5391
mp 1836 5392 2691
mp 1170 5393 2691
mp 298 5268 5394
mp 786 2691 5395
intro 5396
mp 2587 2691 2691
intro 5398
intro 5399
mp 2589 2691 5400
intro 5401
dne 5402
spec 2586 1 5403
mp 1211 5404 2691
mp 446 5405 2691
mp 786 2691 5406
intro 5407
mp 1170 5397 5408
intro 5409
dne 5410
intro 5411
intro 5412
gen 5413
mp 2417 5362 5414
intro 5415
intro 5416
intro 5417
gen 5418
gen 5419
gen 5420
mp 2425 5321 5421
intro 5422
spec 1343 1 2691
spec 1342 5 5424
mp 298 5425 2691
mp 1340 5426 5345
mp 207 2691 5427
imp 1154 944
imp 3905 5429
spec 1158 1 2691
spec 1157 5 5431
spec 5430 17 5432
mp 298 5433 2691
mp 3905 5434 2691
mp 446 5405 5435
intro 5436
intro 5437
gen 5438
mp 2406 5428 5439
intro 5440
intro 5441
intro 5442
gen 5443
gen 5444
gen 5445
mp 2414 5423 5446
intro 5447
mp 1974 2691 5247
intro 5449
dne 5450
intro 5451
gen 5452
gen 5453
mp 2397 5448 5454
intro 5455
intro 3686
mp 2388 2691 5457
imp 136 1212
imp 5459 89
imp 5460 89
all 5461
spec 2386 5 2691
spec 196 1 2691
imp 665 201
imp 1097 5465
spec 3876 17 3877
spec 5466 1 5467
spec 2399 1 2691
mp 1211 5469 2691
spec 102 1 2691
subst 944 0 5 5304 5471
mp 298 5470 5472
mp 453 5468 5473
mp 136 5474 2691
mp 195 5464 5475
intro 5476
mp 1211 2691 2691
intro 5478
intro 5479
mp 5459 2691 5480
intro 5481
dne 5482
mp 1211 5477 5483
intro 5484
mp 136 2691 2691
intro 5486
intro 5487
mp 5459 2691 5488
intro 5489
dne 5490
mp 136 5485 5491
intro 5492
mp 5460 5493 2691
mp 89 2691 5494
intro 5495
gen 5496
mp 5462 5463 5497
intro 5498
dne 5499
intro 5500
mp 207 2691 5501
mp 1972 5502 2691
intro 5503
intro 5504
mp 2389 5458 5505
intro 5506
gen 5507
gen 5508
mp 2394 5456 5509
intro 5510
spec 2141 1 2691
imp 5462 89
+ 17 51
= 59 5514
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 1211 5519
imp 5520 89
imp 5521 89
all 5522
+ 1 51
= 5524 51
imp 5525 89
spec 2159 5524 2691
imp 2244 259
spec 2257 5 2691
spec 5528 1 5529
mp 2096 5530 2691
mp 259 5284 5531
mp 2948 5532 5286
intro 5533
+ 0 51
= 5524 5535
= 8 2
imp 5537 781
spec 40 1 2691
spec 39 0 5539
spec 5538 51 5540
+ 5 51
= 5542 1
= 1 5535
spec 3 51 2691
refl 5535
law 5546
subst 5544 5535 51 5545 5547
subst 5543 51 5535 5548 2691
mp 5536 5541 5549
mp 206 5534 5550
intro 5551
mp 5526 5527 5552
imp 665 1212
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
spec 5556 1 2691
imp 294 89
spec 221 1 2691
spec 220 17 5561
spec 1475 1 2691
mp 1211 5563 2691
= 70 150
imp 5565 89
all 5566
imp 5567 89
imp 5568 944
imp 3905 5569
spec 1567 1 2691
spec 1566 5 5571
spec 5570 51 5572
imp 2341 3980
imp 5574 89
imp 5575 89
imp 2002 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 944
spec 2380 1 2691
spec 2379 17 5586
= 246 845
imp 5588 89
all 5589
imp 5590 89
imp 1120 259
imp 5591 5592
imp 123 259
imp 255 5594
all 5595
spec 140 51 2691
spec 5596 845 5597
spec 5593 1 5598
spec 117 51 2691
mp 5591 5599 5600
mp 1120 5601 2971
mp 259 5587 5602
mp 294 5603 2691
spec 5585 5 5604
mp 2286 5605 2691
mp 298 5573 5606
mp 5518 5607 2691
mp 1471 5564 5608
intro 5609
mp 5560 5562 5610
mp 136 2691 5611
mp 1211 5612 2691
intro 5613
mp 5460 5559 5614
intro 5615
intro 5616
mp 5518 2691 2691
intro 5618
intro 5619
mp 5520 2691 5620
intro 5621
dne 5622
mp 5518 5617 5623
intro 5624
mp 5520 2691 5480
intro 5626
dne 5627
mp 1211 5625 5628
intro 5629
mp 5521 5630 2691
mp 5558 2691 5631
intro 5632
gen 5633
mp 5523 5553 5634
intro 5635
dne 5636
mp 5513 2691 5637
intro 5638
gen 5639
mp 2140 5512 5640
intro 5641
dne 5642
gen 5643
mp 2387 5511 5644
intro 5645
imp 5584 89
all 5647
spec 2141 17 2691
= 1620 17
imp 5650 89
all 5651
imp 5652 89
imp 944 4320
imp 4315 5654
imp 944 4356
imp 4351 5656
all 5657
spec 1158 127 2691
spec 5658 1 5659
spec 5655 5 5660
= 246 394
imp 5662 89
all 5663
imp 5664 89
imp 3567 2026
all 5666
all 5667
imp 5668 4579
imp 5669 89
imp 5670 89
imp 2002 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 5679 4320
imp 5665 5680
spec 2261 127 2691
spec 5681 1 5682
mp 389 5683 2691
mp 5584 5684 2691
mp 4274 5661 5685
= 592 4565
imp 5687 89
all 5688
imp 5689 89
+ 4570 142
= 17 5691
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 5690 5696
imp 5697 89
imp 5698 89
imp 5668 5699
imp 5700 89
imp 5701 89
imp 2002 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5710 5585
imp 4632 2026
all 5712
all 5713
= 592 4638
imp 5715 89
all 5716
imp 5717 89
+ 4643 142
= 17 5719
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
imp 5718 5724
imp 5725 89
imp 5726 89
imp 5714 5727
imp 5728 89
imp 5729 89
imp 2002 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5679 944
imp 5738 5739
all 5740
= 184 949
imp 5742 89
all 5743
imp 5744 89
imp 5745 2026
all 5746
all 5747
* 4794 5
s 5749
= 592 5750
imp 5751 89
all 5752
imp 5753 89
* 1 5750
+ 5755 142
= 17 5756
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
imp 5754 5761
imp 5762 89
imp 5763 89
imp 5748 5764
imp 5765 89
imp 5766 89
imp 2002 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5775 2369
all 5776
all 5777
imp 3529 5778
spec 2374 127 2691
spec 5779 17 5780
mp 147 5781 2691
spec 5741 1 5782
spec 5711 5 5783
mp 5584 5784 2691
mp 2286 5785 2691
mp 298 5686 5786
mp 5653 2691 5787
intro 5788
gen 5789
mp 5648 5649 5790
intro 5791
dne 5792
intro 5793
gen 5794
intro 5795
intro 5796
gen 5797
gen 5798
mp 2381 5646 5799
intro 5800
+ 896 394
= 184 5802
imp 5803 89
all 5804
imp 5805 89
imp 5806 2026
all 5807
all 5808
+ 549 127
s 5810
* 5811 5
s 5812
= 592 5813
imp 5814 89
all 5815
imp 5816 89
* 1 5813
+ 5818 142
= 17 5819
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
imp 5817 5824
imp 5825 89
imp 5826 89
imp 5809 5827
imp 5828 89
imp 5829 89
imp 2002 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
+ 903 542
= 184 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 2026
all 5844
all 5845
+ 720 142
s 5847
* 5848 5
s 5849
= 695 5850
imp 5851 89
all 5852
imp 5853 89
* 1 5850
+ 5855 127
= 17 5856
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 5854 5861
imp 5862 89
imp 5863 89
imp 5846 5864
imp 5865 89
imp 5866 89
imp 2002 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
imp 5875 4274
+ 949 542
= 184 5877
imp 5878 89
all 5879
imp 5880 89
imp 5881 2026
all 5882
all 5883
+ 896 142
s 5885
* 5886 5
s 5887
= 695 5888
imp 5889 89
all 5890
imp 5891 89
* 1 5888
+ 5893 127
= 17 5894
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
imp 5892 5899
imp 5900 89
imp 5901 89
imp 5884 5902
imp 5903 89
imp 5904 89
imp 2002 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 5913 4320
all 5914
= 3280 4565
imp 5916 89
all 5917
imp 5918 89
+ 4570 394
= 17 5920
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
imp 5919 5925
imp 5926 89
imp 5927 89
imp 5668 5928
imp 5929 89
imp 5930 89
imp 2002 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 5714 4652
imp 5940 89
imp 5941 89
imp 2002 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
+ 956 542
= 184 5951
imp 5952 89
all 5953
imp 5954 89
imp 5955 2026
all 5956
all 5957
+ 903 142
s 5959
* 5960 5
s 5961
= 695 5962
imp 5963 89
all 5964
imp 5965 89
* 1 5962
+ 5967 127
= 17 5968
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
imp 5966 5973
imp 5974 89
imp 5975 89
imp 5958 5976
imp 5977 89
imp 5978 89
imp 2002 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 5987 1154
all 5988
all 5989
imp 5950 5990
spec 2333 142 2691
spec 5991 17 5992
mp 5939 5993 2691
spec 5915 1 5994
spec 5876 5 5995
imp 541 2026
all 5997
all 5998
* 313 5
s 6000
= 3280 6001
imp 6002 89
all 6003
imp 6004 89
* 1 6001
+ 6006 394
= 17 6007
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
imp 6005 6012
imp 6013 89
imp 6014 89
imp 5999 6015
imp 6016 89
imp 6017 89
imp 2002 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
= 1 505
refl 143
law 6028
subst 6027 143 127 2691 6029
subst 6026 127 143 6030 2691
mp 5838 5996 6031
mp 272 2691 6032
intro 6033
gen 6034
mp 146 2691 6035
intro 6036
dne 6037
intro 6038
intro 6039
gen 6040
gen 6041
intro 6042
gen 6043
gen 6044
mp 2375 5801 6045
intro 6046
+ 720 2097
= 184 6048
imp 6049 89
all 6050
imp 6051 89
imp 6052 2026
all 6053
all 6054
+ 542 591
s 6056
* 6057 5
s 6058
= 695 6059
imp 6060 89
all 6061
imp 6062 89
* 1 6059
+ 6064 127
= 17 6065
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
imp 6063 6070
imp 6071 89
imp 6072 89
imp 6055 6073
imp 6074 89
imp 6075 89
imp 2002 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
imp 6084 1154
all 6085
imp 2330 6086
all 6087
+ 549 0
= 184 6089
imp 6090 89
all 6091
imp 6092 89
imp 6093 2026
all 6094
all 6095
+ 394 0
s 6097
* 6098 5
s 6099
= 695 6100
imp 6101 89
all 6102
imp 6103 89
* 1 6100
+ 6105 127
= 17 6106
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
imp 6104 6111
imp 6112 89
imp 6113 89
imp 6096 6114
imp 6115 89
imp 6116 89
imp 2002 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6125 944
all 6126
ind 2330
imp 768 1154
spec 1809 5 2691
spec 6129 1 6130
= 3280 2343
imp 6132 89
all 6133
imp 6134 89
+ 2348 394
= 17 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 6135 6141
imp 6142 89
imp 6143 89
imp 2341 6144
imp 6145 89
imp 6146 89
imp 2002 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 5584 768
imp 6155 6156
imp 5679 119
imp 5710 6158
all 6159
spec 2290 17 2691
spec 6160 5 6161
spec 6157 1 6162
mp 2286 6163 2691
= 592 6001
imp 6165 89
all 6166
imp 6167 89
+ 6006 142
= 17 6169
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
imp 6168 6174
imp 6175 89
imp 6176 89
imp 5999 6177
imp 6178 89
imp 6179 89
imp 2002 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
+ 17 0
add0 17
law 6190
subst 6188 6189 17 6191 2691
mp 2244 6164 6192
mp 119 6131 6193
intro 6194
gen 6195
mp 6127 6128 6196
+ 896 549
= 184 6198
imp 6199 89
all 6200
imp 6201 89
imp 6202 2026
all 6203
all 6204
+ 549 394
s 6206
* 6207 5
s 6208
= 695 6209
imp 6210 89
all 6211
imp 6212 89
* 1 6209
+ 6214 127
= 17 6215
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
imp 6213 6220
imp 6221 89
imp 6222 89
imp 6205 6223
imp 6224 89
imp 6225 89
imp 2002 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
s 148
* 6235 1
= 5 6236
imp 6237 89
imp 6234 6238
imp 6239 89
imp 6240 89
all 6241
s 2292
= 184 6243
imp 6244 89
all 6245
imp 6246 89
imp 6247 2026
all 6248
all 6249
s 2301
* 6251 5
s 6252
= 695 6253
imp 6254 89
all 6255
imp 6256 89
* 1 6253
+ 6258 127
= 17 6259
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
imp 6257 6264
imp 6265 89
imp 6266 89
imp 6250 6267
imp 6268 89
imp 6269 89
imp 2002 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
s 6198
= 184 6279
imp 6280 89
all 6281
imp 6282 89
imp 6283 2026
all 6284
all 6285
s 6207
* 6287 5
s 6288
= 695 6289
imp 6290 89
all 6291
imp 6292 89
* 1 6289
+ 6294 127
= 17 6295
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 6293 6300
imp 6301 89
imp 6302 89
imp 6286 6303
imp 6304 89
imp 6305 89
imp 2002 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
+ 903 720
= 184 6315
imp 6316 89
all 6317
imp 6318 89
imp 6319 2026
all 6320
all 6321
* 6243 5
s 6323
= 695 6324
imp 6325 89
all 6326
imp 6327 89
* 1 6324
+ 6329 127
= 17 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 6328 6335
imp 6336 89
imp 6337 89
imp 6322 6338
imp 6339 89
imp 6340 89
imp 2002 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
+ 394 127
s 6350
* 6351 1
= 5 6352
imp 6353 89
imp 6349 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 6314 6359
spec 2254 150 2691
spec 6360 1 6361
+ 127 6
s 150
+ 142 183
= 6365 1
+ 5 127
+ 51 6367
= 1 6235
= 6235 1
+ 6367 51
+ 17 142
+ 6372 51
= 6373 1
+ 51 127
+ 5 6375
+ 17 246
+ 51 25
= 6377 6378
+ 127 8
+ 5 128
= 6380 6381
all 6382
spec 34 5 2691
spec 6383 51 6384
spec 6379 127 6385
+ 127 51
+ 5 6387
+ 142 51
+ 17 6389
= 6390 25
+ 1 142
= 143 6392
spec 15 127 2691
spec 6393 51 6394
refl 6388
law 6396
subst 6391 6387 6375 6395 6397
+ 6372 1
+ 17 143
= 6399 6400
= 174 6380
all 6402
spec 23 5 2691
spec 6403 127 6404
spec 6401 51 6405
subst 6374 6388 6376 6398 6406
subst 6374 6376 6368 6386 6407
s 6367
= 1 6373
+ 6367 0
s 6411
+ 6372 0
s 6413
= 6414 208
add0 6367
law 6416
refl 6412
law 6418
subst 6415 6411 6367 6417 6419
addS 6367 0
law 6421
subst 6374 6412 6409 6420 6422
refl 6371
law 6424
subst 6410 6371 6409 6423 6425
= 6235 208
spec 6393 5 6394
refl 6364
law 6429
subst 6427 150 6367 6428 6430
subst 6370 6409 6371 6426 6431
subst 6370 6371 6368 6408 6432
subst 6369 6364 6368 6433 6430
+ 51 5
+ 127 6435
+ 51 17
+ 142 6437
= 6438 1
+ 51 150
+ 51 148
= 6441 246
refl 6440
law 6443
subst 6442 150 6367 6428 6444
+ 142 246
+ 51 143
= 6446 6447
+ 394 8
+ 5 3494
= 6449 6450
all 6451
spec 34 127 2691
spec 6452 51 6453
spec 6448 5 6454
subst 6439 6440 6368 6445 6455
= 6365 143
= 183 1
= 25 42
spec 15 5 2691
spec 6459 51 6460
= 1 5514
= 5514 1
+ 5 0
s 6464
s 6189
= 6466 208
add0 5
law 6468
refl 6465
law 6470
subst 6467 6464 5 6469 6471
addS 5 0
law 6473
subst 6463 6465 6 6472 6474
refl 5542
law 6476
subst 6462 5542 6 6475 6477
subst 6458 5542 6435 6461 6478
refl 6363
law 6480
subst 6457 6 6435 6479 6481
subst 6366 6436 6368 6456 6482
subst 6366 6368 6364 6434 6483
subst 6188 6363 6364 6484 2691
mp 6278 6362 6485
subst 1399 5 6236 2691 3712
* 1 6235
* 5 6351
= 6489 1
+ 2591 4174
+ 1 6491
* 6351 5
= 1 6493
= 6493 1
+ 51 6372
* 6496 1
+ 127 394
+ 51 6498
* 6499 5
= 6500 1
* 6372 1
+ 55 6502
* 6498 5
+ 1988 6504
= 6505 1
+ 1 6502
+ 5 6504
= 6508 8
= 6504 1
+ 70 1620
+ 163 1586
= 6512 1
+ 2591 1620
+ 3749 1586
+ 3749 1
= 6515 6516
= 1588 4216
spec 66 142 2691
spec 6518 1 6519
refl 6514
law 6521
subst 6517 1620 4174 6520 6522
+ 1 1586
= 6512 6524
= 268 2532
spec 66 17 2691
spec 6526 1 6527
refl 6511
law 6529
subst 6525 70 2591 6528 6530
subst 6513 6514 6491 6523 6531
* 6498 1
+ 268 1588
= 6533 6534
+ 142 5
* 6536 1
+ 1620 59
= 6537 6538
all 6539
spec 80 17 2691
spec 6540 142 6541
spec 6535 1 6542
subst 6510 6511 6491 6532 6543
refl 6507
law 6545
subst 6509 6502 6491 6544 6546
+ 1 6504
= 6505 6548
spec 56 1 2691
refl 6503
law 6551
subst 6549 55 1 6550 6552
subst 6506 6507 6492 6547 6553
* 6499 1
+ 55 6533
= 6555 6556
* 6435 1
+ 55 59
= 6558 6559
all 6560
spec 80 51 2691
spec 6561 6372 6562
spec 6557 1 6563
subst 6501 6503 6492 6554 6564
= 6493 64
= 6351 1
+ 6498 51
= 6568 1
+ 51 142
+ 17 6570
+ 127 246
+ 51 128
= 6572 6573
+ 142 8
+ 5 143
= 6575 6576
all 6577
spec 34 17 2691
spec 6578 51 6579
spec 6574 142 6580
+ 394 51
+ 127 6582
= 6583 128
+ 1 394
= 3494 6585
spec 15 142 2691
spec 6586 51 6587
refl 6390
law 6589
subst 6584 6389 6570 6588 6590
+ 6498 1
+ 127 3494
= 6592 6593
+ 6536 1
= 6595 6575
all 6596
spec 23 17 2691
spec 6597 142 6598
spec 6594 51 6599
subst 6569 6390 6571 6591 6600
subst 6569 6571 6496 6581 6601
s 6372
= 1 6568
+ 6498 0
s 6605
= 6606 208
add0 6372
law 6608
refl 6414
law 6610
subst 6607 6413 6372 6609 6611
addS 6372 0
law 6613
subst 6569 6414 6603 6612 6614
refl 6373
law 6616
subst 6604 6373 6603 6615 6617
= 6351 208
spec 6586 17 6587
refl 6235
law 6621
subst 6619 148 6372 6620 6622
subst 6567 6603 6373 6618 6623
subst 6567 6373 6496 6602 6624
refl 6236
law 6626
subst 6566 6235 6496 6625 6627
subst 6495 6497 6492 6565 6628
subst 6494 6236 6492 6629 6627
* 1 6496
* 5 6499
= 6632 1
* 1 6372
+ 52 6634
* 5 51
* 5 6498
+ 6636 6637
= 6638 1
+ 1 6634
+ 5 6637
= 6641 8
* 5 128
+ 3749 59
= 6643 6644
spec 74 1 2691
spec 73 17 6646
spec 6645 142 6647
refl 6640
law 6649
subst 6642 6634 6491 6648 6650
+ 1 6637
= 6638 6652
spec 53 1 2691
refl 6635
law 6655
subst 6653 52 1 6654 6656
subst 6639 6640 6492 6651 6657
* 5 246
+ 6636 59
= 6659 6660
spec 73 51 6646
spec 6661 6372 6662
subst 6633 6635 6492 6658 6663
= 6489 59
refl 6488
law 6666
subst 6665 6235 6496 6625 6667
subst 6490 6631 6492 6664 6668
subst 6490 6492 6236 6630 6669
imp 4315 4311
imp 4351 4347
all 6672
spec 279 127 2691
spec 6673 1 6674
spec 6671 6235 6675
imp 6349 4320
spec 6677 1 2691
mp 6234 6678 2691
mp 4274 6676 6679
subst 4320 6488 6236 6670 6680
subst 4320 6236 5 6487 6681
intro 6682
mp 6237 2691 2691
intro 6684
intro 6685
mp 6239 2691 6686
intro 6687
dne 6688
mp 6237 6683 6689
intro 6690
mp 6234 2691 2691
intro 6692
intro 6693
mp 6239 2691 6694
intro 6695
dne 6696
mp 6234 6691 6697
intro 6698
mp 6240 6699 2691
mp 5653 2691 6700
intro 6701
gen 6702
mp 6242 6486 6703
intro 6704
dne 6705
intro 6706
gen 6707
intro 6708
gen 6709
mp 6088 6197 6710
intro 6711
gen 6712
gen 6713
mp 2334 6047 6714
intro 6715
imp 4185 2026
all 6717
all 6718
= 592 4190
imp 6720 89
all 6721
imp 6722 89
+ 4195 142
= 17 6724
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
imp 6723 6729
imp 6730 89
imp 6731 89
imp 6719 6732
imp 6733 89
imp 6734 89
imp 2002 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6719 4204
imp 6744 89
imp 6745 89
imp 2002 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6754 119
imp 6743 6755
all 6756
all 6757
imp 2290 6758
all 6759
= 592 1989
imp 6761 89
all 6762
imp 6763 89
+ 1994 142
= 17 6765
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 6764 6770
imp 6771 89
imp 6772 89
imp 2029 6773
imp 6774 89
imp 6775 89
imp 2002 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 2184 119
imp 6784 6785
all 6786
all 6787
ind 2290
spec 2185 1 2691
mp 2184 6790 2691
subst 1205 1 51 6791 2936
spec 2185 5 2691
mp 6784 6793 2691
subst 768 51 1 6792 6794
intro 6795
intro 6796
gen 6797
gen 6798
mp 6788 6789 6799
= 17 318
imp 6801 89
imp 5584 6802
imp 6803 89
imp 6804 89
all 6805
= 184 4636
imp 6807 89
all 6808
imp 6809 89
imp 6810 2026
all 6811
all 6812
* 3172 5
s 6814
= 695 6815
imp 6816 89
all 6817
imp 6818 89
* 1 6815
+ 6820 127
= 17 6821
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
imp 6819 6826
imp 6827 89
imp 6828 89
imp 6813 6829
imp 6830 89
imp 6831 89
imp 2002 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
= 5 601
imp 6841 89
imp 5679 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6840 6847
spec 2254 17 2691
spec 6848 5 6849
mp 6743 6850 2691
= 17 601
imp 6852 89
imp 5679 6853
imp 6854 89
imp 6855 89
all 6856
= 592 6815
imp 6858 89
all 6859
imp 6860 89
+ 6820 142
= 17 6862
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 6861 6867
imp 6868 89
imp 6869 89
imp 6813 6870
imp 6871 89
imp 6872 89
imp 2002 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 4798 2026
all 6882
all 6883
* 4913 5
s 6885
= 695 6886
imp 6887 89
all 6888
imp 6889 89
* 1 6886
+ 6891 127
= 17 6892
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
imp 6890 6897
imp 6898 89
imp 6899 89
imp 6884 6900
imp 6901 89
imp 6902 89
imp 2002 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
* 593 1
= 5 6912
imp 6913 89
imp 5950 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 6911 6919
spec 2254 127 2691
spec 6920 5 6921
mp 6881 6922 2691
= 127 17
= 4598 1
mp 6852 2691 2691
intro 6926
intro 6927
mp 6854 2691 6928
intro 6929
dne 6930
refl 17
law 6932
subst 1501 17 601 6931 6933
= 4598 6912
= 3280 4638
imp 6936 89
all 6937
imp 6938 89
+ 4643 394
= 17 6940
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
imp 6939 6945
imp 6946 89
imp 6947 89
imp 5714 6948
imp 6949 89
imp 6950 89
imp 2002 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
imp 5950 768
imp 6959 6960
= 695 5750
imp 6962 89
all 6963
imp 6964 89
+ 5755 127
= 17 6966
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
imp 6965 6971
imp 6972 89
imp 6973 89
imp 5748 6974
imp 6975 89
imp 6976 89
imp 2002 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6985 119
imp 5775 6986
all 6987
spec 6988 5 2691
spec 6961 1 6989
= 127 598
imp 6991 89
imp 5710 6992
mp 5710 2691 2691
intro 6994
intro 6995
mp 6993 2691 6996
intro 6997
dne 6998
mp 5710 6990 6999
mp 5679 2691 2691
intro 7001
intro 7002
mp 6854 2691 7003
intro 7004
dne 7005
mp 5679 7000 7006
refl 598
law 7008
subst 6935 5 1 7007 7009
subst 6925 601 17 6934 7010
mp 6991 2691 2691
intro 7012
intro 7013
mp 6993 2691 7014
intro 7015
dne 7016
subst 4910 598 17 7011 7017
mp 6924 2691 7018
intro 7019
gen 7020
mp 6857 6923 7021
intro 7022
dne 7023
mp 37 2691 7024
intro 7025
gen 7026
mp 6806 6851 7027
intro 7028
dne 7029
intro 7030
intro 7031
gen 7032
gen 7033
intro 7034
gen 7035
mp 6760 6800 7036
mp 2291 6716 7037
intro 7038
= 17 208
imp 7040 89
all 7041
spec 367 5 2691
mp 255 7043 2691
= 17 58
imp 7045 89
imp 2096 7046
imp 7047 89
imp 7048 89
all 7049
= 184 593
imp 7051 89
all 7052
imp 7053 89
imp 7054 2026
all 7055
all 7056
* 1072 5
s 7058
= 592 7059
imp 7060 89
all 7061
imp 7062 89
* 1 7059
+ 7064 142
= 17 7065
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
imp 7063 7070
imp 7071 89
imp 7072 89
imp 7057 7073
imp 7074 89
imp 7075 89
imp 2002 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
spec 2254 1 2691
spec 2253 5 7085
subst 6026 17 208 2691 2691
mp 7084 7086 7087
spec 1643 1 2691
= 761 1
subst 1501 17 58 2691 6933
= 761 64
refl 268
law 7093
subst 7092 127 6 2691 7094
subst 7090 58 17 7091 7095
mp 269 7089 7096
intro 7097
intro 7098
mp 7045 2691 2691
intro 7100
intro 7101
mp 7047 2691 7102
intro 7103
dne 7104
mp 7045 7099 7105
intro 7106
mp 2096 2691 2691
intro 7108
intro 7109
mp 7047 2691 7110
intro 7111
dne 7112
mp 2096 7107 7113
intro 7114
mp 7048 7115 2691
mp 1645 2691 7116
intro 7117
gen 7118
mp 7050 7088 7119
intro 7120
dne 7121
mp 272 2691 7122
intro 7123
gen 7124
mp 7042 7044 7125
intro 7126
dne 7127
intro 7128
intro 7129
gen 7130
gen 7131
mp 2262 7039 7132
intro 7133
imp 2210 259
all 7135
imp 2257 7136
all 7137
imp 2184 259
all 7139
ind 2257
subst 259 51 1 6792 2953
intro 7142
gen 7143
mp 7140 7141 7144
= 5 318
imp 7146 89
imp 5584 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
imp 6754 7152
spec 2254 5 2691
spec 7153 1 7154
mp 2210 7155 2691
subst 1399 5 2245 2691 3712
= 246 313
imp 7158 89
all 7159
imp 7160 89
= 246 591
imp 7162 89
all 7163
imp 7164 89
= 246 598
imp 7166 89
all 7167
imp 7168 89
imp 259 7169
imp 7165 7170
spec 266 183 2691
spec 7171 1 7172
spec 250 17 2691
mp 7161 7173 7174
imp 5584 259
spec 7176 1 2691
mp 2244 7177 2691
mp 259 7175 7178
subst 259 2245 5 7157 7179
intro 7180
mp 2246 2691 2691
intro 7182
intro 7183
mp 2248 2691 7184
intro 7185
dne 7186
mp 2246 7181 7187
intro 7188
mp 2244 2691 2691
intro 7190
intro 7191
mp 2248 2691 7192
intro 7193
dne 7194
mp 2244 7189 7195
intro 7196
mp 2249 7197 2691
mp 255 2691 7198
intro 7199
gen 7200
mp 2251 7156 7201
intro 7202
dne 7203
intro 7204
gen 7205
intro 7206
gen 7207
mp 7138 7145 7208
mp 2258 7134 7209
intro 7210
imp 6806 89
= 127 601
imp 7213 89
imp 5679 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
= 142 6912
imp 7220 89
imp 5950 7221
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
spec 7224 1 2691
= 542 2018
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
imp 2016 7232
imp 7233 89
imp 4685 7234
imp 2338 7235
all 7236
all 7237
imp 7238 4709
imp 7239 89
imp 7240 89
imp 4678 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
spec 5677 17 2691
= 2009 4735
imp 7248 89
all 7249
imp 7250 89
+ 4740 2007
= 394 7252
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
imp 7251 7257
imp 7258 89
imp 2071 7259
imp 2214 7260
all 7261
all 7262
imp 7263 4613
imp 7264 89
imp 7265 89
imp 4733 7266
imp 7267 89
spec 7244 5 2691
+ 6001 1
= 7270 4778
imp 7271 89
all 7272
imp 7273 89
+ 4783 6000
= 542 7275
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 7274 7280
imp 7281 89
imp 4776 7282
imp 4763 7283
= 2009 4800
imp 7285 89
all 7286
imp 7287 89
+ 4805 2007
= 549 7289
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
imp 7288 7294
imp 7295 89
imp 558 7296
imp 4798 7297
all 7298
spec 7299 5 2691
spec 7284 1 7300
mp 4185 7301 4839
mp 2071 7302 2691
intro 7303
intro 7304
gen 7305
gen 7306
mp 7263 2691 7307
mp 4612 7308 2691
intro 7309
mp 7265 4759 7310
intro 7311
mp 7268 7269 7312
intro 7313
mp 7246 7247 7314
intro 7315
mp 5679 2691 7316
+ 2219 1
= 7318 4857
imp 7319 89
all 7320
imp 7321 89
+ 4862 2218
= 127 7323
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
imp 7322 7328
imp 7329 89
spec 4912 601 4982
mp 4882 7331 2691
+ 2343 1
= 7333 4884
imp 7334 89
all 7335
imp 7336 89
+ 4889 2342
= 142 7338
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
imp 7337 7343
imp 7344 89
imp 5003 7345
imp 4988 7346
imp 4185 7260
all 7348
spec 7349 142 2691
spec 7347 1 7350
mp 3935 7351 4085
mp 4612 7352 2691
mp 7330 7332 7353
mp 7213 7317 7354
intro 7355
mp 7216 7227 7356
intro 7357
mp 7226 2691 7358
intro 7359
gen 7360
mp 4614 4628 7361
intro 7362
dne 7363
intro 7364
mp 2200 2691 5038
intro 7366
dne 7367
mp 2198 7365 7368
intro 7369
mp 2104 2691 2691
intro 7371
intro 7372
mp 2200 2691 7373
intro 7374
dne 7375
mp 2104 7370 7376
intro 7377
mp 2201 2691 2691
intro 7379
intro 7380
mp 2203 2691 7381
intro 7382
dne 7383
mp 2201 7378 7384
intro 7385
mp 2203 2691 5062
intro 7387
dne 7388
mp 2002 7386 7389
intro 7390
mp 2204 7391 2691
mp 7219 2691 7392
intro 7393
gen 7394
mp 2206 2691 7395
intro 7396
dne 7397
mp 7212 2691 7398
intro 7399
gen 7400
mp 2209 2691 7401
intro 7402
dne 7403
intro 7404
gen 7405
gen 7406
mp 2255 7211 7407
intro 7408
mp 2174 2691 5174
intro 7410
dne 7411
mp 2172 5171 7412
intro 7413
mp 2029 2691 2691
intro 7415
intro 7416
mp 2174 2691 7417
intro 7418
dne 7419
mp 2029 7414 7420
intro 7421
mp 2175 2691 2691
intro 7423
intro 7424
mp 2177 2691 7425
intro 7426
dne 7427
mp 2175 7422 7428
intro 7429
mp 2177 2691 5062
intro 7431
dne 7432
mp 2002 7430 7433
intro 7434
mp 2178 7435 2691
mp 5087 2691 7436
intro 7437
gen 7438
mp 2180 2691 7439
intro 7440
dne 7441
mp 1201 2691 7442
intro 7443
gen 7444
mp 2183 2691 7445
intro 7446
dne 7447
intro 7448
gen 7449
mp 2186 7409 7450
intro 7451
imp 409 2159
all 7453
all 7454
= 7 6
imp 7456 89
all 7457
imp 7458 89
imp 5293 2159
spec 7454 208 2691
spec 7460 1 7461
spec 107 208 2691
mp 7459 7462 7463
gen 7464
intro 7465
all 7460
imp 7454 7467
all 7468
= 7 0
imp 7470 89
all 7471
imp 7472 89
imp 7473 2159
all 7474
ind 7454
imp 112 201
imp 2006 7477
spec 3876 0 3877
spec 7478 1 7479
mp 7473 7480 2691
mp 112 7481 5224
mp 195 5464 7482
intro 7483
dne 7484
intro 7485
gen 7486
mp 7475 7476 7487
spec 1359 1 2691
imp 2962 1120
imp 259 7490
spec 225 51 2691
spec 7491 1 7492
mp 259 7493 5229
subst 1203 51 1 2691 2956
mp 1203 2691 7495
intro 7496
mp 2962 7494 7497
mp 1120 7489 7498
mp 1212 7499 2691
imp 1211 1170
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
imp 453 2159
spec 7506 1 2691
mp 409 7507 2691
mp 1120 2965 2691
mp 2961 7509 2973
intro 7510
mp 1204 7508 7511
imp 527 89
imp 1211 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
spec 7516 1 2691
mp 446 5478 5435
intro 7520
mp 7502 7519 7521
intro 7522
intro 7523
mp 298 2691 2691
intro 7525
intro 7526
mp 2154 2691 7527
intro 7528
dne 7529
mp 298 7524 7530
intro 7531
mp 2154 2691 5480
intro 7533
dne 7534
mp 1211 7532 7535
intro 7536
mp 2155 7537 2691
mp 7518 2691 7538
intro 7539
gen 7540
mp 2157 7512 7541
intro 7542
dne 7543
intro 7544
mp 409 2691 2691
intro 7546
intro 7547
mp 1350 2691 7548
intro 7549
dne 7550
mp 409 7545 7551
intro 7552
mp 1350 2691 2968
intro 7554
dne 7555
mp 1120 7553 7556
intro 7557
mp 1351 2691 2691
intro 7559
intro 7560
mp 1353 2691 7561
intro 7562
dne 7563
mp 1351 7558 7564
intro 7565
mp 1353 2691 7527
intro 7567
dne 7568
mp 298 7566 7569
intro 7570
mp 1354 7571 2691
mp 7505 2691 7572
intro 7573
gen 7574
mp 1356 7500 7575
intro 7576
dne 7577
mp 2158 2691 7578
intro 7579
imp 92 89
imp 1211 7581
imp 7582 89
spec 2156 1 2691
spec 92 1 2691
mp 92 5478 7585
intro 7586
mp 7583 7584 7587
intro 7588
mp 2158 2691 7589
intro 7590
mp 1212 7580 7591
intro 7592
dne 7593
mp 2158 2691 7594
intro 7595
imp 2153 1116
imp 7597 89
spec 2156 845 2691
mp 2153 2691 2691
spec 102 845 2691
subst 1115 0 1 5286 7601
mp 1115 7600 7602
intro 7603
mp 7598 7599 7604
intro 7605
mp 2158 2691 7606
intro 7607
mp 207 7596 7608
intro 7609
dne 7610
intro 7611
intro 7612
imp 786 2159
spec 7614 1 2691
imp 136 201
imp 2064 7616
spec 3876 5 3877
spec 7617 17 7618
mp 409 7619 2691
= 695 6
imp 7621 89
all 7622
imp 7623 89
imp 7624 136
spec 282 5 2691
spec 7625 17 7626
mp 616 7627 2691
mp 405 7620 7628
mp 453 7615 7629
intro 7630
gen 7631
mp 7454 7613 7632
intro 7633
gen 7634
intro 7635
gen 7636
mp 7469 7488 7637
mp 7455 7466 7638
mp 2160 7452 7639
intro 7640
= 8 51
imp 7642 89
all 7643
imp 7644 89
imp 2146 89
imp 7645 7646
imp 1120 7647
all 7648
+ 1121 1
* 845 845
= 7650 7651
imp 7652 89
all 7653
imp 7654 89
= 7650 1243
imp 7656 89
all 7657
imp 7658 89
imp 219 7646
imp 1120 7660
all 7661
imp 7662 2153
imp 7659 7663
imp 1135 7664
spec 1409 845 2691
spec 7665 51 7666
+ 845 0
= 7668 845
spec 1133 0 2691
= 7668 1
+ 51 51
= 1 7672
= 7672 1
+ 51 0
s 7675
= 7676 208
add0 51
law 7678
refl 7676
law 7680
subst 7677 7675 51 7679 7681
addS 51 0
law 7683
subst 7674 7676 845 7682 7684
refl 7672
law 7686
subst 7673 7672 845 7685 7687
refl 845
law 7689
subst 2147 845 7672 7688 7690
+ 7672 0
add0 7672
law 7693
+ 1 0
= 7668 7695
refl 7668
law 7697
subst 7696 845 7672 7688 7698
subst 7671 7692 7672 7694 7699
subst 7671 7672 845 7691 7700
mp 7669 7670 7701
intro 7702
mp 1135 7667 7703
+ 1121 51
= 7705 7651
spec 7653 51 2691
= 7705 1
+ 51 7672
+ 51 7709
= 1 7651
= 7651 1
* 7672 7672
= 7713 1
+ 7672 7672
+ 7672 1
+ 51 246
= 7716 7717
+ 6435 1
+ 51 8
= 7719 7720
all 7721
spec 23 51 2691
spec 7722 51 7723
spec 7718 7672 7724
* 51 7672
+ 7726 7726
= 7727 1
+ 7672 7726
= 7729 7716
= 7726 1
+ 1233 1233
= 7732 1
+ 51 1233
= 7734 246
spec 56 51 2691
refl 7734
law 7737
subst 7735 1233 51 7736 7738
+ 1 1233
= 7732 7740
refl 7732
law 7742
subst 7741 1233 51 7736 7743
subst 7733 7734 7672 7739 7744
* 51 246
+ 1233 55
= 7746 7747
* 51 8
+ 1988 55
= 7749 7750
all 7751
spec 74 51 2691
spec 7752 51 7753
spec 7748 51 7754
subst 7731 7732 7672 7745 7755
refl 7729
law 7757
subst 7730 7726 7672 7756 7758
+ 1 7726
= 7727 7760
refl 7727
law 7762
subst 7761 7726 7672 7756 7763
subst 7728 7729 7715 7759 7764
* 7672 1
+ 55 55
= 7766 7767
spec 6561 51 6562
spec 7768 7672 7769
subst 7714 7727 7715 7765 7770
subst 7714 7715 7710 7725 7771
* 7672 845
= 7773 7766
refl 7773
law 7775
subst 7774 845 7672 7688 7776
* 1 845
= 7651 7778
refl 7651
law 7780
subst 7779 845 7672 7688 7781
subst 7712 7773 7713 7777 7782
subst 7712 7713 7710 7772 7783
subst 7711 7651 7710 7784 7781
+ 7709 51
= 7786 1
+ 7672 51
+ 51 7788
= 7789 246
spec 7718 51 7724
refl 7789
law 7792
subst 7790 7788 7709 7791 7793
+ 7709 1
+ 51 7716
= 7795 7796
spec 7722 7672 7723
spec 7797 51 7798
subst 7787 7789 7710 7794 7799
= 7705 5524
= 1121 1
s 7672
= 1 7788
= 7788 1
s 7692
= 7806 208
refl 7806
law 7808
subst 7807 7692 7672 7694 7809
addS 7672 0
law 7811
subst 7805 7806 7803 7810 7812
refl 7788
law 7814
subst 7804 7788 7803 7813 7815
= 1121 208
refl 1121
law 7818
subst 7817 845 7672 7688 7819
subst 7802 7803 7788 7816 7820
subst 7802 7788 7709 7791 7821
refl 7705
law 7823
subst 7801 1121 7709 7822 7824
subst 7708 7786 7710 7800 7825
subst 7708 7710 7651 7785 7826
mp 7706 7707 7827
intro 7828
mp 7655 7704 7829
= 846 51
imp 7831 89
all 7832
imp 7833 89
spec 196 51 2691
imp 123 1120
imp 1221 7836
all 7837
spec 140 845 2691
spec 7838 1 7839
spec 7837 51 7840
mp 1120 7841 2691
mp 7645 7842 2691
mp 7834 7835 7843
intro 7844
intro 7845
intro 7846
gen 7847
mp 7649 7830 7848
mp 2153 7641 7849
intro 7850
imp 2210 89
all 7852
imp 7853 89
imp 2141 7854
all 7855
imp 2184 89
all 7857
imp 7858 89
ind 2141
spec 7857 51 2691
mp 2041 7861 2691
intro 7862
mp 7859 7860 7863
imp 6754 89
all 7865
imp 7866 89
spec 7865 58 2691
* 593 127
s 7869
+ 7870 1
= 7871 4190
imp 7872 89
all 7873
imp 7874 89
+ 4195 7869
= 17 7876
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
imp 7875 7881
imp 7882 89
imp 7883 89
imp 6719 7884
imp 7885 89
imp 7886 89
imp 2002 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 2244 7895
spec 2137 5 2691
spec 7896 1 7897
mp 2096 7898 2691
mp 2135 7868 7899
intro 7900
mp 7867 2691 7901
intro 7902
gen 7903
mp 2140 2691 7904
intro 7905
dne 7906
intro 7907
gen 7908
mp 7856 7864 7909
mp 2142 7851 7910
intro 7911
* 593 142
s 7913
+ 7914 1
= 7915 4190
imp 7916 89
all 7917
imp 7918 89
+ 4195 7913
= 17 7920
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
imp 7919 7925
imp 7926 89
imp 7927 89
imp 6719 7928
imp 7929 89
imp 7930 89
imp 2002 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
all 7937
imp 7938 89
* 2097 394
s 7940
+ 7941 1
= 7942 6815
imp 7943 89
all 7944
imp 7945 89
+ 6820 7940
= 17 7947
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
imp 7946 7952
imp 7953 89
imp 7954 89
imp 6813 7955
imp 7956 89
imp 7957 89
imp 2002 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
imp 1041 355
imp 6810 7967
all 7968
all 7969
imp 7970 89
imp 7954 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
all 7977
imp 558 355
imp 4798 7979
all 7980
all 7981
imp 7982 89
imp 6899 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
all 7989
imp 7990 89
* 313 17
= 896 722
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
imp 719 7997
imp 7998 89
imp 7999 355
imp 713 8000
all 8001
all 8002
imp 8003 89
imp 709 8004
imp 8005 89
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
all 8012
all 8013
spec 745 5 2691
spec 8014 1 8015
spec 743 313 8016
spec 7991 7992 8017
* 4181 542
s 8019
+ 8020 1
= 8021 6886
imp 8022 89
all 8023
imp 8024 89
+ 6891 8019
= 17 8026
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
imp 8025 8031
imp 8032 89
imp 8033 89
imp 6884 8034
imp 8035 89
imp 8036 89
imp 2002 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
s 903
= 184 8046
imp 8047 89
all 8048
imp 8049 89
imp 8050 2026
all 8051
all 8052
* 4636 549
s 8054
+ 8055 1
s 4636
* 8057 5
s 8058
= 8056 8059
imp 8060 89
all 8061
imp 8062 89
* 1 8059
+ 8064 8054
= 17 8065
imp 8066 89
all 8067
imp 8068 89
imp 8069 89
imp 8063 8070
imp 8071 89
imp 8072 89
imp 8053 8073
imp 8074 89
imp 8075 89
imp 2002 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
= 127 1995
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 1993 8089
imp 8090 89
= 394 2018
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
imp 2016 8096
imp 8097 89
imp 4621 8098
imp 4798 8099
all 8100
all 8101
= 127 8026
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
imp 8025 8107
imp 8108 89
imp 8109 89
imp 8102 8110
imp 8111 89
imp 8112 89
imp 8091 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
spec 8082 5 2691
spec 8116 1 2691
= 846 5116
imp 8121 89
all 8122
imp 8123 89
+ 5121 51
= 142 8125
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
imp 8124 8130
imp 8131 89
= 246 2097
imp 8133 89
all 8134
imp 8135 89
= 246 4181
imp 8137 89
all 8138
imp 8139 89
= 7 863
imp 8141 89
all 8142
imp 8143 89
+ 868 5
= 394 8145
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
imp 8144 8150
imp 8151 89
imp 8152 5111
imp 8140 8153
spec 7969 0 2691
spec 8154 51 8155
spec 250 394 2691
mp 8136 8156 8157
mp 8132 8158 2691
mp 2002 2691 8159
= 5 549
imp 8161 89
* 2010 394
s 8163
= 2009 8164
imp 8165 89
all 8166
imp 8167 89
* 1 8164
+ 8169 2007
= 542 8170
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
imp 8168 8175
imp 8176 89
+ 2010 1
= 8178 4636
imp 8179 89
all 8180
imp 8181 89
= 1273 4794
imp 8183 89
all 8184
imp 8185 89
* 1072 542
s 8187
= 7 8188
imp 8189 89
all 8190
imp 8191 89
* 1 8188
+ 8193 5
= 549 8194
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
imp 8192 8199
imp 8200 89
* 1072 142
s 8202
= 7 8203
imp 8204 89
all 8205
imp 8206 89
* 1 8203
+ 8208 5
= 394 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 8207 8214
imp 8215 89
imp 8201 8216
imp 8186 8217
imp 729 1041
imp 8050 8219
all 8220
spec 8221 6 2691
spec 8218 58 8222
= 1273 6
imp 8224 89
all 8225
imp 8226 89
imp 3664 8227
spec 190 6 2691
spec 8228 549 8229
mp 2338 8230 2691
mp 8182 8223 8231
= 695 896
imp 8233 89
all 8234
imp 8235 89
= 7270 8188
imp 8237 89
all 8238
imp 8239 89
+ 8193 6000
= 549 8241
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 8240 8246
imp 8247 89
imp 1068 8248
imp 8236 8249
* 2010 549
s 8251
= 2009 8252
imp 8253 89
all 8254
imp 8255 89
* 1 8252
+ 8257 2007
= 720 8258
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
imp 8256 8263
imp 8264 89
imp 729 8265
imp 4632 8266
all 8267
spec 8268 5 2691
spec 8250 1 8269
mp 2338 8270 2691
all 8221
s 949
= 184 8273
imp 8274 89
all 8275
imp 8276 89
imp 8277 2057
all 8278
all 8279
= 695 4794
imp 8281 89
all 8282
imp 8283 89
imp 654 1068
imp 8284 8285
imp 8280 8286
s 956
= 184 8288
imp 8289 89
all 8290
imp 8291 89
imp 3078 729
imp 8292 8293
all 8294
all 8295
imp 1041 729
imp 8050 8297
imp 8296 8298
all 8299
imp 3019 2056
imp 541 8301
all 8302
all 8303
imp 558 2056
imp 2064 8305
imp 8304 8306
all 8307
all 8308
* 183 949
s 8310
= 7 8311
imp 8312 89
all 8313
imp 8314 89
* 1 8311
+ 8316 5
= 956 8317
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
imp 8315 8322
imp 8323 89
= 903 551
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
imp 548 8329
imp 8330 89
imp 8324 8331
imp 541 8332
all 8333
all 8334
= 720 673
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 671 8340
imp 8341 89
imp 8342 3078
imp 2064 8343
imp 8335 8344
all 8345
all 8346
all 8347
* 183 956
s 8349
= 7 8350
imp 8351 89
all 8352
imp 8353 89
* 1 8350
+ 8355 5
= 3179 8356
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
imp 8354 8361
imp 8362 89
imp 8363 558
imp 541 8364
all 8365
all 8366
imp 2071 3019
imp 2064 8368
imp 8367 8369
all 8370
all 8371
all 8372
all 8373
= 3210 2049
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
imp 2047 8379
imp 8380 89
imp 8381 558
imp 541 8382
all 8383
all 8384
= 956 551
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
imp 548 8390
imp 8391 89
imp 2071 8392
imp 2064 8393
imp 8385 8394
all 8395
all 8396
all 8397
all 8398
all 8399
spec 2080 394 2691
spec 8400 142 8401
spec 8374 127 8402
spec 8348 17 8403
spec 8309 4181 8404
spec 8300 5 8405
spec 8287 1 8406
mp 8272 8407 2691
mp 6810 8408 2691
mp 355 8409 2691
mp 1041 8271 8410
mp 8177 8232 8411
intro 8412
= 25 720
imp 8414 89
all 8415
imp 8416 89
imp 769 3664
imp 136 8418
spec 225 5 2691
spec 8419 549 8420
spec 7625 549 7626
mp 6810 8422 2691
mp 8417 8421 8423
mp 8162 8424 2691
mp 2338 8413 8425
mp 2025 2691 8426
intro 8427
* 6 17
s 8429
+ 8430 1
s 6
* 8432 142
s 8433
= 8431 8434
imp 8435 89
all 8436
imp 8437 89
* 1 8434
+ 8439 8429
= 394 8440
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
imp 8438 8445
imp 8446 89
subst 1399 5 549 2691 3712
+ 5750 1
s 4794
* 8450 142
s 8451
= 8449 8452
imp 8453 89
all 8454
imp 8455 89
* 1 8452
+ 8457 5749
= 394 8458
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
imp 8456 8463
imp 8464 89
* 4636 127
s 8466
= 7 8467
imp 8468 89
all 8469
imp 8470 89
* 1 8467
+ 8472 5
= 142 8473
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
imp 8471 8478
imp 8479 89
+ 4181 1
= 8481 8467
imp 8482 89
all 8483
imp 8484 89
+ 8472 549
= 142 8486
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
imp 8485 8491
imp 8492 89
+ 4636 1
* 4794 142
s 8495
= 8494 8496
imp 8497 89
all 8498
imp 8499 89
* 1 8496
+ 8501 720
= 394 8502
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
imp 8500 8507
imp 8508 89
= 7 8496
imp 8510 89
all 8511
imp 8512 89
+ 8501 5
= 394 8514
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
imp 8513 8519
imp 8520 89
= 549 1
imp 8521 8522
imp 8509 8523
* 8046 394
s 8525
= 184 8526
imp 8527 89
all 8528
imp 8529 89
* 1 8526
+ 8531 17
= 542 8532
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
imp 8530 8537
imp 8538 89
= 7 8526
imp 8540 89
all 8541
imp 8542 89
+ 8531 5
= 542 8544
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
imp 8543 8549
imp 8550 89
imp 8551 119
imp 8539 8552
all 8553
imp 1068 119
imp 891 8555
all 8556
all 8557
= 720 492
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
imp 490 8563
imp 8564 89
= 720 647
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
imp 646 8570
imp 8571 89
imp 8572 119
imp 8565 8573
all 8574
all 8575
all 8576
spec 660 127 2691
spec 8577 17 8578
spec 8558 549 8579
spec 8554 542 8580
spec 8524 1 8581
* 4636 394
s 8583
= 8481 8584
imp 8585 89
all 8586
imp 8587 89
* 1 8584
+ 8589 549
= 542 8590
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
imp 8588 8595
imp 8596 89
= 8494 4636
imp 8598 89
all 8599
imp 8600 89
+ 4794 1
= 8602 4794
imp 8603 89
all 8604
imp 8605 89
* 4794 542
s 8607
= 7 8608
imp 8609 89
all 8610
imp 8611 89
* 1 8608
+ 8613 5
= 549 8614
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
imp 8612 8619
imp 8620 89
imp 8621 8521
imp 8606 8622
spec 8221 549 2691
spec 8623 542 8624
spec 107 4181 2691
mp 8601 8625 8626
mp 8597 8627 2691
mp 8493 8582 8628
= 184 455
imp 8630 89
all 8631
imp 8632 89
* 1 455
+ 8634 17
= 394 8635
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
imp 8633 8640
imp 8641 89
subst 8642 5 549 2691 2691
mp 8480 8629 8643
subst 8465 542 1 8644 2691
subst 8447 549 5 8448 8645
mp 2025 2691 8646
intro 8647
mp 8162 8428 8648
intro 8649
dne 8650
intro 8651
intro 8652
gen 8653
gen 8654
mp 6813 2691 8655
mp 7954 8656 2691
intro 8657
mp 7957 8160 8658
intro 8659
mp 7960 8120 8660
intro 8661
mp 8118 8119 8662
intro 8663
intro 8664
mp 7970 2691 2691
intro 8666
intro 8667
mp 7972 2691 8668
intro 8669
dne 8670
mp 7970 8665 8671
intro 8672
mp 7954 2691 2691
intro 8674
intro 8675
mp 7972 2691 8676
intro 8677
dne 8678
mp 7954 8673 8679
intro 8680
mp 7973 8681 2691
mp 8084 2691 8682
intro 8683
gen 8684
mp 7975 2691 8685
intro 8686
dne 8687
mp 8045 2691 8688
intro 8689
gen 8690
mp 7978 8018 8691
intro 8692
dne 8693
intro 8694
mp 709 2691 2691
intro 8696
intro 8697
mp 2086 2691 8698
intro 8699
dne 8700
mp 709 8695 8701
intro 8702
mp 2084 2691 2691
intro 8704
intro 8705
mp 2086 2691 8706
intro 8707
dne 8708
mp 2084 8703 8709
intro 8710
mp 2087 2691 2691
intro 8712
intro 8713
mp 2089 2691 8714
intro 8715
dne 8716
mp 2087 8711 8717
intro 8718
mp 2089 2691 5062
intro 8720
dne 8721
mp 2002 8719 8722
intro 8723
mp 2090 8724 2691
mp 7966 2691 8725
intro 8726
gen 8727
mp 2092 2691 8728
intro 8729
dne 8730
mp 7939 2691 8731
intro 8732
gen 8733
mp 2095 2691 8734
intro 8735
dne 8736
intro 8737
gen 8738
gen 8739
mp 2138 7912 8740
intro 8741
imp 927 89
all 8743
imp 2056 89
all 8745
imp 8746 89
= 903 348
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
imp 337 8752
imp 8753 89
imp 8754 89
all 8755
imp 8756 89
all 8757
spec 365 542 2691
spec 8758 394 8759
spec 8747 5 8760
= 184 914
imp 8762 89
all 8763
imp 8764 89
+ 919 17
= 720 8766
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
imp 8765 8771
imp 8772 89
* 591 542
s 8774
= 184 8775
imp 8776 89
all 8777
imp 8778 89
* 1 8775
+ 8780 17
= 549 8781
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
imp 8779 8786
imp 8787 89
= 7 8775
imp 8789 89
all 8790
imp 8791 89
+ 8780 5
= 549 8793
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
imp 8792 8798
imp 8799 89
imp 8800 119
imp 8788 8801
* 593 549
s 8803
= 184 8804
imp 8805 89
all 8806
imp 8807 89
* 1 8804
+ 8809 17
= 720 8810
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 8808 8815
imp 8816 89
= 7 8804
imp 8818 89
all 8819
imp 8820 89
+ 8809 5
= 720 8822
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
imp 8821 8827
imp 8828 89
imp 8829 119
imp 8817 8830
all 8831
= 7 1043
imp 8833 89
all 8834
imp 8835 89
+ 1048 5
= 896 8837
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
imp 8836 8842
imp 8843 89
imp 8844 119
imp 1056 8845
all 8846
all 8847
= 903 492
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
imp 490 8853
imp 8854 89
= 903 647
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
imp 646 8860
imp 8861 89
imp 8862 119
imp 8855 8863
all 8864
all 8865
all 8866
spec 660 394 2691
spec 8867 142 8868
spec 8848 17 8869
spec 8832 1 8870
spec 8802 5 8871
= 695 142
imp 8873 89
all 8874
imp 8875 89
= 592 394
imp 8877 89
all 8878
imp 8879 89
imp 3061 8800
imp 8880 8881
imp 713 8293
all 8883
spec 8884 17 2691
spec 8882 1 8885
mp 8876 8886 2691
mp 927 8887 2691
mp 4776 8872 8888
mp 4955 8889 2691
subst 3061 1 5 8890 2691
mp 8773 2691 8891
intro 8892
gen 8893
mp 8744 8761 8894
intro 8895
dne 8896
intro 8897
intro 8898
intro 8899
gen 8900
gen 8901
gen 8902
gen 8903
gen 8904
gen 8905
gen 8906
mp 2081 8742 8907
intro 8908
= 51 1995
imp 8910 89
all 8911
imp 8912 89
imp 8913 89
imp 1993 8914
imp 8915 89
= 51 348
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
imp 337 8921
imp 8922 89
= 51 2018
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
imp 2016 8928
imp 8929 89
imp 8923 8930
imp 2006 8931
all 8932
all 8933
imp 8916 89
imp 8934 8935
imp 8936 89
imp 8937 89
imp 8916 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
spec 2039 51 2691
s 1233
= 846 8945
imp 8946 89
all 8947
imp 8948 89
* 1 8945
+ 8950 51
= 51 8951
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
imp 8949 8956
imp 8957 89
* 183 51
s 8959
= 7 8960
imp 8961 89
all 8962
imp 8963 89
* 1 8960
+ 8965 5
= 51 8966
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
imp 8964 8971
imp 8972 89
* 2010 51
s 8974
= 2009 8975
imp 8976 89
all 8977
imp 8978 89
* 1 8975
+ 8980 2007
= 51 8981
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
imp 8979 8986
imp 8987 89
imp 8973 8988
imp 2006 8989
all 8990
all 8991
imp 8958 89
imp 8992 8993
imp 8994 89
imp 8995 89
imp 8958 8996
imp 8997 89
spec 8941 51 2691
= 7668 8945
spec 8947 0 2691
= 1 8945
= 8945 1
= 8945 208
refl 8945
law 9005
subst 9004 1233 51 7736 9006
subst 9003 845 7672 7688 9007
subst 9002 8945 7672 9008 9006
subst 7671 7672 8945 9009 7700
mp 9000 9001 9010
intro 9011
mp 8949 2691 9012
* 0 8945
+ 9014 51
= 51 9015
spec 8953 0 2691
= 1 9015
= 9015 1
= 9015 5524
= 9014 1
* 0 7672
spec 49 7672 2691
= 9014 48
refl 9014
law 9025
subst 9024 8945 7672 9008 9026
subst 9021 9022 0 9023 9027
refl 9015
law 9029
subst 9020 9014 0 9028 9030
subst 9019 5535 51 5545 9031
subst 9018 9015 51 9032 9030
mp 9016 9017 9033
intro 9034
mp 8955 9013 9035
intro 9036
mp 8958 2691 9037
= 695 0
imp 9039 89
all 9040
imp 9041 89
imp 112 3664
imp 9042 9043
spec 3677 0 3678
spec 9044 5 9045
mp 2006 9046 2691
mp 5336 9047 5338
mp 3651 3652 9048
intro 9049
dne 9050
intro 9051
intro 9052
gen 9053
gen 9054
mp 8992 2691 9055
mp 8958 9056 9037
intro 9057
mp 8995 9038 9058
intro 9059
mp 8998 8999 9060
intro 9061
mp 8943 8944 9062
intro 9063
mp 2041 8909 9064
intro 9065
mp 207 2691 5451
mp 2400 2691 2691
intro 9068
intro 9069
mp 2402 2691 9070
intro 9071
dne 9072
spec 2399 1 9073
mp 1211 9074 2691
mp 298 9075 2691
intro 9076
intro 9077
intro 9078
gen 9079
mp 1977 9067 9080
intro 9081
intro 9082
mp 1981 2691 9083
mp 1979 2691 5247
intro 9085
dne 9086
mp 207 2691 9087
imp 294 2399
all 9089
imp 9090 89
imp 1340 9091
mp 9090 2691 2691
intro 9093
intro 9094
mp 9092 2691 9095
intro 9096
dne 9097
spec 9089 1 9098
mp 9092 2691 5342
intro 9100
dne 9101
mp 1340 5300 9102
mp 219 9099 9103
mp 1211 9104 2691
mp 298 9105 2691
intro 9106
intro 9107
gen 9108
mp 1972 9088 9109
intro 9110
intro 9111
mp 1982 9084 9112
intro 9113
gen 9114
gen 9115
mp 1987 9066 9116
intro 9117
mp 746 2691 2691
mp 1013 2691 2691
mp 1110 2691 2691
mp 1131 2691 2691
mp 1150 2691 2691
mp 1200 2691 2691
mp 1442 2691 2691
mp 1463 2691 2691
mp 1945 9126 2691
intro 9127
mp 1948 9125 9128
intro 9129
mp 1951 9124 9130
intro 9131
mp 1954 9123 9132
intro 9133
mp 1957 9122 9134
intro 9135
mp 1960 9121 9136
intro 9137
mp 1963 9120 9138
intro 9139
mp 1966 9119 9140
intro 9141
mp 1969 9118 9142
intro 9143
* 6 549
s 9145
= 3280 9146
imp 9147 89
all 9148
imp 9149 89
* 1 9146
+ 9151 394
= 720 9152
imp 9153 89
all 9154
imp 9155 89
imp 9156 89
imp 9150 9157
imp 9158 89
imp 9159 89
imp 453 9160
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
imp 4274 9165
imp 2056 9166
all 9167
imp 393 9168
all 9169
* 6 542
s 9171
= 592 9172
imp 9173 89
all 9174
imp 9175 89
* 1 9172
+ 9177 142
= 549 9178
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
imp 9176 9183
imp 9184 89
imp 9185 89
imp 760 9186
imp 9187 89
imp 9188 89
all 9189
imp 9190 89
imp 1154 9191
imp 2748 9192
spec 9169 17 2691
mp 2729 9194 3614
spec 9193 1 9195
mp 1068 9196 2691
mp 944 9197 2691
intro 9198
imp 317 9160
imp 9200 89
imp 9201 89
all 9202
imp 9203 89
imp 4274 9204
imp 2778 9205
all 9206
imp 786 9207
imp 9169 9208
all 9209
imp 7473 9186
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 1154 9215
imp 2802 9216
all 9217
imp 3845 9218
ind 9169
= 268 51
imp 9221 89
all 9222
imp 9223 89
spec 1475 17 2691
mp 1867 9225 2691
subst 4274 1 51 2934 2691
mp 9224 9226 9227
intro 9228
dne 9229
intro 9230
intro 9231
gen 9232
intro 9233
mp 9219 9220 9234
= 7 591
imp 9236 89
all 9237
imp 9238 89
* 6 720
s 9240
= 3332 9241
imp 9242 89
all 9243
imp 9244 89
* 1 9241
+ 9246 542
= 896 9247
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
imp 9245 9252
imp 9253 89
imp 9254 89
imp 9239 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
* 6 896
s 9261
= 8481 9262
imp 9263 89
all 9264
imp 9265 89
* 1 9262
+ 9267 549
= 903 9268
imp 9269 89
all 9270
imp 9271 89
imp 9272 89
imp 9266 9273
imp 9274 89
imp 9275 89
imp 2597 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 4356 89
imp 760 9276
imp 9283 89
imp 9284 89
all 9285
* 549 1
= 9287 5
imp 9288 89
all 9289
imp 9290 89
* 6 903
s 9292
= 8494 9293
imp 9294 89
all 9295
imp 9296 89
* 1 9293
+ 9298 720
= 949 9299
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
imp 9297 9304
imp 9305 89
imp 9306 89
imp 3040 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 9291 9312
imp 3510 9313
mp 3493 2691 3549
spec 9314 5 9315
mp 3275 9316 2691
= 4343 1069
imp 9318 89
all 9319
imp 9320 89
imp 9282 4351
imp 9321 9322
imp 9322 9321
imp 9324 89
imp 9323 9325
= 846 549
imp 9327 89
all 9328
imp 9329 89
= 59 720
imp 9331 89
all 9332
imp 9333 89
= 1 549
imp 1204 9335
imp 9334 9336
all 9337
imp 9338 89
imp 9330 9339
imp 9340 89
= 9287 69
imp 9342 89
all 9343
imp 9344 89
= 9287 17
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
imp 9350 9291
imp 9345 9351
imp 9351 9345
imp 9353 89
imp 9352 9354
imp 9355 89
imp 9341 9356
= 846 720
imp 9358 89
all 9359
imp 9360 89
= 59 896
imp 9362 89
all 9363
imp 9364 89
= 1 720
imp 1204 9366
imp 9365 9367
all 9368
imp 9369 89
imp 9361 9370
imp 9371 89
* 720 1
= 9373 69
imp 9374 89
all 9375
imp 9376 89
= 9373 17
imp 9378 89
all 9379
imp 9380 89
imp 9381 89
= 9373 5
imp 9383 89
all 9384
imp 9385 89
imp 9382 9386
imp 9377 9387
imp 9387 9377
imp 9389 89
imp 9388 9390
imp 9391 89
imp 9372 9392
all 9393
spec 1877 394 2691
spec 9394 1 9395
spec 9357 5 9396
mp 4342 9397 2691
mp 9323 2691 2691
intro 9399
intro 9400
mp 9326 9398 9401
intro 9402
dne 9403
= 1 1069
= 1071 3117
imp 9406 89
all 9407
imp 9408 89
+ 3122 1069
= 949 9410
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
imp 9409 9415
imp 9416 89
s 929
+ 9418 1
= 9419 951
imp 9420 89
all 9421
imp 9422 89
+ 957 929
= 956 9424
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
imp 9423 9429
imp 9430 89
= 1069 1
imp 3168 9432
imp 9431 9433
spec 3203 64 3258
spec 9434 17 9435
s 3749
+ 9437 1
= 9438 951
imp 9439 89
all 9440
imp 9441 89
+ 957 3749
= 956 9443
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
imp 9442 9448
imp 9449 89
imp 3314 9450
imp 3299 9451
imp 3284 9452
= 1071 3174
imp 9454 89
all 9455
imp 9456 89
+ 3180 1069
= 3179 9458
imp 9459 89
all 9460
imp 9461 89
imp 9462 89
imp 9457 9463
imp 9464 89
imp 3366 9465
imp 3351 9466
imp 3336 9467
all 9468
= 1071 3403
imp 9470 89
all 9471
imp 9472 89
+ 3408 1069
= 3210 9474
imp 9475 89
all 9476
imp 9477 89
imp 9478 89
imp 9473 9479
imp 9480 89
imp 3401 9481
imp 3219 9482
imp 3386 9483
all 9484
all 9485
spec 9486 127 2691
spec 9469 5 9487
spec 9453 1 9488
mp 3279 9489 2691
mp 3275 9490 2691
mp 3061 9491 2691
mp 9417 9436 9492
mp 3130 9493 2691
refl 64
law 9495
subst 9405 64 17 9494 9496
subst 9291 17 64 9497 2691
mp 9321 9404 9498
mp 9282 9499 2691
mp 4351 9317 9500
= 7 2097
imp 9502 89
all 9503
imp 9504 89
imp 9505 9307
imp 9506 89
imp 9507 89
all 9508
imp 9509 89
spec 9508 1 2691
mp 760 3879 2691
mp 3521 9512 3928
mp 2597 2691 9513
mp 9275 9514 2691
intro 9515
mp 9278 9511 9516
intro 9517
intro 9518
mp 9275 2691 2691
intro 9520
intro 9521
mp 9283 2691 9522
intro 9523
dne 9524
mp 9275 9519 9525
intro 9526
mp 760 2691 2691
intro 9528
intro 9529
mp 9283 2691 9530
intro 9531
dne 9532
mp 760 9527 9533
intro 9534
mp 9284 9535 2691
mp 9510 2691 9536
intro 9537
gen 9538
mp 9286 9501 9539
intro 9540
dne 9541
mp 9281 2691 9542
intro 9543
= 592 591
imp 9545 89
all 9546
imp 9547 89
= 3332 3048
imp 9549 89
all 9550
imp 9551 89
+ 3053 542
= 896 9553
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
imp 9552 9558
imp 9559 89
imp 9560 89
imp 9548 9561
imp 9562 89
spec 9279 127 2691
spec 107 313 2691
mp 9548 2691 9565
= 394 1
imp 4356 9567
imp 9567 4356
imp 9569 89
imp 9568 9570
= 542 1
imp 9291 9572
imp 9572 9291
imp 9574 89
imp 9573 9575
imp 9576 89
imp 1211 9577
imp 9341 9578
spec 1885 394 2691
spec 9579 1 9580
mp 4342 9581 2691
imp 3314 1211
imp 3284 9583
imp 3019 1211
imp 3567 9585
all 9586
spec 9587 127 2691
spec 9584 1 9588
mp 3279 9589 2691
mp 3061 9590 2691
mp 1211 9582 9591
mp 9568 2691 2691
intro 9593
intro 9594
mp 9571 9592 9595
intro 9596
dne 9597
mp 4356 9598 2691
refl 394
law 9600
subst 4336 394 1 9599 9601
subst 3314 1 394 9602 2691
mp 9560 9566 9603
intro 9604
mp 9563 9564 9605
intro 9606
mp 9281 2691 9607
intro 9608
mp 9282 9544 9609
intro 9610
dne 9611
mp 9281 2691 9612
intro 9613
gen 9614
mp 3063 3095 9615
intro 9616
dne 9617
mp 9260 2691 9618
intro 9619
gen 9620
mp 3004 3036 9621
intro 9622
dne 9623
intro 9624
intro 9625
gen 9626
intro 9627
intro 9628
gen 9629
mp 9210 9235 9630
mp 9170 9199 9631
intro 9632
intro 9633
intro 9634
intro 9635
intro 9636
intro 9637
gen 9638
gen 9639
gen 9640
gen 9641
gen 9642
gen 9643
gen 9644
mp 1945 9144 9645
intro 9646
mp 1208 2691 2691
intro 9648
intro 9649
mp 1210 2691 9650
intro 9651
dne 9652
spec 1207 5 9653
mp 944 9654 2691
mp 1202 9655 3715
intro 9656
mp 1879 2691 9657
subst 1154 5 1 2691 3717
intro 9659
mp 1808 9658 9660
intro 9661
intro 9662
intro 9663
gen 9664
gen 9665
mp 1886 9647 9666
intro 9667
imp 276 1154
imp 1154 276
imp 9670 89
imp 9669 9671
imp 527 1830
all 9673
imp 398 1203
imp 298 9675
all 9676
imp 3453 298
imp 298 3453
imp 9679 89
imp 9678 9680
imp 9681 89
imp 9677 9682
all 9683
spec 1856 5 2691
spec 9684 1 9685
spec 1854 17 9686
mp 4293 2691 2691
intro 9688
intro 9689
mp 4295 2691 9690
intro 9691
dne 9692
spec 4292 1 9693
mp 527 9694 2691
mp 1204 9695 2691
subst 527 1 127 9696 2691
mp 1645 2691 9697
intro 9698
dne 9699
intro 9700
intro 9701
gen 9702
mp 9674 9687 9703
mp 9669 2691 2691
intro 9705
intro 9706
mp 9672 9704 9707
intro 9708
dne 9709
mp 276 9710 2691
intro 9711
intro 9712
mp 1870 2691 9713
= 70 2591
spec 66 5 2691
spec 9715 1 9716
subst 5356 59 64 9717 5358
= 1620 69
imp 9719 89
all 9720
imp 9721 89
imp 5653 9722
all 6671
spec 279 17 2691
spec 9724 1 9725
spec 9723 5 9726
mp 1868 2691 2691
mp 1154 9727 9728
subst 4274 64 59 9718 9729
mp 276 2691 9730
intro 9731
= 1620 163
imp 9733 89
all 9734
imp 9735 89
imp 1645 9736
spec 9724 5 9725
spec 9737 1 9738
mp 272 9739 2691
mp 276 2691 9740
intro 9741
mp 1868 9732 9742
intro 9743
dne 9744
intro 9745
mp 1871 9714 9746
intro 9747
intro 9748
gen 9749
gen 9750
gen 9751
mp 1878 9668 9752
intro 9753
imp 1799 298
imp 298 1799
imp 9756 89
imp 9755 9757
* 127 142
= 59 9759
imp 9760 89
all 9761
imp 9762 89
imp 9763 446
imp 446 9763
imp 9765 89
imp 9764 9766
imp 9767 89
imp 9677 9768
imp 3453 527
imp 527 3453
imp 9771 89
imp 9770 9772
imp 9773 89
imp 1832 9774
all 9775
spec 1844 5 2691
spec 9776 17 9777
spec 9769 1 9778
mp 1848 9779 2691
mp 9755 2691 2691
intro 9781
intro 9782
mp 9758 9780 9783
intro 9784
dne 9785
spec 6526 5 6527
subst 944 69 1069 9787 2691
mp 1799 9786 9788
intro 9789
mp 1849 2691 9790
= 1 378
refl 69
law 9793
subst 9792 69 1069 9787 9794
imp 3905 3901
spec 279 1 2691
spec 278 5 9797
spec 9796 17 9798
mp 298 9799 2691
subst 944 1069 69 9795 9800
intro 9801
mp 1850 9791 9802
intro 9803
intro 9804
gen 9805
gen 9806
gen 9807
mp 1857 9754 9808
intro 9809
* 17 51
spec 53 17 2691
= 59 163
imp 9813 89
all 9814
imp 9815 89
imp 446 1471
imp 298 9817
all 9818
imp 9819 89
imp 1817 9820
imp 9821 89
imp 9822 89
imp 97 9823
imp 9824 89
= 55 127
imp 9826 89
all 9827
imp 9828 89
imp 527 1471
imp 446 9830
all 9831
imp 9832 89
imp 9829 9833
imp 9834 89
imp 9835 89
imp 1817 9836
imp 9837 89
= 59 751
imp 9839 89
all 9840
imp 9841 89
* 142 51
= 59 9843
imp 9844 89
all 9845
imp 9846 89
imp 9842 9847
imp 3453 9848
imp 9838 9849
= 55 142
imp 9851 89
all 9852
imp 9853 89
imp 398 1471
imp 527 9855
all 9856
imp 9857 89
imp 9854 9858
imp 9859 89
imp 9860 89
imp 9829 9861
imp 9862 89
= 59 9811
imp 9864 89
all 9865
imp 9866 89
imp 1795 9867
imp 1799 9868
imp 9863 9869
all 9870
imp 1777 527
imp 398 9872
all 9873
imp 9874 89
imp 1769 9875
imp 9876 89
imp 9877 89
imp 1773 9878
imp 9879 89
imp 1791 1799
imp 1795 9881
imp 9880 9882
all 9883
all 9884
spec 1806 1 2691
spec 1805 5 9886
spec 9885 51 9887
spec 9871 17 9888
spec 9850 1 9889
spec 1828 1 2691
spec 1827 5 9891
mp 1832 9892 2691
mp 9825 9890 9893
= 2591 70
spec 9814 17 2691
= 1 163
refl 70
law 9898
subst 9897 70 2591 6528 9899
mp 9895 9896 9900
intro 9901
mp 9816 9894 9902
mp 1836 9903 2691
subst 944 9811 17 9812 9904
intro 9905
mp 1837 2691 9906
imp 5375 5371
spec 278 17 9797
spec 9908 5 9909
mp 446 9910 2691
intro 9911
mp 1838 9907 9912
intro 9913
intro 9914
gen 9915
gen 9916
gen 9917
mp 1845 9810 9918
intro 9919
spec 97 5 2691
mp 1817 2691 9921
spec 97 1 2691
mp 97 2691 9923
spec 1809 1 2691
spec 1808 51 9925
spec 9673 1 2691
mp 446 9927 2691
mp 298 9928 2691
mp 1203 9926 9929
intro 9930
intro 9931
gen 9932
mp 1820 9924 9933
intro 9934
mp 1823 9922 9935
intro 9936
intro 9937
gen 9938
gen 9939
mp 1829 9920 9940
intro 9941
gen 9660
gen 9943
mp 1810 9942 9944
intro 9945
* 127 542
= 59 9947
imp 9948 89
all 9949
imp 9950 89
* 127 394
= 59 9952
imp 9953 89
all 9954
imp 9955 89
* 142 549
= 59 9957
imp 9958 89
all 9959
imp 9960 89
* 142 542
= 59 9962
imp 9963 89
all 9964
imp 9965 89
imp 9966 298
imp 9961 9967
all 9968
imp 9969 89
imp 9956 9970
imp 9971 89
imp 9972 89
imp 9951 9973
imp 9974 89
imp 9975 89
all 9976
* 394 720
= 59 9978
imp 9979 89
all 9980
imp 9981 89
imp 9982 1538
all 9983
imp 9984 89
imp 298 9985
imp 9986 89
imp 9987 89
imp 9961 9988
imp 9989 89
imp 9990 89
all 9991
imp 9992 89
* 5 142
spec 1749 9994 2691
spec 9993 3749 9995
= 70 9759
imp 9997 89
all 9998
imp 9999 89
= 268 9952
imp 10001 89
all 10002
imp 10003 89
= 268 9947
imp 10005 89
all 10006
imp 10007 89
mp 9972 2691 2691
intro 10009
intro 10010
mp 9974 2691 10011
intro 10012
dne 10013
mp 9969 2691 2691
intro 10015
intro 10016
mp 9971 10014 10017
intro 10018
dne 10019
spec 9968 17 10020
= 1787 1787
spec 10006 394 2691
refl 1787
law 10024
mp 10022 10023 10025
intro 10026
mp 10008 10021 10027
= 945 945
spec 10002 142 2691
refl 945
law 10031
mp 10029 10030 10032
intro 10033
mp 10004 10028 10034
* 142 394
= 268 10036
imp 10037 89
all 10038
imp 10039 89
= 70 10036
imp 10041 89
all 10042
imp 10043 89
imp 1154 4274
imp 1645 10045
all 5655
spec 1158 17 2691
spec 10047 5 10048
spec 10046 9759 10049
= 268 9962
imp 10051 89
all 10052
imp 10053 89
= 268 9957
imp 10055 89
all 10056
imp 10057 89
* 394 549
= 59 10059
imp 10060 89
all 10061
imp 10062 89
imp 10063 446
imp 9982 10064
= 70 9962
imp 10066 89
all 10067
imp 10068 89
all 10065
imp 10070 89
imp 10069 10071
= 70 9957
imp 10073 89
all 10074
imp 10075 89
imp 10072 89
imp 10077 89
imp 10076 10078
mp 10077 2691 2691
intro 10080
intro 10081
mp 10079 2691 10082
intro 10083
dne 10084
mp 10070 2691 2691
intro 10086
intro 10087
mp 10072 10085 10088
intro 10089
dne 10090
spec 10065 17 10091
mp 10058 10092 2691
mp 10054 10093 2691
mp 272 10050 10094
* 394 542
= 59 10096
imp 10097 89
all 10098
imp 10099 89
* 394 17
* 10101 1
= 10102 1586
imp 10103 89
all 10104
imp 10105 89
imp 944 10106
* 542 17
* 10108 1
* 542 5
= 10109 10110
imp 10111 89
all 10112
imp 10113 89
imp 944 10114
all 10115
spec 1758 127 2691
spec 10116 1 10117
spec 10107 142 10118
imp 4335 1777
imp 9334 10120
all 10121
imp 10122 89
imp 4383 10123
= 1588 549
imp 10125 89
all 10126
imp 10127 89
imp 10124 89
imp 10129 89
imp 10128 10130
mp 10129 2691 2691
intro 10132
intro 10133
mp 10131 2691 10134
intro 10135
dne 10136
mp 10122 2691 2691
intro 10138
intro 10139
mp 10124 10137 10140
intro 10141
dne 10142
spec 10121 1 10143
* 761 1
= 10145 9957
imp 10146 89
all 10147
imp 10148 89
imp 10106 944
imp 3951 10150
= 394 0
imp 10152 89
imp 10114 944
imp 10153 10154
all 10155
spec 1764 127 2691
spec 10156 1 10157
spec 10151 542 10158
mp 2584 10159 2691
= 1 761
subst 10161 268 5 2691 7094
mp 10076 2691 2691
intro 10163
intro 10164
mp 10079 2691 10165
intro 10166
dne 10167
subst 9982 5 268 10162 10168
mp 10149 10160 10169
mp 4335 10144 10170
= 10145 9962
imp 10172 89
all 10173
imp 10174 89
spec 10151 394 10158
mp 2584 10176 2691
mp 10069 2691 2691
intro 10178
intro 10179
mp 10072 10085 10180
intro 10181
dne 10182
subst 10063 5 268 10162 10183
mp 10175 10177 10184
mp 1777 10171 10185
mp 398 10119 10186
subst 10100 268 5 2691 10187
mp 10044 10095 10188
mp 10040 2691 10189
intro 10190
gen 10191
mp 1153 10035 10192
intro 10193
dne 10194
mp 10000 2691 10195
intro 10196
gen 10197
mp 9977 9996 10198
intro 10199
dne 10200
mp 1799 2691 10201
intro 10202
= 1 929
= 2532 0
spec 49 17 2691
subst 10205 0 5 5304 10206
refl 1069
law 10208
subst 10204 1069 0 10207 10209
subst 944 0 1069 10210 5471
mp 1799 2691 10211
intro 10212
mp 1340 10203 10213
intro 10214
dne 10215
intro 10216
intro 10217
intro 10218
gen 10219
gen 10220
gen 10221
gen 10222
gen 10223
mp 1807 9946 10224
intro 10225
spec 270 1 2691
= 142 208
imp 10228 89
all 10229
spec 213 127 2691
mp 2584 10231 2691
= 163 17
* 163 208
= 10234 235
* 161 208
* 127 208
= 10236 10237
= 161 127
imp 10238 10239
* 394 127
* 10241 208
= 10242 236
= 10241 5
imp 10243 10244
all 10245
spec 244 163 2691
spec 10246 17 10247
spec 10240 1 10248
* 161 1
= 10250 268
* 161 394
= 10252 1
* 751 5
* 394 142
* 10255 17
= 10256 1
spec 6518 17 6519
subst 10257 161 945 10258 2691
* 5 9759
= 1 10256
* 9759 5
* 10036 17
= 10263 1
* 127 9994
* 142 1787
= 10266 1
* 3749 142
* 945 1
* 17 1620
= 10269 10270
* 163 1
* 127 59
= 10272 10273
all 10274
spec 86 5 2691
spec 10275 127 10276
spec 10271 142 10277
* 163 142
= 10252 4216
= 1620 4174
spec 66 127 2691
spec 10281 5 10282
refl 10279
law 10284
subst 10280 163 3749 10283 10285
= 1 10252
* 142 70
= 10250 10288
* 1586 1
* 394 59
= 10290 10291
all 10292
spec 86 127 2691
spec 10293 5 10294
spec 10289 142 10295
subst 10287 10279 10265 10296 10285
subst 10267 10279 10268 10286 10297
subst 10267 10268 10260 10278 10298
* 127 761
* 142 10101
= 10301 1620
spec 6518 5 6519
refl 10300
law 10304
subst 10302 761 9994 10303 10305
* 10036 1
* 142 1588
= 10307 10308
spec 10293 142 10294
spec 10309 5 10310
subst 10264 10300 10265 10306 10311
subst 10264 10265 10260 10299 10312
= 10256 2591
spec 6518 127 6519
refl 10254
law 10316
subst 10314 751 9759 10315 10317
subst 10257 10262 10260 10313 10318
subst 10261 10254 10260 10319 10317
subst 10253 10268 10260 10278 10286
subst 10253 10260 10254 10320 10321
subst 10253 10254 945 10259 10322
subst 10251 142 208 2691 10323
mp 10235 10249 10324
mp 10233 2691 10325
intro 10326
gen 10327
mp 10230 10232 10328
intro 10329
dne 10330
mp 839 10227 10331
intro 10332
mp 272 2691 10333
intro 10334
gen 10335
mp 1754 2691 10336
intro 10337
dne 10338
intro 10339
intro 10340
gen 10341
gen 10342
gen 10343
mp 1765 10226 10344
intro 10345
* 751 1
= 10347 161
imp 10348 89
all 10349
imp 10350 89
spec 10349 1 2691
= 10254 1
* 127 70
* 142 163
= 10355 1620
refl 10354
law 10357
subst 10356 70 5 2691 10358
* 1 929
= 1 10355
= 10355 1
* 127 2591
* 142 3749
= 10364 1
* 1 378
* 5 751
= 10367 59
spec 10281 17 10282
refl 10366
law 10370
subst 10368 378 929 10369 10371
* 2532 17
* 9994 1
* 5 1620
= 10374 10375
spec 86 1 2691
spec 85 127 10377
spec 10376 17 10378
* 268 17
* 761 127
= 10381 2532
spec 10281 1 10282
refl 10380
law 10384
subst 10382 268 2532 10383 10385
= 1 10381
* 142 59
= 10145 10388
spec 10293 1 10294
spec 10389 17 10390
subst 10387 10380 10363 10391 10385
subst 10365 10380 10373 10386 10392
subst 10365 10373 10366 10379 10393
subst 10365 10366 10360 10372 10394
subst 10356 70 2591 6528 10358
subst 10362 10363 10360 10395 10396
subst 10361 10354 10360 10397 10358
* 929 1
= 10262 1
* 17 2532
= 10265 1
* 2591 127
* 3749 1
* 5 268
= 10404 10405
spec 85 17 10377
spec 10406 127 10407
* 70 127
= 10279 4174
refl 10409
law 10411
subst 10410 70 2591 6528 10412
= 1 10279
all 10389
spec 86 17 2691
spec 10415 1 10416
spec 10274 127 10417
subst 10414 10409 10401 10418 10412
subst 10402 10409 10403 10413 10419
subst 10402 10403 10360 10408 10420
* 17 268
= 10300 268
refl 10422
law 10424
subst 10423 268 2532 10383 10425
* 9759 1
* 127 1620
= 10427 10428
spec 10415 127 10416
spec 10429 1 10430
subst 10400 10422 10401 10426 10431
subst 10400 10401 10360 10421 10432
= 10254 64
refl 1751
law 10435
subst 10434 378 929 10369 10436
subst 10353 10399 10360 10433 10437
subst 10353 10360 10354 10398 10438
subst 10353 10354 163 10359 10439
mp 1752 10352 10440
intro 10441
mp 10351 2691 10442
intro 10443
gen 10444
mp 943 2691 10445
intro 10446
dne 10447
intro 10448
gen 10449
gen 10450
gen 10451
mp 1759 10346 10452
intro 10453
imp 398 1538
all 10455
imp 10456 89
imp 298 10457
imp 10458 89
imp 10459 89
imp 527 10460
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
imp 2729 10465
= 25 142
imp 10467 89
all 10468
imp 10469 89
imp 10470 1744
all 10471
spec 1747 5 2691
spec 10472 5 10473
spec 10466 1 10474
mp 3656 10475 3691
gen 10476
gen 10477
mp 1750 10454 10478
intro 10479
= 25 313
imp 10481 89
all 10482
imp 10483 89
imp 10484 1744
all 10485
all 10486
imp 1747 10487
all 10488
= 25 0
imp 10490 89
all 10491
imp 10492 89
imp 10493 1744
all 10494
all 10495
ind 1747
imp 446 1482
all 10498
imp 10499 89
imp 92 10500
imp 10501 89
imp 10502 89
imp 298 10503
imp 10504 89
spec 1742 1 2691
imp 446 446
imp 298 10507
all 10508
imp 10509 89
imp 1427 10510
imp 10511 89
imp 10512 89
imp 944 10513
imp 10514 89
spec 1480 5 2691
mp 10493 10516 2691
subst 1399 5 0 10517 3712
spec 1490 1 2691
subst 10515 0 5 10518 10519
mp 10505 10506 10520
intro 10521
intro 10522
gen 10523
gen 10524
mp 10496 10497 10525
imp 780 1205
= 1503 17
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
imp 453 10532
imp 10533 89
imp 523 10534
imp 10535 89
imp 10527 10536
imp 10537 89
imp 10538 89
all 10539
spec 1536 1 2691
spec 1535 5 10541
imp 1735 89
all 10543
imp 10544 89
imp 1671 89
all 10546
imp 2754 1744
= 25 542
imp 10549 89
all 10550
imp 10551 89
imp 10552 1744
all 10553
spec 10554 1 2691
spec 10548 17 10555
spec 282 1 2691
spec 281 127 10557
= 128 591
imp 10559 89
all 10560
imp 10561 89
spec 5466 313 5467
mp 10535 2691 2691
intro 10564
intro 10565
mp 10537 2691 10566
intro 10567
dne 10568
mp 780 2691 3855
intro 10570
mp 3841 3848 10571
mp 523 10569 10572
mp 453 2691 2691
intro 10574
intro 10575
mp 10533 10573 10576
intro 10577
dne 10578
mp 453 10563 10579
mp 10562 10580 2691
mp 9239 10558 10581
mp 393 10556 10582
imp 1777 1655
all 10584
imp 10585 89
imp 527 10586
imp 10587 89
imp 10588 89
imp 398 10589
imp 10590 89
imp 10591 89
all 10592
imp 10593 89
spec 10592 1 2691
= 17 127
imp 3950 10596
+ 1588 127
= 10598 142
imp 10599 89
all 10600
imp 10601 89
imp 10602 89
imp 750 10603
imp 10604 89
imp 5665 10605
imp 10606 89
imp 10597 10607
imp 10608 89
imp 1777 298
imp 527 10610
all 10611
imp 10612 89
imp 398 10613
imp 10614 89
imp 10615 89
imp 446 10616
imp 10617 89
imp 10618 10591
imp 10609 10619
= 5 142
imp 10152 10621
= 246 542
imp 10623 89
all 10624
imp 10625 89
+ 4343 17
= 10627 394
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
imp 713 10632
imp 10633 89
imp 10626 10634
imp 10635 89
imp 10622 10636
imp 10637 89
imp 4335 298
imp 446 10639
all 10640
imp 10641 89
imp 1777 10642
imp 10643 89
imp 10644 89
imp 298 10645
imp 10646 89
imp 4335 10610
all 10648
imp 10649 89
imp 398 10650
imp 10651 89
imp 10652 89
imp 1777 10653
imp 10654 89
imp 10647 10655
imp 10638 10656
all 10657
= 542 0
imp 10659 1714
= 246 549
imp 10661 89
all 10662
imp 10663 89
+ 9287 17
= 10665 127
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
imp 2214 10670
imp 10671 89
imp 10664 10672
imp 10673 89
imp 10660 10674
imp 10675 89
imp 9334 298
imp 446 10677
all 10678
imp 10679 89
imp 4335 10680
imp 10681 89
imp 10682 89
imp 298 10683
imp 10684 89
imp 9334 1547
all 10686
imp 10687 89
imp 446 10688
imp 10689 89
imp 10690 89
imp 4335 10691
imp 10692 89
imp 10685 10693
imp 10676 10694
all 10695
all 10696
spec 1740 127 2691
spec 10697 17 10698
spec 10658 5 10699
spec 10620 1 10700
mp 1727 10701 2691
mp 1671 10702 2691
mp 1735 10595 10703
intro 10704
mp 10594 2691 10705
intro 10706
gen 10707
mp 10547 10583 10708
intro 10709
dne 10710
mp 10545 2691 10711
intro 10712
gen 10713
mp 10540 10542 10714
intro 10715
dne 10716
mp 1744 2691 10717
intro 10718
subst 10515 0 5 5304 10519
mp 10505 10506 10720
intro 10721
mp 1744 2691 10722
intro 10723
mp 1340 10719 10724
intro 10725
dne 10726
intro 10727
gen 10728
gen 10729
intro 10730
gen 10731
mp 10489 10526 10732
mp 1748 10480 10733
intro 10734
imp 398 10610
all 10736
imp 10737 89
imp 398 10738
imp 10739 89
imp 10740 89
imp 527 10741
imp 10742 89
imp 10743 10591
imp 1777 1538
all 10745
imp 10746 89
imp 298 10747
imp 10748 89
imp 10749 89
imp 398 10750
imp 10751 89
imp 446 10610
all 10753
imp 10754 89
imp 398 10755
imp 10756 89
imp 10757 89
imp 298 10758
imp 10759 89
imp 10752 10760
all 10761
spec 1558 17 2691
spec 10762 127 10763
spec 10744 1 10764
+ 142 1588
= 1597 10766
imp 10767 89
all 10768
imp 10769 89
imp 10770 89
all 10771
imp 10772 89
+ 142 10110
+ 394 4343
= 10774 10775
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 10618 10743
imp 10782 10783
* 549 5
+ 394 10785
+ 127 9287
= 10786 10787
imp 10788 89
all 10789
imp 10790 89
imp 10791 89
all 10792
imp 10793 89
imp 398 10639
all 10795
imp 10796 89
imp 1777 10797
imp 10798 89
imp 10799 89
imp 527 10800
imp 10801 89
imp 10802 10647
imp 10794 10803
all 10804
* 720 5
+ 142 10806
+ 127 9373
= 10807 10808
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
all 10813
imp 10814 89
imp 527 10677
all 10816
imp 10817 89
imp 4335 10818
imp 10819 89
imp 10820 89
imp 446 10821
imp 10822 89
imp 10823 10685
imp 10815 10824
all 10825
all 10826
spec 1676 127 2691
spec 10827 5 10828
spec 10805 17 10829
spec 10784 1 10830
imp 3950 1501
+ 1588 5
= 10833 142
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
imp 760 10838
imp 10839 89
imp 5665 10840
imp 10841 89
imp 10832 10842
imp 10843 89
+ 17 10110
= 10845 10775
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
imp 10844 10852
imp 781 4290
= 1521 394
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
imp 409 10859
imp 10860 89
imp 255 10861
imp 10862 89
imp 10854 10863
imp 10864 89
+ 542 268
= 1574 10866
imp 10867 89
all 10868
imp 10869 89
imp 10870 89
all 10871
imp 10872 89
imp 10865 10873
all 10874
spec 1711 17 2691
spec 10875 127 10876
spec 10853 5 10877
mp 1727 10878 2691
mp 10773 10831 10879
mp 1671 10880 2691
mp 1663 10765 10881
intro 10882
intro 10883
gen 10884
gen 10885
gen 10886
gen 10887
mp 1741 10735 10888
intro 10889
imp 811 89
all 10891
= 818 394
imp 10893 89
imp 453 10894
imp 10895 89
imp 10896 89
all 10897
imp 10898 89
imp 255 10899
imp 10900 89
imp 1678 10901
imp 10902 89
imp 10903 89
all 10904
imp 10905 89
spec 1686 17 2691
spec 10906 5 10907
+ 394 1620
= 1619 10909
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
spec 10914 1 2691
+ 5 70
* 17 0
+ 127 10919
= 10918 10920
spec 1703 0 2691
= 1574 1
+ 163 17
= 10924 1
* 127 0
+ 142 10926
= 1 10927
= 10927 1
+ 127 0
add0 127
law 10931
= 10927 143
mul0 17
law 10934
refl 10920
law 10936
subst 10933 10919 0 10935 10937
subst 10929 10930 127 10932 10938
subst 10928 10920 127 10939 10937
= 5 127
imp 780 10941
+ 268 17
= 10943 142
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
imp 2064 10948
imp 10949 89
imp 523 10950
imp 10951 89
imp 10942 10952
imp 10953 89
imp 1713 781
= 162 394
imp 10956 89
imp 760 10957
imp 10958 89
imp 10959 89
all 10960
imp 10961 89
imp 389 10962
imp 10963 89
imp 10955 10964
imp 10965 89
imp 1713 4290
+ 1620 5
= 10968 394
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
imp 786 10973
imp 10974 89
imp 389 10975
imp 10976 89
imp 10967 10977
imp 10978 89
imp 10979 801
imp 10966 10980
imp 3950 781
+ 10101 1
= 10983 542
imp 10984 89
imp 3040 10985
imp 10986 89
imp 10987 89
all 10988
imp 10989 89
imp 5665 10990
imp 10991 89
imp 10982 10992
imp 10993 89
imp 3950 4301
= 10833 542
imp 10996 89
all 10997
imp 10998 89
imp 10999 89
imp 760 11000
imp 11001 89
imp 5665 11002
imp 11003 89
imp 10995 11004
imp 11005 89
imp 11006 763
imp 10994 11007
all 11008
= 787 549
imp 11010 89
imp 786 11011
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
imp 523 11016
imp 11017 89
imp 782 11018
imp 11019 89
imp 780 4336
= 1503 549
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
imp 453 11026
imp 11027 89
imp 523 11028
imp 11029 89
imp 11021 11030
imp 11031 89
= 818 542
imp 11032 11033
imp 11020 11034
all 11035
all 11036
spec 1699 127 2691
spec 11037 17 11038
spec 11009 1 11039
spec 10981 5 11040
mp 811 11041 2691
mp 10954 11042 2691
subst 10925 127 10920 10940 11043
+ 2591 5
= 1 10924
= 10924 42
refl 1521
law 11048
subst 11047 70 2591 6528 11049
subst 11046 1521 11045 11050 11049
+ 5 2591
spec 6459 2591 6460
= 1574 25
refl 10918
law 11055
subst 11054 70 2591 6528 11056
subst 10923 11052 11045 11053 11057
subst 10923 11045 1521 11051 11058
subst 10923 1521 10920 11044 11059
mp 10921 10922 11060
intro 11061
mp 1705 10917 11062
intro 11063
mp 10916 2691 11064
intro 11065
gen 11066
mp 10892 10908 11067
intro 11068
dne 11069
intro 11070
gen 11071
gen 11072
gen 11073
mp 1712 10890 11074
intro 11075
imp 1713 780
+ 751 1
= 11078 394
imp 11079 89
imp 760 11080
imp 11081 89
imp 11082 89
all 11083
imp 11084 89
imp 389 11085
imp 11086 89
imp 11077 11087
imp 11088 89
imp 10979 791
imp 11089 11090
imp 389 11091
imp 11006 766
imp 10994 11093
imp 5665 11094
all 11095
imp 11033 89
imp 453 11097
imp 11098 89
imp 11032 11099
imp 11020 11100
imp 523 11101
all 11102
all 11103
spec 1693 127 2691
spec 11104 17 11105
spec 11096 5 11106
spec 11092 1 11107
mp 523 11108 10572
mp 798 11109 2691
mp 1514 11110 2691
mp 819 2691 2691
intro 11112
intro 11113
mp 821 11111 11114
intro 11115
dne 11116
mp 819 2691 11117
intro 11118
= 475 1
mp 1502 2691 2691
intro 11121
intro 11122
mp 1513 2691 11123
intro 11124
dne 11125
mp 780 11126 2691
spec 3 1 2691
= 475 13
= 378 1
* 0 5
spec 49 5 2691
= 378 2591
subst 11133 17 0 2691 9794
subst 11130 11131 0 11132 11134
refl 818
law 11136
subst 11129 69 0 11135 11137
subst 11120 2 1 11128 11138
subst 11120 1 127 11127 11139
mp 819 2691 11140
intro 11141
mp 1760 11119 11142
intro 11143
dne 11144
intro 11145
intro 11146
gen 11147
gen 11148
gen 11149
gen 11150
mp 1700 11076 11151
intro 11152
mp 795 2691 2691
intro 11154
intro 11155
mp 797 2691 11156
intro 11157
dne 11158
mp 523 11159 2691
= 475 142
imp 11161 89
imp 1097 11162
imp 11163 89
= 1716 394
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
imp 1097 11169
imp 11170 89
imp 750 11166
imp 11172 89
+ 10255 1
= 11174 542
imp 11175 89
imp 3040 11176
imp 11177 89
imp 1714 89
imp 5112 11179
+ 751 5
= 11181 394
imp 11182 89
imp 541 11183
imp 11184 89
+ 10255 17
= 11186 542
imp 11187 89
imp 895 11188
imp 11189 89
+ 1586 1
= 11191 542
imp 11192 89
imp 3040 11193
imp 11194 89
= 142 5
imp 11196 769
imp 11197 89
imp 11195 11198
imp 11190 11199
* 542 394
+ 11201 127
= 11202 549
imp 11203 89
imp 3279 11204
imp 11205 89
+ 10110 1
= 11207 549
imp 11208 89
imp 3099 11209
imp 11210 89
= 394 5
imp 5112 89
imp 11212 11213
imp 11214 89
imp 11211 11215
imp 11206 11216
all 11217
* 549 542
+ 11219 17
= 11220 720
imp 11221 89
imp 4827 11222
imp 11223 89
+ 10785 1
= 11225 720
imp 11226 89
imp 3109 11227
imp 11228 89
= 542 5
imp 11230 769
imp 11231 89
imp 11229 11232
imp 11224 11233
all 11234
all 11235
* 720 127
+ 11237 17
= 11238 896
imp 11239 89
imp 8236 11240
imp 11241 89
+ 10806 1
= 11243 896
imp 11244 89
imp 3465 11245
imp 11246 89
imp 11247 771
imp 11242 11248
all 11249
all 11250
all 11251
= 752 903
imp 11253 89
imp 750 11254
imp 11255 89
= 762 903
imp 11257 89
imp 760 11258
imp 11259 89
imp 11260 771
imp 11256 11261
all 11262
all 11263
all 11264
all 11265
spec 778 394 2691
spec 11266 142 11267
spec 11252 127 11268
spec 11236 5 11269
spec 11218 1 11270
spec 11200 17 11271
mp 11185 11272 2691
mp 11173 11273 2691
mp 1714 2691 2691
intro 11275
intro 11276
mp 11180 11274 11277
intro 11278
dne 11279
subst 11178 5 17 11280 2691
intro 11281
mp 750 2691 2691
mp 11165 11283 2691
intro 11284
mp 11173 11282 11285
mp 756 2691 11286
intro 11287
gen 11288
mp 11167 2691 11289
intro 11290
dne 11291
intro 11292
mp 11168 2691 2691
intro 11294
intro 11295
mp 11170 2691 11296
intro 11297
dne 11298
mp 11168 11293 11299
intro 11300
mp 1097 2691 2691
intro 11302
intro 11303
mp 11170 2691 11304
intro 11305
dne 11306
mp 1097 11301 11307
intro 11308
imp 1713 10621
imp 389 11171
imp 11311 89
imp 11310 11312
mp 11311 2691 2691
intro 11314
intro 11315
mp 11313 2691 11316
intro 11317
dne 11318
mp 389 11319 2691
mp 11171 11309 11320
intro 11321
mp 788 2691 2691
intro 11323
intro 11324
mp 790 2691 11325
intro 11326
dne 11327
mp 788 11322 11328
intro 11329
mp 786 2691 2691
intro 11331
intro 11332
mp 790 2691 11333
intro 11334
dne 11335
mp 786 11330 11336
intro 11337
mp 791 11338 2691
mp 11164 2691 11339
intro 11340
gen 11341
mp 793 11160 11342
intro 11343
dne 11344
intro 11345
intro 11346
intro 11347
gen 11348
gen 11349
gen 11350
gen 11351
mp 1694 11153 11352
intro 11353
= 818 142
imp 11355 89
imp 453 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
imp 11361 89
all 11362
imp 11363 89
imp 259 11364
spec 1499 5 2691
spec 11365 1 11366
mp 259 11367 5229
imp 10892 89
imp 1713 206
imp 766 89
all 11371
imp 11372 89
imp 389 11373
imp 11374 89
imp 11370 11375
imp 11376 89
imp 11377 89
all 11378
imp 11379 89
spec 11378 5 2691
imp 791 11089
imp 766 10994
all 11383
imp 11099 11020
all 11385
all 11386
spec 826 127 2691
spec 11387 17 11388
spec 11384 5 11389
spec 11382 1 11390
mp 822 11391 2691
mp 798 11381 11392
intro 11393
mp 11380 2691 11394
intro 11395
gen 11396
mp 1493 2691 11397
intro 11398
dne 11399
mp 11369 2691 11400
intro 11401
gen 11402
mp 1496 11368 11403
intro 11404
dne 11405
mp 1685 2691 11406
intro 11407
= 0 0
imp 206 11409
* 5 0
+ 11411 1
= 11412 17
imp 11413 89
imp 409 11414
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
imp 259 11419
imp 11420 89
imp 11410 11421
imp 11422 89
spec 1683 0 2691
intro 3830
mp 11410 2691 11425
dne 5288
intro 11427
mp 11420 11426 11428
intro 11429
mp 11423 11424 11430
intro 11431
mp 1685 2691 11432
intro 11433
mp 207 11408 11434
intro 11435
dne 11436
gen 11437
gen 11438
mp 1687 11354 11439
intro 11440
+ 127 69
+ 0 70
= 11442 11443
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
spec 1584 1 2691
spec 1583 5 11451
+ 142 69
= 11453 11443
imp 11454 89
all 11455
imp 11456 89
imp 11457 89
all 11458
imp 11459 89
+ 142 70
= 11442 11461
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
+ 142 163
+ 394 268
= 11469 11470
imp 11471 89
all 11472
imp 11473 89
imp 11474 89
all 11475
imp 11476 89
+ 394 163
+ 17 268
= 11478 11479
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
= 11469 11479
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
imp 11486 11493
imp 11477 11494
+ 394 761
= 11496 1630
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
all 11501
imp 11502 89
= 11496 1621
imp 11504 89
all 11505
imp 11506 89
imp 11507 89
all 11508
imp 11509 89
imp 1628 11510
imp 11503 11511
all 11512
spec 1617 1 2691
spec 1616 5 11514
spec 11513 17 11515
spec 11495 0 11516
+ 127 70
= 11453 11518
imp 11519 89
all 11520
imp 11521 89
imp 11522 89
all 11523
imp 11524 89
= 1574 11470
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
all 11530
imp 11531 89
imp 11486 11532
spec 1640 1 2691
spec 1639 17 11534
spec 11533 5 11535
= 70 394
imp 11537 89
all 11538
imp 11539 89
+ 394 10110
+ 17 4343
= 11541 11542
imp 11543 89
all 11544
imp 11545 89
imp 11546 89
all 11547
imp 11548 89
imp 11549 11486
imp 11540 11550
= 268 542
imp 11552 89
all 11553
imp 11554 89
+ 127 10785
+ 17 9287
= 11556 11557
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 11564 1628
imp 11555 11565
all 11566
spec 1650 1 2691
spec 1649 127 11568
spec 11567 17 11569
spec 11551 5 11570
mp 1660 2691 2691
intro 11572
intro 11573
mp 1662 2691 11574
intro 11575
dne 11576
mp 527 2691 2691
intro 11578
intro 11579
mp 1659 11577 11580
intro 11581
dne 11582
mp 527 11571 11583
mp 1596 11584 2691
mp 11525 11536 11585
mp 11468 11517 11586
spec 1653 1 2691
spec 1652 17 11588
mp 446 2691 2691
intro 11590
intro 11591
mp 1662 2691 11592
intro 11593
dne 11594
mp 446 11589 11595
mp 11460 11587 11596
mp 11450 11452 11597
mp 298 2691 11598
mp 527 2691 11583
imp 1777 446
imp 398 11601
all 11602
imp 11603 89
imp 11540 11604
imp 11605 89
imp 11606 89
imp 5375 11607
mp 11606 2691 2691
intro 11609
intro 11610
mp 11608 2691 11611
intro 11612
dne 11613
mp 11603 2691 2691
intro 11615
intro 11616
mp 11605 11614 11617
intro 11618
dne 11619
spec 11602 1 11620
+ 394 69
= 11622 11443
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
spec 1583 127 11451
= 11622 11461
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
+ 542 163
= 11638 11470
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
= 11638 11479
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
imp 11486 11652
imp 11645 11653
+ 549 761
= 11655 1630
imp 11656 89
all 11657
imp 11658 89
imp 11659 89
all 11660
imp 11661 89
= 11655 1621
imp 11663 89
all 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
imp 1628 11669
imp 11662 11670
all 11671
spec 1616 127 11514
spec 11672 17 11673
spec 11654 0 11674
+ 394 70
= 11453 11676
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
spec 11533 127 11535
= 10786 11557
imp 11685 89
all 11686
imp 11687 89
imp 11688 89
all 11689
imp 11690 89
imp 11691 11486
imp 3995 11692
+ 127 10806
+ 17 9373
= 11694 11695
imp 11696 89
all 11697
imp 11698 89
imp 11699 89
all 11700
imp 11701 89
imp 11702 1628
imp 4031 11703
all 11704
spec 1649 142 11568
spec 11705 17 11706
spec 11693 127 11707
mp 398 11708 2691
+ 142 4343
= 11541 11710
imp 11711 89
all 11712
imp 11713 89
imp 11714 89
all 11715
imp 11716 89
+ 542 10785
= 11718 11557
imp 11719 89
all 11720
imp 11721 89
imp 11722 89
all 11723
imp 11724 89
+ 17 10785
+ 542 9287
= 11726 11727
imp 11728 89
all 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 11725 11734
+ 17 10806
= 11736 10808
imp 11737 89
all 11738
imp 11739 89
imp 11740 89
all 11741
imp 11742 89
imp 11702 11743
all 11744
spec 1640 142 2691
spec 11745 127 11746
spec 11735 17 11747
mp 11717 11748 2691
mp 10782 11709 11749
mp 11683 11684 11750
mp 11637 11675 11751
mp 446 11589 2691
mp 11460 11752 11753
mp 11629 11630 11754
mp 527 11621 11755
mp 398 11756 2691
intro 11757
intro 11758
gen 11759
mp 1665 11600 11760
intro 11761
mp 1668 11599 11762
intro 11763
intro 11764
intro 11765
gen 11766
gen 11767
gen 11768
gen 11769
mp 1677 11441 11770
intro 11771
+ 0 1620
= 1619 11773
imp 11774 89
all 11775
imp 11776 89
imp 11777 89
all 11778
imp 11779 89
+ 17 10926
= 11781 1575
imp 11782 89
all 11783
imp 11784 89
spec 11778 0 2691
+ 5 10919
= 11787 11443
spec 11783 1 2691
= 11781 1
= 163 1
+ 0 163
= 1 11792
= 11792 1
+ 0 2591
spec 3 2591 2691
= 11792 2
refl 11443
law 11798
subst 11797 70 2591 6528 11799
subst 11794 11795 2591 11796 11800
subst 11793 11443 2591 11801 11799
subst 11791 2591 11443 11802 6528
subst 9897 70 5 2691 9899
subst 768 70 11443 11803 11804
= 11781 25
refl 11787
law 11807
subst 11806 10919 0 10935 11808
subst 11790 6464 5 6469 11809
subst 11790 5 11443 11805 11810
mp 11788 11789 11811
intro 11812
mp 11785 11786 11813
intro 11814
mp 11780 2691 11815
intro 11816
gen 11817
mp 943 2691 11818
intro 11819
dne 11820
intro 11821
gen 11822
gen 11823
mp 1654 11772 11824
intro 11825
+ 127 4343
= 10774 11827
imp 11828 89
all 11829
imp 11830 89
imp 11831 89
all 11832
imp 11833 89
+ 142 9287
= 10786 11835
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
+ 542 10806
+ 394 9373
= 11843 11844
imp 11845 89
all 11846
imp 11847 89
imp 11848 89
all 11849
imp 11850 89
* 549 378
+ 394 11852
= 11853 11835
imp 11854 89
all 11855
imp 11856 89
spec 11849 69 2691
* 542 69
+ 142 11859
* 542 70
+ 127 11861
= 11860 11862
spec 11855 70 2691
= 11853 1
* 10108 5
+ 142 11866
* 549 127
* 11868 17
+ 394 11869
= 11870 1
+ 394 10108
= 11872 1
= 10774 1
+ 127 10109
* 11868 5
+ 142 11876
= 11877 1
* 17 542
* 1 11879
+ 11880 127
* 549 163
+ 142 11882
= 1 11883
= 11883 1
+ 127 11880
spec 6393 11880 6394
= 11883 143
= 11882 1
* 542 2591
* 549 3749
= 11891 1
* 1 10108
* 5 11868
= 11894 59
* 1 549
= 9287 11896
spec 66 542 2691
spec 11897 17 11898
refl 11893
law 11900
subst 11895 10108 11879 11899 11901
* 4253 17
* 2472 1
* 5 9287
= 11904 11905
spec 85 542 10377
spec 11906 17 11907
* 4343 17
* 10785 127
= 11910 2532
spec 11897 1 11898
refl 11909
law 11913
subst 11911 4343 4253 11912 11914
= 1 11910
* 10785 1
* 549 59
= 11917 11918
* 10806 1
* 720 59
= 11920 11921
all 11922
spec 86 542 2691
spec 11923 1 11924
spec 11919 17 11925
subst 11916 11909 11890 11926 11914
subst 11892 11909 11903 11915 11927
subst 11892 11903 11893 11908 11928
subst 11892 11893 11880 11902 11929
= 11882 9287
refl 11861
law 11932
subst 11931 70 2591 6528 11933
subst 11889 11890 11880 11930 11934
refl 11862
law 11936
subst 11888 11861 11880 11935 11937
subst 11885 11886 11881 11887 11938
subst 11884 11862 11881 11939 11937
= 11877 143
= 11876 1
* 11879 1
* 127 549
* 11944 5
= 11945 1
* 17 4253
* 127 2472
= 11948 1
* 2591 542
spec 10406 542 10407
* 70 542
* 163 549
= 11953 11896
refl 11952
law 11955
subst 11954 70 2591 6528 11956
= 1 11953
spec 10274 542 10417
subst 11958 11952 11947 11959 11956
subst 11949 11952 11950 11957 11960
subst 11949 11950 11880 11951 11961
* 17 4343
* 127 10785
= 11964 268
refl 11963
law 11966
subst 11965 4343 4253 11912 11967
* 11944 1
* 127 9287
= 11969 11970
spec 10415 542 10416
spec 11971 1 11972
subst 11946 11963 11947 11968 11973
subst 11946 11947 11880 11962 11974
= 11876 64
refl 10109
law 11977
subst 11976 10108 11879 11899 11978
subst 11942 11943 11880 11975 11979
refl 11875
law 11981
subst 11941 10109 11880 11980 11982
subst 11878 11886 11881 11887 11983
subst 11878 11881 11862 11940 11984
+ 142 64
= 10774 11986
= 1 11868
refl 10108
law 11989
subst 11988 10108 394 2691 11990
refl 1589
law 11992
subst 11987 394 10108 11991 11993
subst 11874 11875 11862 11985 11994
subst 11873 1589 11862 11995 2691
+ 394 2591
= 11870 11997
refl 11867
law 11999
subst 11998 10108 394 2691 12000
subst 11871 1587 11862 11996 12001
* 5 11879
+ 12003 142
= 1 11870
+ 142 12003
spec 6586 12003 6587
= 11870 3494
= 11869 1
* 11879 5
* 11944 17
= 12011 1
* 17 2439
* 17 549
* 127 12014
= 12015 1
* 1069 542
= 10399 10422
spec 10275 17 10276
spec 12018 542 12019
* 69 542
* 378 549
= 12022 11896
refl 12021
law 12024
subst 12023 69 1069 9787 12025
= 1 12022
= 1751 10354
spec 10415 5 10416
spec 12028 542 12029
subst 12027 12021 12013 12030 12025
subst 12016 12021 12017 12026 12031
subst 12016 12017 12003 12020 12032
* 17 10110
* 549 17
* 127 12035
= 12036 268
spec 11897 5 11898
refl 12034
law 12039
subst 12037 10110 2439 12038 12040
spec 11971 5 11972
subst 12012 12034 12013 12041 12042
subst 12012 12013 12003 12033 12043
= 11869 2591
refl 11866
law 12046
subst 12045 10108 11879 11899 12047
subst 12009 12010 12003 12044 12048
subst 12008 11866 12003 12049 12000
subst 11871 12006 12004 12007 12050
subst 12005 11867 12004 12051 12000
= 11853 3494
= 11852 1
* 542 1069
* 549 929
= 12056 1
* 5 10108
* 17 11868
= 12059 70
refl 12058
law 12061
subst 12060 10108 11879 11899 12062
* 2439 17
* 12014 1
* 17 9287
= 12065 12066
spec 10275 542 10276
spec 12067 17 12068
* 10110 17
* 12035 127
= 12071 2532
refl 12070
law 12073
subst 12072 10110 2439 12038 12074
= 1 12071
* 12035 1
* 549 70
= 12077 12078
spec 11923 5 11924
spec 12079 17 12080
subst 12076 12070 12055 12081 12074
subst 12057 12070 12064 12075 12082
subst 12057 12064 12058 12069 12083
subst 12057 12058 12003 12063 12084
= 11852 9287
refl 11859
law 12087
subst 12086 69 1069 9787 12088
subst 12054 12055 12003 12085 12089
refl 11860
law 12091
subst 12053 11859 12003 12090 12092
subst 11865 12006 12004 12007 12093
subst 11865 12004 11867 12052 12094
subst 11865 11867 11862 12002 12095
mp 11863 11864 12096
intro 12097
mp 11857 11858 12098
intro 12099
mp 11851 2691 12100
intro 12101
gen 12102
mp 1592 2691 12103
intro 12104
dne 12105
mp 11842 2691 12106
intro 12107
gen 12108
mp 1595 2691 12109
intro 12110
dne 12111
mp 11834 2691 12112
intro 12113
gen 12114
mp 1644 2691 12115
intro 12116
dne 12117
intro 12118
intro 12119
gen 12120
gen 12121
gen 12122
gen 12123
mp 1651 11826 12124
intro 12125
spec 10780 1 2691
= 1621 1619
spec 10768 5 2691
+ 142 10101
= 1 12130
refl 1619
law 12132
subst 12131 1619 1621 2691 12133
mp 12128 12129 12134
intro 12135
mp 10770 12127 12136
intro 12137
mp 10782 2691 12138
intro 12139
gen 12140
mp 1624 2691 12141
intro 12142
dne 12143
mp 10773 2691 12144
intro 12145
gen 12146
mp 1627 2691 12147
intro 12148
dne 12149
intro 12150
gen 12151
gen 12152
gen 12153
mp 1641 12126 12154
intro 12155
= 11541 11827
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
all 12161
imp 12162 89
= 11718 11835
imp 12164 89
all 12165
imp 12166 89
imp 12167 89
all 12168
imp 12169 89
+ 549 10806
= 12171 11844
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
* 896 5
+ 720 12179
* 896 1
+ 542 12181
= 12180 12182
imp 12183 89
all 12184
imp 12185 89
imp 12186 89
all 12187
imp 12188 89
* 720 148
+ 549 12190
= 12191 11844
imp 12192 89
all 12193
imp 12194 89
spec 12187 150 2691
* 549 150
+ 542 12197
* 549 25
+ 142 12199
= 12198 12200
spec 12193 25 2691
= 12191 1
+ 542 11868
+ 12204 10785
* 720 142
+ 549 12206
* 720 17
+ 12207 12208
= 12209 1
+ 394 12035
+ 12211 10785
+ 542 11237
+ 12213 12208
= 12214 1
+ 10786 12035
+ 542 12208
+ 12217 11237
= 12218 1
+ 11835 12035
+ 394 10806
+ 12221 11237
= 12222 1
+ 12014 142
+ 11896 12224
* 720 150
+ 394 12226
= 1 12227
= 12227 1
+ 11896 12014
+ 142 12230
* 127 720
+ 2502 12232
+ 394 12233
= 12234 1
+ 142 12014
+ 11896 12236
+ 394 12232
+ 2502 12238
+ 2502 1
= 12239 12240
spec 6586 12014 6587
refl 12237
law 12243
subst 12241 12236 12224 12242 12244
+ 394 12240
+ 2502 3494
= 12246 12247
+ 542 8
+ 5 3532
= 12249 12250
all 12251
spec 34 142 2691
spec 12252 11896 12253
spec 12248 12014 12254
subst 12235 12237 12225 12245 12255
= 12227 3494
= 12226 1
* 549 42
* 720 6367
= 12260 1
+ 9287 12035
+ 10806 11237
= 12263 1
+ 11896 12035
+ 2502 11237
= 12266 12240
* 1 720
= 9373 12268
spec 66 549 2691
spec 12269 17 12270
refl 12265
law 12272
subst 12267 12035 12014 12271 12273
+ 1 11237
= 12263 12275
spec 12269 1 12270
refl 12262
law 12278
subst 12276 9287 11896 12277 12279
subst 12264 12265 12230 12274 12280
* 720 8
+ 10806 9373
= 12282 12283
* 896 8
+ 12179 12181
= 12285 12286
all 12287
spec 74 549 2691
spec 12288 1 12289
spec 12284 17 12290
subst 12261 12262 12230 12281 12291
= 12226 9373
+ 1 127
= 128 12294
spec 15 17 2691
spec 12295 1 12296
refl 12199
law 12298
subst 12293 25 42 12297 12299
subst 12258 12259 12230 12292 12300
refl 12200
law 12302
subst 12257 12199 12230 12301 12303
subst 12229 12231 12225 12256 12304
subst 12228 12200 12225 12305 12303
+ 11896 142
+ 12307 12014
+ 2502 394
+ 12309 12232
= 12310 1
+ 12309 1
= 12312 12247
* 17 896
+ 12314 5
+ 12315 1
+ 12314 8
= 12316 12317
all 12318
spec 23 11896 2691
spec 12319 142 12320
spec 12313 12014 12321
subst 12311 12237 12225 12245 12322
+ 12307 12035
+ 12309 11237
= 12325 12312
refl 12324
law 12327
subst 12326 12035 12014 12271 12328
= 12222 12275
= 12221 1
+ 142 11896
spec 6586 11896 6587
= 12221 3494
refl 11835
law 12335
subst 12334 9287 11896 12277 12336
subst 12331 12332 12307 12333 12337
refl 12220
law 12339
subst 12330 11835 12307 12338 12340
subst 12223 12324 12308 12329 12341
subst 12223 12308 12225 12323 12342
subst 12223 12225 12200 12306 12343
= 12218 12275
refl 12216
law 12346
subst 12345 10786 11835 2691 12347
subst 12219 12220 12200 12344 12348
+ 12014 394
+ 2472 12350
= 1 12218
+ 2472 394
+ 12353 12014
* 17 720
+ 12355 542
+ 12356 12232
= 12357 1
+ 394 12014
+ 2472 12359
+ 542 12232
+ 12355 12361
+ 12355 1
= 12362 12363
+ 1 542
= 3532 12365
spec 15 394 2691
spec 12366 12014 12367
refl 12360
law 12369
subst 12364 12359 12350 12368 12370
+ 12356 1
+ 12355 3532
= 12372 12373
* 127 896
+ 12375 5
+ 12376 1
+ 12375 8
= 12377 12378
all 12379
spec 23 2472 2691
spec 12380 394 12381
spec 12374 12014 12382
subst 12358 12360 12351 12371 12383
+ 12353 12035
+ 12356 11237
= 12386 12372
refl 12385
law 12388
subst 12387 12035 12014 12271 12389
= 12217 1
+ 394 2472
spec 12366 2472 12367
= 12217 3532
spec 12269 5 12270
refl 10786
law 12396
subst 12394 10785 2472 12395 12397
subst 12391 12392 12353 12393 12398
subst 12345 10786 12353 12399 12347
subst 12219 12385 12354 12390 12400
subst 12219 12354 12351 12384 12401
subst 12352 12216 12351 12402 12347
+ 12350 2472
+ 12232 542
+ 12405 12355
= 12406 1
+ 12014 12353
+ 12232 12363
+ 12232 1
+ 12355 12410
= 12409 12411
* 142 896
+ 12413 8
+ 12413 1
+ 5 12415
= 12414 12416
all 12417
spec 34 12014 2691
spec 12418 2472 12419
spec 12412 394 12420
+ 12014 12392
+ 542 12355
+ 12232 12423
= 12424 12410
refl 12422
law 12426
subst 12425 12392 12353 12393 12427
+ 12405 1
+ 12232 3532
= 12429 12430
+ 12413 5
+ 12432 1
= 12433 12414
all 12434
spec 23 12014 2691
spec 12435 394 12436
spec 12431 2472 12437
subst 12407 12422 12408 12428 12438
subst 12407 12408 12351 12421 12439
+ 12350 10785
+ 12405 12208
= 12442 12429
refl 12441
law 12444
subst 12443 10785 2472 12395 12445
+ 1 12208
= 12214 12447
= 12213 1
= 12213 3532
refl 12211
law 12451
subst 12450 12035 12014 12271 12452
subst 12449 12359 12350 12368 12453
refl 12212
law 12455
subst 12448 12211 12350 12454 12456
subst 12215 12441 12404 12446 12457
subst 12215 12404 12351 12440 12458
subst 12215 12351 12216 12403 12459
subst 12215 12216 12200 12349 12460
= 12209 12447
refl 12205
law 12463
subst 12462 12204 12211 2691 12464
subst 12210 12212 12200 12461 12465
+ 11944 542
+ 2472 12467
= 1 12209
+ 12467 2472
* 142 720
+ 12471 549
+ 12472 12355
= 12473 1
+ 2472 542
+ 11944 12475
+ 12471 12363
+ 12471 1
+ 12355 12478
= 12477 12479
* 394 896
+ 12481 8
+ 12481 1
+ 5 12483
= 12482 12484
all 12485
spec 34 11944 2691
spec 12486 2472 12487
spec 12480 542 12488
+ 542 2472
+ 11944 12490
+ 549 12355
+ 12471 12492
= 12493 12478
+ 1 549
= 4819 12495
spec 15 542 2691
spec 12496 2472 12497
refl 12491
law 12499
subst 12494 12490 12475 12498 12500
+ 12472 1
+ 12471 4819
= 12502 12503
+ 12481 5
+ 12505 1
= 12506 12482
all 12507
spec 23 11944 2691
spec 12508 542 12509
spec 12504 2472 12510
subst 12474 12491 12476 12501 12511
subst 12474 12476 12468 12489 12512
+ 12467 10785
+ 12472 12208
= 12515 12502
refl 12514
law 12517
subst 12516 10785 2472 12395 12518
= 12207 1
+ 542 11944
spec 12496 11944 12497
= 12207 4819
spec 12269 127 12270
refl 12204
law 12525
subst 12523 11868 11944 12524 12526
subst 12520 12521 12467 12522 12527
subst 12462 12204 12467 12528 12464
subst 12210 12514 12470 12519 12529
subst 12210 12470 12468 12513 12530
subst 12469 12205 12468 12531 12464
+ 2472 11944
+ 542 12533
+ 12355 12471
+ 549 12535
= 12536 1
+ 2472 12521
+ 549 12471
+ 12355 12539
= 12540 12363
refl 12538
law 12542
subst 12541 12521 12467 12522 12543
+ 549 12363
+ 12355 4819
= 12545 12546
+ 720 8
+ 5 4828
= 12548 12549
all 12550
spec 34 542 2691
spec 12551 2472 12552
spec 12547 11944 12553
subst 12537 12538 12468 12544 12554
= 12191 4819
= 12190 1
* 549 6367
* 720 6372
= 12559 1
+ 10785 11868
+ 12208 12206
= 12562 1
+ 2472 11868
+ 12355 12206
= 12565 12363
refl 12564
law 12567
subst 12566 11868 11944 12524 12568
+ 1 12206
= 12562 12570
refl 12561
law 12572
subst 12571 10785 2472 12395 12573
subst 12563 12564 12533 12569 12574
* 720 25
+ 12208 9373
= 12576 12577
spec 12288 5 12289
spec 12578 127 12579
subst 12560 12561 12533 12575 12580
= 12190 9373
refl 12197
law 12583
subst 12582 150 6367 6428 12584
subst 12557 12558 12533 12581 12585
refl 12198
law 12587
subst 12556 12197 12533 12586 12588
subst 12203 12534 12468 12555 12589
subst 12203 12468 12205 12532 12590
subst 12203 12205 12200 12466 12591
mp 12201 12202 12592
intro 12593
mp 12195 12196 12594
intro 12595
mp 12189 2691 12596
intro 12597
gen 12598
mp 11838 2691 12599
intro 12600
dne 12601
mp 12178 2691 12602
intro 12603
gen 12604
mp 11841 2691 12605
intro 12606
dne 12607
mp 12170 2691 12608
intro 12609
gen 12610
mp 1592 2691 12611
intro 12612
dne 12613
mp 12163 2691 12614
intro 12615
gen 12616
mp 1595 2691 12617
intro 12618
dne 12619
intro 12620
intro 12621
gen 12622
gen 12623
gen 12624
gen 12625
mp 1618 12156 12626
intro 12627
+ 127 161
= 1620 12629
imp 12630 89
all 12631
imp 12632 89
= 1620 161
imp 12634 89
all 12635
imp 12636 89
= 1588 6536
imp 12638 89
all 12639
imp 12640 89
= 1588 142
imp 12642 89
all 12643
imp 12644 89
imp 12641 12645
imp 4320 12646
= 4343 18
imp 12648 89
all 12649
imp 12650 89
imp 12651 4351
imp 4356 12652
all 12653
spec 1572 127 2691
spec 12654 17 12655
spec 12647 163 12656
= 163 163
spec 12635 5 2691
refl 163
law 12660
mp 12658 12659 12661
intro 12662
mp 12637 12657 12663
= 268 1574
spec 12631 1 2691
= 1 12629
refl 1574
law 12668
subst 12667 1574 1575 2691 12669
+ 0 761
= 1 12671
= 12671 1
+ 0 2532
spec 3 2532 2691
= 12671 2
refl 1575
law 12677
subst 12676 268 2532 10383 12678
subst 12673 12674 2532 12675 12679
subst 12672 1575 2532 12680 12678
subst 7090 2532 1575 12681 10383
subst 7090 1575 1574 12670 12682
mp 12665 12666 12683
intro 12684
mp 12633 12664 12685
mp 1645 2691 12686
intro 12687
gen 12688
mp 1578 2691 12689
intro 12690
dne 12691
mp 272 2691 12692
intro 12693
gen 12694
mp 1581 2691 12695
intro 12696
dne 12697
intro 12698
gen 12699
gen 12700
mp 1585 12628 12701
intro 12702
+ 5 17
= 268 12704
imp 12705 89
all 12706
imp 12707 89
= 1620 18
imp 12709 89
all 12710
imp 12711 89
imp 12712 4274
imp 5653 12713
= 1588 18
imp 12715 89
all 12716
imp 12717 89
imp 12718 4320
imp 4315 12719
all 12720
spec 1567 17 2691
spec 12721 1 12722
spec 12714 5 12723
mp 1154 12724 2691
spec 6459 1 6460
subst 4274 8 13 12726 2691
mp 12708 12725 12727
intro 12728
intro 12729
gen 12730
gen 12731
gen 12732
mp 1573 12703 12733
intro 12734
+ 127 17
= 1620 12736
imp 12737 89
all 12738
= 1588 127
imp 12740 89
all 12741
imp 12742 89
+ 142 127
+ 12744 1
= 12745 142
imp 12746 89
all 12747
imp 12748 89
subst 1501 17 0 2691 6933
spec 102 142 2691
subst 4356 0 17 12750 12751
intro 12752
= 128 0
imp 12754 89
all 12755
imp 12756 89
spec 1480 17 2691
+ 127 142
+ 12759 1
+ 0 142
= 12760 12761
imp 12762 89
all 12763
imp 12764 89
+ 0 5
= 6595 12766
imp 12767 89
all 12768
imp 12769 89
= 143 0
imp 12771 89
all 12772
imp 12773 89
imp 12770 12774
+ 505 1
= 12776 18
imp 12777 89
all 12778
imp 12779 89
= 3494 17
imp 12781 89
all 12782
imp 12783 89
imp 12780 12784
all 12785
spec 181 17 2691
spec 12786 0 12787
spec 12775 127 12788
= 12745 12761
imp 12790 89
all 12791
imp 12792 89
= 12760 12744
imp 12794 89
all 12795
imp 12796 89
+ 142 394
+ 12798 1
+ 394 142
= 12799 12800
imp 12801 89
all 12802
imp 12803 89
+ 12800 1
= 12805 5
imp 12806 89
all 12807
imp 12808 89
= 12799 5
imp 12810 89
all 12811
imp 12812 89
imp 12809 12813
imp 12804 12814
+ 0 127
+ 394 542
+ 12817 1
= 12818 17
imp 12819 89
all 12820
imp 12821 89
= 12818 5
imp 12823 89
all 12824
imp 12825 89
imp 123 12826
imp 12822 12827
all 12828
+ 17 127
spec 140 12830 2691
spec 12829 12736 12831
spec 12815 12816 12832
= 12830 12736
= 12759 1
imp 12835 12813
spec 125 12830 2691
spec 12836 12736 12837
= 1 12744
spec 6393 17 6394
refl 12736
law 12841
subst 12839 12736 12830 12840 12842
mp 12834 12838 12843
mp 12797 12833 12844
= 143 12761
imp 12846 89
all 12847
imp 12848 89
= 12805 394
imp 12850 89
all 12851
imp 12852 89
imp 3529 12809
imp 12853 12854
+ 542 394
+ 12856 1
= 12857 17
imp 12858 89
all 12859
imp 12860 89
= 12857 5
imp 12862 89
all 12863
imp 12864 89
imp 123 12865
imp 12861 12866
all 12867
spec 140 12736 2691
spec 12868 127 12869
spec 12855 12816 12870
mp 12749 12871 2691
= 127 12816
imp 4910 3529
spec 125 127 2691
spec 12874 12816 12875
= 1 12761
spec 3 127 2691
refl 12816
law 12879
subst 12877 12816 127 12878 12880
mp 12873 12876 12881
mp 12849 12872 12882
mp 12793 12845 12883
mp 12765 12789 12884
mp 12757 12758 12885
mp 780 12753 12886
intro 12887
= 11191 142
imp 12889 89
all 12890
imp 12891 89
= 12745 1586
imp 12893 89
all 12894
imp 12895 89
= 12805 10108
imp 12897 89
all 12898
imp 12899 89
+ 10108 1
= 12901 5
imp 12902 89
all 12903
imp 12904 89
imp 12905 12809
imp 12900 12906
spec 12868 1620 12869
spec 12907 127 12908
= 12736 1620
= 12744 1
imp 12911 12809
spec 125 12736 2691
spec 12912 1620 12913
= 1 1586
refl 1620
law 12916
subst 12915 1620 12736 2691 12917
mp 12910 12914 12918
mp 12896 12909 12919
= 10983 142
imp 12921 89
all 12922
imp 12923 89
= 11191 10101
imp 12925 89
all 12926
imp 12927 89
* 542 127
= 12901 12929
imp 12930 89
all 12931
imp 12932 89
+ 12929 1
= 12934 5
imp 12935 89
all 12936
imp 12937 89
imp 12938 12905
imp 12933 12939
+ 11868 1
= 12941 17
imp 12942 89
all 12943
imp 12944 89
= 12941 5
imp 12946 89
all 12947
imp 12948 89
imp 123 12949
imp 12945 12950
all 12951
spec 140 1620 2691
spec 12952 761 12953
spec 12940 127 12954
= 3494 394
imp 12956 89
all 12957
imp 12958 89
= 3532 542
imp 12960 89
all 12961
imp 12962 89
= 12901 10110
imp 12964 89
all 12965
imp 12966 89
imp 123 12967
imp 12963 12968
= 4819 549
imp 12970 89
all 12971
imp 12972 89
+ 12035 1
= 12974 10785
imp 12975 89
all 12976
imp 12977 89
imp 123 12978
imp 12973 12979
all 12980
= 4828 127
imp 12982 89
all 12983
imp 12984 89
+ 12208 1
= 12986 163
imp 12987 89
all 12988
imp 12989 89
imp 123 12990
imp 12985 12991
all 12992
all 12993
spec 172 142 2691
spec 12994 142 12995
spec 12981 1 12996
spec 12969 5 12997
spec 107 142 2691
mp 12959 12998 12999
imp 302 294
spec 221 5 2691
spec 13001 1 13002
mp 215 13003 2691
mp 219 13000 13004
mp 12928 12955 13005
= 761 127
= 10101 1
imp 13008 12938
spec 125 761 2691
spec 13009 127 13010
mp 13007 13011 2691
mp 12924 13006 13012
mp 12892 12920 13013
mp 12749 12888 13014
mp 12743 2691 13015
intro 13016
= 4343 142
imp 13018 89
all 13019
imp 13020 89
spec 13019 1 2691
= 10766 12744
+ 1 10110
= 13024 6392
= 10110 142
imp 13025 13026
+ 1 12035
= 13028 13
= 12035 5
imp 13029 13030
all 13031
spec 46 1588 2691
spec 13032 127 13033
spec 13027 142 13034
= 11541 1
+ 10101 1588
+ 12929 10110
= 13038 1
* 394 25
* 542 150
= 13041 1
= 13041 4343
refl 13040
law 13044
subst 13043 25 5 2691 13045
subst 13042 1586 12744 2691 13046
= 1 13041
* 542 128
+ 12929 4343
= 13049 13050
* 549 8
+ 10785 9287
= 13052 13053
all 13054
spec 74 394 2691
spec 13055 17 13056
spec 13051 1 13057
subst 13048 13040 13037 13058 13045
subst 13039 13040 12744 13047 13059
= 11541 13024
= 1 12929
refl 10101
law 13063
subst 13062 10101 142 2691 13064
refl 10766
law 13066
subst 13061 142 10101 13065 13067
subst 13036 13037 12744 13060 13068
mp 13023 13035 13069
mp 12740 13022 13070
intro 13071
mp 13021 2691 13072
intro 13073
gen 13074
mp 122 2691 13075
intro 13076
dne 13077
mp 12743 2691 13078
intro 13079
mp 215 13017 13080
intro 13081
dne 13082
mp 12743 2691 13083
intro 13084
gen 13085
mp 12739 2691 13086
intro 13087
dne 13088
mp 5653 2691 13089
intro 13090
gen 13091
mp 271 2691 13092
intro 13093
dne 13094
intro 13095
intro 13096
gen 13097
gen 13098
gen 13099
mp 1568 12735 13100
intro 13101
mp 1543 2691 2691
intro 13103
intro 13104
mp 1545 2691 13105
intro 13106
dne 13107
mp 1542 13108 7527
intro 13109
dne 13110
mp 298 2691 13111
mp 1545 2691 11592
intro 13113
dne 13114
mp 446 2691 13115
imp 527 446
imp 398 13117
all 13118
imp 13119 89
imp 3905 13120
imp 13121 89
imp 13122 89
imp 5375 13123
mp 13122 2691 2691
intro 13125
intro 13126
mp 13124 2691 13127
intro 13128
dne 13129
mp 13119 2691 2691
intro 13131
intro 13132
mp 13121 13130 13133
intro 13134
dne 13135
spec 13118 1 13136
mp 527 13137 2691
mp 446 13138 2691
intro 13139
intro 13140
gen 13141
mp 1549 13116 13142
intro 13143
mp 1552 13112 13144
intro 13145
intro 13146
gen 13147
gen 13148
gen 13149
mp 1559 13102 13150
intro 13151
imp 1514 89
all 13153
imp 13154 89
imp 10979 89
all 13156
imp 13157 89
spec 13156 1 2691
imp 791 10979
imp 766 11006
all 13161
imp 11099 11032
all 13163
all 13164
spec 1518 127 2691
spec 13165 17 13166
spec 13162 5 13167
spec 13160 1 13168
mp 822 13169 2691
mp 1514 13159 13170
intro 13171
mp 13158 2691 13172
intro 13173
gen 13174
mp 1493 2691 13175
intro 13176
dne 13177
mp 13155 2691 13178
intro 13179
gen 13180
mp 1496 11368 13181
intro 13182
dne 13183
mp 1535 2691 13184
intro 13185
= 5 5
imp 206 13187
+ 59 17
= 13189 17
imp 13190 89
all 13191
imp 13192 89
imp 13193 89
imp 201 13194
imp 13195 89
imp 259 13196
imp 13197 89
imp 13188 13198
imp 13199 89
spec 1533 5 2691
intro 3712
mp 13188 2691 13202
mp 13197 13203 11428
intro 13204
mp 13200 13201 13205
intro 13206
mp 1535 2691 13207
intro 13208
mp 207 13186 13209
intro 13210
dne 13211
gen 13212
gen 13213
mp 1537 13152 13214
intro 13215
spec 2950 17 2951
= 246 183
imp 13218 89
all 13219
imp 13220 89
imp 201 259
imp 13221 13222
spec 5596 208 5597
spec 13223 17 13224
imp 112 250
spec 190 0 2691
spec 13226 1 13227
mp 112 13228 5224
mp 250 13225 13229
mp 821 2691 10576
intro 13231
dne 13232
mp 453 13230 13233
mp 523 13217 13234
mp 3840 13235 12750
intro 13236
dne 13237
intro 13238
mp 1502 2691 13239
mp 453 2691 13233
spec 1505 5 2691
mp 821 2691 11114
intro 13243
dne 13244
mp 819 13242 13245
intro 13246
mp 1507 13241 13247
intro 13248
intro 13249
mp 1511 13240 13250
intro 13251
intro 13252
gen 13253
gen 13254
gen 13255
gen 13256
mp 1519 13216 13257
intro 13258
spec 367 1 2691
mp 259 13260 2691
imp 807 89
all 13262
imp 13263 89
imp 10899 89
all 13265
imp 13266 89
subst 1399 5 208 2691 3712
+ 2245 5
= 13269 142
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
imp 5293 13274
imp 13275 89
imp 13276 89
all 13277
spec 330 1 2691
spec 329 17 13279
+ 6000 1
= 13281 394
imp 13282 89
imp 9239 13283
imp 13284 89
imp 13285 89
all 13286
imp 13287 89
imp 13288 89
all 13289
imp 13290 89
+ 598 1
= 13292 542
imp 13293 89
imp 2597 13294
imp 13295 89
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
all 13300
imp 13301 89
spec 13300 1 2691
imp 616 13271
imp 13304 89
spec 13286 5 2691
mp 616 2691 2691
mp 13270 13307 2691
intro 13308
mp 13305 13306 13309
intro 13310
mp 13288 13303 13311
intro 13312
mp 13302 2691 13313
intro 13314
gen 13315
mp 13272 2691 13316
intro 13317
dne 13318
intro 13319
mp 13273 2691 2691
intro 13321
intro 13322
mp 13275 2691 13323
intro 13324
dne 13325
mp 13273 13320 13326
intro 13327
mp 5293 2691 2691
intro 13329
intro 13330
mp 13275 2691 13331
intro 13332
dne 13333
mp 5293 13328 13334
intro 13335
mp 13276 13336 2691
mp 13291 2691 13337
intro 13338
gen 13339
mp 13278 13280 13340
intro 13341
dne 13342
subst 13267 208 5 13268 13343
mp 13264 2691 13344
intro 13345
gen 13346
mp 211 13261 13347
intro 13348
dne 13349
intro 13350
gen 13351
gen 13352
mp 1500 13259 13353
intro 13354
mp 102 2691 5471
mp 92 2691 7585
intro 2691
intro 13358
gen 13359
mp 1484 13357 13360
intro 13361
mp 1487 13356 13362
intro 13363
gen 13364
mp 1491 13355 13365
intro 13366
spec 229 1 2691
spec 228 0 13368
mp 1479 13369 2691
mp 112 13370 5224
intro 13371
gen 13372
mp 1481 13367 13373
intro 13374
intro 2979
gen 13376
mp 1476 13375 13377
intro 13378
spec 1466 1 2691
spec 1465 51 13380
mp 1471 13381 2691
mp 97 13382 9923
intro 13383
gen 13384
mp 1473 13379 13385
intro 13386
imp 294 768
imp 136 13388
spec 229 5 2691
spec 13389 1 13390
imp 207 136
imp 1154 13392
spec 1347 5 2691
spec 13393 1 13394
mp 944 13395 2691
mp 207 13396 2691
mp 123 13391 13397
mp 1340 5300 2691
mp 219 13398 13399
mp 119 2691 13400
intro 13401
subst 119 0 5 5304 2691
intro 13403
= 48 17
imp 13405 89
all 13406
imp 13407 89
spec 1338 5 2691
subst 446 1 0 2691 2691
mp 13408 13409 13410
mp 781 13404 13411
subst 1205 1 5 13412 2936
mp 119 2691 13413
intro 13414
mp 207 13402 13415
intro 13416
dne 13417
mp 119 2691 13418
intro 13419
subst 768 0 1 5286 2691
intro 13421
spec 1338 1 2691
subst 298 5 0 2691 2691
mp 1337 13423 13424
mp 206 13422 13425
mp 119 2691 13426
intro 13427
mp 1340 13420 13428
intro 13429
dne 13430
intro 13431
intro 13432
gen 13433
gen 13434
mp 1467 13387 13435
intro 13436
spec 1453 1 2691
mp 1450 2691 2691
intro 13439
intro 13440
mp 1452 13438 13441
intro 13442
dne 13443
imp 453 7513
imp 1120 13445
spec 13446 1 2691
mp 1120 13447 2691
mp 409 13448 2691
mp 446 13449 5435
intro 13450
intro 13451
intro 13452
gen 13453
mp 1445 2966 13454
intro 13455
mp 1448 13444 13456
intro 13457
mp 1417 2691 2691
intro 13459
intro 13460
mp 1456 2691 13461
intro 13462
dne 13463
mp 1417 13458 13464
intro 13465
mp 1456 2691 7527
intro 13467
dne 13468
mp 298 13466 13469
intro 13470
mp 1457 2691 2691
intro 13472
intro 13473
mp 1459 2691 13474
intro 13475
dne 13476
mp 1457 13471 13477
intro 13478
mp 1459 2691 2968
intro 13480
dne 13481
mp 1120 13479 13482
intro 13483
mp 1460 13484 2691
intro 13485
gen 13486
gen 13487
mp 1463 13437 13488
intro 13489
mp 1120 2691 2971
spec 1225 1 2691
spec 1224 5 13492
mp 298 13493 2691
mp 1120 13494 2691
mp 409 13495 2691
mp 1405 13496 2691
intro 13497
intro 13498
intro 13499
gen 13500
mp 1445 13491 13501
intro 13502
intro 13503
mp 1449 2691 13504
mp 1120 7489 2691
mp 1212 13506 2691
spec 1429 1 2691
mp 1120 13508 2691
mp 409 13509 2691
mp 298 13510 2691
intro 13511
mp 409 13512 7551
intro 13513
mp 1120 13514 7556
intro 13515
mp 1351 13516 7564
intro 13517
mp 298 13518 7569
intro 13519
mp 1354 13520 2691
mp 89 2691 13521
intro 13522
gen 13523
mp 1356 13507 13524
intro 13525
dne 13526
intro 13527
dne 13528
intro 13529
mp 1445 2691 2691
intro 13531
intro 13532
mp 1447 2691 13533
intro 13534
dne 13535
mp 1445 13530 13536
intro 13537
mp 1447 2691 2968
intro 13539
dne 13540
mp 1120 13538 13541
intro 13542
mp 1448 13543 2691
intro 13544
mp 1450 13505 13545
intro 13546
gen 13547
mp 1454 13490 13548
intro 13549
mp 1427 2691 3717
spec 1224 17 13492
mp 446 13552 2691
mp 1120 13553 2691
mp 453 13554 2691
all 13446
= 695 1361
imp 13557 89
all 13558
imp 13559 89
= 592 369
imp 13561 89
all 13562
imp 13563 89
imp 398 89
imp 409 13565
imp 1120 13566
all 13567
imp 13568 4296
imp 13564 13569
imp 1120 13570
imp 4289 13571
spec 1422 17 2691
spec 13572 5 13573
mp 1861 13574 2691
mp 1221 13575 2691
mp 13560 13576 2691
mp 13556 13577 2691
mp 1867 13555 13578
intro 13579
intro 13580
intro 13581
gen 13582
mp 1430 13551 13583
intro 13584
mp 1433 3704 13585
intro 13586
intro 13587
intro 13588
intro 13589
intro 13590
gen 13591
gen 13592
mp 1442 13550 13593
intro 13594
mp 1120 5601 2691
mp 259 13260 13596
imp 219 7513
imp 1120 13598
all 13599
= 592 1243
imp 13601 89
all 13602
imp 13603 89
imp 219 13565
imp 1120 13605
all 13606
imp 13607 4296
imp 13604 13608
imp 4289 13609
spec 1409 17 2691
spec 13610 1 13611
mp 1861 13612 2691
subst 13564 5 208 2691 2691
mp 1374 13613 13614
imp 786 13565
imp 1120 13616
spec 13617 1 2691
mp 1120 13618 2691
subst 1501 17 6 2691 6933
mp 219 5298 2691
subst 201 6 17 13620 13621
mp 453 13619 13622
intro 13623
intro 13624
gen 13625
mp 13600 13615 13626
mp 1867 2691 13627
intro 13628
gen 13629
mp 211 13597 13630
intro 13631
dne 13632
intro 13633
intro 13634
intro 13635
intro 13636
gen 13637
gen 13638
mp 1423 13595 13639
intro 13640
= 1249 142
imp 13642 89
all 13643
imp 13644 89
imp 13604 89
imp 13645 13646
imp 13647 89
imp 13648 123
all 13649
imp 13650 1170
imp 1120 13651
all 13652
imp 13653 89
imp 1221 13654
imp 13655 89
imp 1405 13656
imp 13656 1405
imp 13658 89
imp 13657 13659
spec 1394 5 2691
mp 13658 2691 2691
intro 13662
intro 13663
mp 13660 13661 13664
intro 13665
dne 13666
imp 294 7513
imp 1120 13668
spec 13669 1 2691
mp 1120 13670 2691
imp 3664 89
imp 13672 294
spec 1162 5 2691
spec 13673 1 13674
imp 13648 89
all 13676
spec 1289 17 2691
= 592 142
imp 13679 89
all 13680
imp 13681 89
spec 196 127 2691
* 313 313
+ 13684 1
= 13685 142
imp 13686 89
all 13687
imp 13688 89
= 592 13684
imp 13690 89
all 13691
imp 13692 89
* 591 591
= 3280 13694
imp 13695 89
all 13696
imp 13697 89
+ 13694 1
= 13699 5
imp 13700 89
all 13701
imp 13702 89
imp 13703 3525
imp 13698 13704
= 3332 17
imp 13706 89
all 13707
imp 13708 89
imp 123 3939
imp 13709 13710
all 13711
* 183 183
spec 140 313 2691
spec 13712 13713 13714
spec 13705 127 13715
mp 13693 13716 2691
= 13685 369
imp 13718 89
all 13719
imp 13720 89
= 13699 1361
imp 13722 89
all 13723
imp 13724 89
= 1362 5
imp 13726 89
all 13727
imp 13728 89
imp 13729 13703
imp 13725 13730
* 593 593
+ 13732 1
= 13733 17
imp 13734 89
all 13735
imp 13736 89
= 13733 5
imp 13738 89
all 13739
imp 13740 89
imp 123 13741
imp 13737 13742
all 13743
* 1 1
spec 140 13713 2691
spec 13744 13745 13746
spec 13731 127 13747
= 13699 69
imp 13749 89
all 13750
imp 13751 89
imp 3674 13752
imp 3670 13753
= 3280 127
imp 13755 89
all 13756
imp 13757 89
+ 4598 1
= 13759 163
imp 13760 89
all 13761
imp 13762 89
imp 123 13763
imp 13758 13764
all 13765
= 3332 127
imp 13767 89
all 13768
imp 13769 89
* 2097 17
+ 13771 1
= 13772 163
imp 13773 89
all 13774
imp 13775 89
imp 123 13776
imp 13770 13777
all 13778
all 13779
spec 172 183 2691
spec 13780 1 13781
spec 13766 183 13782
spec 13754 1 13783
imp 136 3674
imp 1294 13785
= 3280 17
imp 13787 89
all 13788
imp 13789 89
imp 123 3525
imp 13790 13791
all 13792
spec 140 183 2691
spec 13793 5 13794
spec 13786 1 13795
mp 3873 13796 2691
= 1249 394
imp 13798 89
all 13799
imp 13800 89
= 3280 1243
imp 13802 89
all 13803
imp 13804 89
imp 13805 89
imp 13801 13806
imp 13807 89
imp 13808 136
spec 13809 1 2691
mp 13648 13810 2691
mp 123 13797 13811
mp 3664 13784 13812
mp 3664 13813 13812
mp 13721 13748 13814
mp 13645 2691 2691
intro 13816
intro 13817
mp 13647 2691 13818
intro 13819
dne 13820
mp 13645 13815 13821
mp 13689 13717 13822
mp 13682 13683 13823
mp 89 2691 13824
intro 13825
gen 13826
mp 13677 13678 13827
intro 13828
dne 13829
intro 13830
mp 1160 13675 13831
mp 219 13671 13832
mp 446 13833 2691
intro 13834
intro 13835
intro 13836
gen 13837
mp 13653 3704 13838
intro 13839
mp 13656 13667 13840
intro 13841
intro 13842
intro 13843
gen 13844
gen 13845
mp 1410 13641 13846
intro 13847
imp 1377 89
all 13849
spec 1289 5 2691
imp 3664 1212
imp 1861 13852
imp 1154 13853
spec 1225 5 2691
spec 13854 17 13855
mp 3905 13856 2691
mp 1221 13857 2691
= 695 183
imp 13859 89
all 13860
imp 13861 89
imp 201 3664
imp 13862 13863
spec 3677 208 3678
spec 13864 17 13865
imp 136 7624
spec 190 5 2691
spec 13867 1 13868
imp 13648 136
spec 13870 1 2691
mp 1377 13871 2691
mp 123 13869 13872
mp 188 13866 13873
imp 13648 786
spec 1319 17 2691
mp 1861 2691 2691
intro 13877
intro 13878
mp 1866 2691 13879
intro 13880
dne 13881
mp 1861 13876 13882
spec 13875 1 13883
mp 1377 13884 2691
mp 453 13874 13885
mp 2064 13858 13886
mp 1867 13887 2691
mp 89 2691 13888
intro 13889
gen 13890
mp 13850 13851 13891
intro 13892
dne 13893
intro 13894
intro 13895
intro 13896
gen 13897
mp 1386 13491 13898
intro 13899
intro 13900
mp 1390 2691 13901
imp 13808 123
all 13903
imp 13904 7513
imp 1120 13905
spec 13906 1 2691
spec 1342 17 5424
= 64 17
spec 444 5 2691
subst 9432 59 17 2691 9718
mp 13909 13910 13911
intro 13912
mp 446 13908 13913
spec 5593 17 5598
mp 5591 13915 5600
mp 1861 13916 2691
mp 523 13217 13917
mp 3840 13918 12750
intro 13919
mp 1760 13914 13920
mp 206 13921 5226
intro 13922
mp 2949 5225 13923
mp 259 7493 13924
imp 3664 769
spec 204 5 2691
spec 13926 17 13927
mp 2064 13928 2691
spec 53 5 2691
subst 1424 51 1 2973 13930
subst 5356 59 5 13931 5358
subst 768 59 17 2691 13932
mp 1714 13929 13933
intro 13934
mp 1203 13935 7495
intro 13936
mp 2962 13925 13937
mp 1120 13907 13938
= 1362 142
imp 13940 89
all 13941
imp 13942 89
* 127 127
+ 13944 1
= 13945 394
imp 13946 89
all 13947
imp 13948 89
imp 13949 13809
= 1362 542
imp 13951 89
all 13952
imp 13953 89
= 1249 542
imp 13955 89
all 13956
imp 13957 89
= 3332 1243
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
imp 13958 13963
imp 13964 89
imp 13965 123
imp 13954 13966
all 13967
spec 1381 127 2691
spec 13968 5 13969
spec 13950 1 13970
all 789
imp 13972 89
= 1362 378
imp 13974 89
all 13975
imp 13976 89
= 13945 751
imp 13978 89
all 13979
imp 13980 89
= 11078 5
imp 13982 89
all 13983
imp 13984 89
= 13945 5
imp 13986 89
all 13987
imp 13988 89
imp 13985 13989
imp 13981 13990
* 142 142
+ 13992 1
= 13993 17
imp 13994 89
all 13995
imp 13996 89
= 13993 5
imp 13998 89
all 13999
imp 14000 89
imp 123 14001
imp 13997 14002
all 14003
spec 140 369 2691
spec 14004 69 14005
spec 13991 127 14006
= 128 142
imp 14008 89
all 14009
imp 14010 89
= 13945 761
imp 14012 89
all 14013
imp 14014 89
imp 136 14015
imp 14011 14016
= 143 394
imp 14018 89
all 14019
imp 14020 89
= 162 1586
imp 14022 89
all 14023
imp 14024 89
imp 123 14025
imp 14021 14026
all 14027
= 3494 127
imp 14029 89
all 14030
imp 14031 89
= 10983 163
imp 14033 89
all 14034
imp 14035 89
imp 123 14036
imp 14032 14037
all 14038
all 14039
spec 172 5 2691
spec 14040 17 14041
spec 14028 5 14042
spec 14017 5 14043
imp 132 89
imp 665 89
imp 14046 393
spec 221 17 2691
spec 14047 5 14048
mp 14045 14049 2691
mp 405 14044 14050
mp 3656 14051 3691
mp 13977 14007 14052
= 69 127
imp 11130 13985
spec 125 69 2691
spec 14055 127 14056
mp 14054 14057 2691
mp 13973 14053 14058
mp 13943 13971 14059
mp 13648 14060 2691
intro 14061
gen 14062
mp 13650 13939 14063
mp 446 14064 13913
mp 89 2691 14065
intro 14066
all 13870
spec 13906 5 2691
mp 1221 14069 2691
= 13945 142
imp 14071 89
all 14072
imp 14073 89
= 13993 394
imp 14075 89
all 14076
imp 14077 89
imp 13808 665
imp 14078 14079
spec 13968 17 13969
spec 14080 1 14081
= 13945 378
imp 14083 89
all 14084
imp 14085 89
= 13993 751
imp 14087 89
all 14088
imp 14089 89
imp 13985 14001
imp 14090 14091
* 394 394
+ 14093 1
= 14094 17
imp 14095 89
all 14096
imp 14097 89
= 14094 5
imp 14099 89
all 14100
imp 14101 89
imp 123 14102
imp 14098 14103
all 14104
spec 140 1361 2691
spec 14105 69 14106
spec 14092 127 14107
= 13993 761
imp 14109 89
all 14110
imp 14111 89
imp 665 14112
imp 2733 14113
= 10983 1586
imp 14115 89
all 14116
imp 14117 89
imp 123 14118
imp 12959 14119
all 14120
= 3532 127
imp 14122 89
all 14123
imp 14124 89
= 12901 163
imp 14126 89
all 14127
imp 14128 89
imp 123 14129
imp 14125 14130
all 14131
all 14132
spec 172 17 2691
spec 14133 17 14134
spec 14121 17 14135
spec 14114 5 14136
mp 2729 14137 3614
mp 132 14138 2691
mp 14086 14108 14139
mp 13973 14140 14058
mp 14074 14082 14141
mp 13648 14142 2691
intro 14143
gen 14144
mp 14068 14070 14145
mp 3905 14146 2691
mp 89 2691 14147
intro 14148
mp 215 14067 14149
intro 14150
dne 14151
mp 89 2691 14152
intro 14153
gen 14154
mp 297 2691 14155
intro 14156
dne 14157
intro 14158
mp 409 14159 7551
intro 14160
mp 1120 14161 7556
intro 14162
mp 1351 14163 7564
intro 14164
mp 298 14165 7569
intro 14166
mp 1354 14167 2691
mp 89 2691 14168
intro 14169
gen 14170
mp 1356 13507 14171
intro 14172
dne 14173
intro 14174
dne 14175
intro 14176
mp 1386 2691 2691
intro 14178
intro 14179
mp 1388 2691 14180
intro 14181
dne 14182
mp 1386 14177 14183
intro 14184
mp 1388 2691 2968
intro 14186
dne 14187
mp 1120 14185 14188
intro 14189
mp 1389 14190 2691
intro 14191
mp 1391 13902 14192
intro 14193
gen 14194
mp 1395 13848 14195
intro 14196
spec 1162 1 2691
spec 1161 5 14198
spec 196 17 2691
+ 1243 1
= 14201 127
imp 14202 89
all 14203
imp 14204 89
= 592 13713
imp 14206 89
all 14207
imp 14208 89
+ 13713 1
= 14210 5
imp 14211 89
all 14212
imp 14213 89
imp 14214 3674
imp 14209 14215
* 208 208
spec 13793 14217 13794
spec 14216 17 14218
mp 1374 2691 2691
intro 14220
intro 14221
mp 1376 2691 14222
intro 14223
dne 14224
mp 1374 14219 14225
= 14201 1361
imp 14227 89
all 14228
imp 14229 89
= 14210 13944
imp 14231 89
all 14232
imp 14233 89
imp 13989 14214
imp 14234 14235
= 13685 17
imp 14237 89
all 14238
imp 14239 89
= 13685 5
imp 14241 89
all 14242
imp 14243 89
imp 123 14244
imp 14240 14245
all 14246
spec 140 14217 2691
spec 14247 369 14248
spec 14236 17 14249
= 14210 163
imp 14251 89
all 14252
imp 14253 89
imp 201 14254
imp 2064 14255
+ 7992 1
= 14257 761
imp 14258 89
all 14259
imp 14260 89
imp 123 14261
imp 8876 14262
all 14263
* 591 17
+ 14265 1
= 14266 163
imp 14267 89
all 14268
imp 14269 89
imp 123 14270
imp 1294 14271
all 14272
all 14273
spec 172 208 2691
spec 14274 5 14275
spec 14264 208 14276
spec 14256 5 14277
mp 409 14278 2691
mp 409 14279 2691
mp 14230 14250 14280
mp 1366 14281 2691
mp 14205 14226 14282
mp 3660 14200 14283
intro 14284
mp 1349 14199 14285
intro 14286
intro 14287
gen 14288
gen 14289
gen 14290
mp 1382 14197 14291
intro 14292
spec 1332 1 2691
mp 1120 14294 2691
mp 1212 14295 2691
imp 453 89
imp 1120 14297
imp 14298 89
imp 14299 89
imp 446 14300
imp 14301 89
imp 14302 89
all 14303
imp 14304 89
spec 14303 1 2691
spec 5593 5 5598
mp 5591 14307 5600
mp 1221 14308 2691
mp 255 5302 14309
mp 5301 14310 5304
intro 14311
mp 1340 5426 14312
mp 206 14313 5226
intro 14314
mp 2949 5225 14315
mp 259 7493 14316
mp 2962 14317 7497
mp 1120 2691 14318
spec 225 1 2691
spec 224 5 14320
mp 1340 5300 14312
mp 219 14321 14322
mp 1321 14323 2691
mp 409 14319 14324
intro 14325
mp 1351 7525 14326
intro 14327
mp 1354 14306 14328
intro 14329
intro 14330
mp 1321 2691 2691
intro 14332
intro 14333
mp 1323 2691 14334
intro 14335
dne 14336
mp 1321 14331 14337
intro 14338
mp 1204 2691 2691
intro 14340
intro 14341
mp 1323 2691 14342
intro 14343
dne 14344
mp 1204 14339 14345
intro 14346
mp 1324 2691 2691
intro 14348
intro 14349
mp 1326 2691 14350
intro 14351
dne 14352
mp 1324 14347 14353
intro 14354
mp 1326 2691 7527
intro 14356
dne 14357
mp 298 14355 14358
intro 14359
mp 1327 14360 2691
mp 14305 2691 14361
intro 14362
gen 14363
mp 1329 14296 14364
intro 14365
dne 14366
intro 14367
intro 14368
gen 14369
mp 1360 14293 14370
intro 14371
all 829
imp 14373 89
= 128 163
imp 14375 89
all 14376
imp 14377 89
= 143 161
imp 14379 89
all 14380
imp 14381 89
= 162 5
imp 14383 89
all 14384
imp 14385 89
imp 14386 665
imp 14382 14387
imp 123 3529
imp 12784 14389
all 14390
spec 140 17 2691
spec 14391 70 14392
spec 14388 5 14393
= 143 761
imp 14395 89
all 14396
imp 14397 89
imp 259 14398
spec 289 17 2691
spec 14399 1 14400
mp 259 14401 5229
mp 14378 14394 14402
imp 11791 14386
spec 125 70 2691
spec 14404 5 14405
mp 839 14406 2691
mp 14374 14403 14407
intro 14408
= 163 268
subst 14410 1 0 2691 9899
subst 11791 10919 0 10935 14411
subst 768 70 0 14412 11804
mp 781 2691 14413
intro 14414
mp 207 14409 14415
mp 132 2691 14416
intro 14417
gen 14418
mp 943 2691 14419
intro 14420
dne 14421
intro 14422
intro 14423
gen 14424
gen 14425
mp 1348 14372 14426
intro 14427
mp 206 2691 13425
intro 14429
intro 14430
intro 14431
gen 14432
gen 14433
mp 1344 14428 14434
intro 14435
spec 49 1 2691
= 1 11131
refl 48
law 14439
subst 14438 48 5 2691 14440
subst 768 48 0 14437 14441
mp 781 2691 14442
intro 14443
gen 14444
mp 1336 2691 14445
intro 14446
dne 14447
intro 14448
gen 14449
mp 1339 14436 14450
intro 14451
imp 1399 89
imp 14453 89
imp 1204 14454
imp 14455 89
imp 14456 89
imp 446 14457
imp 14458 89
imp 14459 89
all 14460
imp 14461 89
spec 14460 1 2691
mp 1321 14340 2691
intro 14464
mp 1324 7525 14465
intro 14466
mp 1327 14463 14467
intro 14468
mp 14462 2691 14469
intro 14470
dne 14471
intro 14472
intro 14473
gen 14474
mp 1208 2966 14475
intro 14476
mp 1211 2691 14477
intro 14478
dne 14479
intro 14480
intro 14481
gen 14482
mp 1333 14452 14483
intro 14484
imp 1377 453
imp 1861 14486
spec 1316 5 2691
spec 14487 1 14488
mp 1221 14489 2691
mp 1268 14490 2691
intro 14491
gen 14492
intro 14493
gen 14494
mp 1320 14485 14495
intro 14496
= 1362 17
imp 14498 89
all 14499
imp 14500 89
= 184 1361
imp 14502 89
all 14503
imp 14504 89
= 695 13944
imp 14506 89
all 14507
imp 14508 89
imp 13989 3664
imp 14509 14510
spec 3677 369 3678
spec 14511 5 14512
spec 1312 5 2691
mp 1221 14514 2691
mp 14505 14513 14515
= 1362 369
imp 14517 89
all 14518
imp 14519 89
= 13945 1361
imp 14521 89
all 14522
imp 14523 89
imp 13729 13989
imp 14524 14525
spec 14004 13745 14005
spec 14526 5 14527
= 13945 69
imp 14529 89
all 14530
imp 14531 89
imp 136 14532
imp 132 14533
spec 14040 1 14041
spec 170 5 14535
spec 14534 1 14536
mp 123 14537 2691
mp 123 14538 2691
mp 14520 14528 14539
mp 1261 2691 2691
intro 14541
intro 14542
mp 1267 2691 14543
intro 14544
dne 14545
mp 1261 14540 14546
mp 14501 14516 14547
mp 3651 3652 14548
intro 14549
mp 215 5233 14550
intro 14551
intro 14552
gen 14553
gen 14554
mp 1317 14497 14555
intro 14556
+ 1989 1
= 14558 369
imp 14559 89
all 14560
imp 14561 89
= 7 1989
imp 14563 89
all 14564
imp 14565 89
= 184 4720
imp 14567 89
all 14568
imp 14569 89
+ 4720 1
= 14571 5
imp 14572 89
all 14573
imp 14574 89
imp 14575 201
imp 14570 14576
s 55
spec 3876 14578 3877
spec 14577 13745 14579
= 208 14578
= 6 1
imp 14582 201
spec 125 208 2691
spec 14583 14578 14584
= 1 1989
= 1989 1
spec 15 1 2691
spec 14 51 14588
= 1 5542
s 7695
= 6465 208
add0 1
law 14593
refl 14591
law 14595
subst 14592 7695 1 14594 14596
addS 1 0
law 14598
subst 5543 14591 208 14597 14599
refl 5524
law 14601
subst 14590 5524 208 14600 14602
= 1989 208
refl 14578
law 14605
subst 14604 55 1 6550 14606
subst 14587 208 5524 14603 14607
subst 14587 5524 246 14589 14608
subst 14586 14578 246 14609 14606
subst 14582 5524 246 14589 14603
subst 14582 246 14578 14610 14611
mp 14581 14585 14612
mp 14566 14580 14613
= 14571 1361
imp 14615 89
all 14616
imp 14617 89
imp 13729 14575
imp 14618 14619
+ 5116 1
= 14621 17
imp 14622 89
all 14623
imp 14624 89
= 14621 5
imp 14626 89
all 14627
imp 14628 89
imp 123 14629
imp 14625 14630
all 14631
spec 140 14578 2691
spec 14632 13745 14633
spec 14620 13745 14634
= 14571 69
imp 14636 89
all 14637
imp 14638 89
imp 123 14639
imp 255 14640
imp 1221 14641
= 14571 163
imp 14643 89
all 14644
imp 14645 89
imp 123 14646
imp 255 14647
imp 1861 14648
all 14649
all 14650
spec 1306 51 2691
spec 14651 1 14652
spec 14650 1 14653
spec 14642 1 14654
mp 1120 14655 2691
mp 259 14656 13596
spec 107 1 2691
mp 107 14657 14658
mp 14562 14635 14659
= 13745 13745
= 369 1
imp 14662 13729
spec 125 13745 2691
spec 14663 13745 14664
refl 13745
law 14666
mp 14661 14665 14667
mp 1253 14660 14668
mp 14562 14614 14669
intro 14670
gen 14671
mp 1313 14557 14672
intro 14673
= 1296 14265
imp 14675 89
all 14676
imp 14677 89
s 10241
+ 14679 1
= 14680 7869
imp 14681 89
all 14682
imp 14683 89
+ 7869 1
= 14685 5
imp 14686 89
all 14687
imp 14688 89
= 14680 5
imp 14690 89
all 14691
imp 14692 89
imp 14689 14693
imp 14684 14694
* 542 142
s 14696
+ 14697 1
= 14698 17
imp 14699 89
all 14700
imp 14701 89
= 14698 5
imp 14703 89
all 14704
imp 14705 89
imp 123 14706
imp 14702 14707
all 14708
spec 140 3315 2691
spec 14709 6000 14710
spec 14695 70 14711
+ 161 51
+ 14713 1
= 14714 14265
imp 14715 89
all 14716
imp 14717 89
= 1296 14713
imp 14719 89
all 14720
imp 14721 89
+ 10241 51
= 14680 14723
imp 14724 89
all 14725
imp 14726 89
+ 14723 1
= 14728 5
imp 14729 89
all 14730
imp 14731 89
imp 14732 14693
imp 14727 14733
+ 163 51
spec 14709 14735 14710
spec 14734 6000 14736
= 3315 14735
= 1295 1
imp 14739 14693
spec 125 3315 2691
spec 14740 14735 14741
+ 51 3749
= 1 14713
= 14713 1
+ 3749 51
+ 945 1
+ 1 945
= 14747 14748
spec 15 3749 2691
spec 14749 51 14750
= 14713 5524
refl 14735
law 14753
subst 14752 163 3749 10283 14754
subst 14745 14746 14743 14751 14755
subst 14744 14735 14743 14756 14754
+ 945 51
= 1 14758
= 14758 1
+ 3749 0
s 14761
+ 945 0
s 14763
= 14764 208
add0 3749
law 14766
refl 14762
law 14768
subst 14765 14761 3749 14767 14769
addS 3749 0
law 14771
subst 14760 14762 9437 14770 14772
refl 14746
law 14774
subst 14759 14746 9437 14773 14775
= 1295 208
refl 3315
law 14778
subst 14777 163 3749 10283 14779
subst 14739 9437 14746 14776 14780
subst 14739 14746 14743 14751 14781
subst 14739 14743 14735 14757 14782
mp 14738 14742 14783
mp 14722 14737 14784
+ 161 17
+ 14786 1
= 14787 14265
imp 14788 89
all 14789
imp 14790 89
= 14714 14786
imp 14792 89
all 14793
imp 14794 89
+ 10241 127
= 14728 14796
imp 14797 89
all 14798
imp 14799 89
+ 14796 1
= 14801 5
imp 14802 89
all 14803
imp 14804 89
imp 14805 14732
imp 14800 14806
+ 14696 51
+ 14808 1
= 14809 17
imp 14810 89
all 14811
imp 14812 89
= 14809 5
imp 14814 89
all 14815
imp 14816 89
imp 123 14817
imp 14813 14818
all 14819
+ 163 5
spec 140 14735 2691
spec 14820 14821 14822
spec 14807 6000 14823
= 162 161
imp 14825 89
all 14826
imp 14827 89
+ 10241 1
= 14829 10241
imp 14830 89
all 14831
imp 14832 89
+ 10241 5
= 14728 14834
imp 14835 89
all 14836
imp 14837 89
imp 259 14838
imp 14833 14839
+ 14696 1
= 14841 14696
imp 14842 89
all 14843
imp 14844 89
+ 14696 17
+ 14846 1
+ 14696 5
= 14847 14848
imp 14849 89
all 14850
imp 14851 89
imp 123 14852
imp 14845 14853
all 14854
* 549 394
+ 14856 1
= 14857 127
imp 14858 89
all 14859
imp 14860 89
+ 14856 17
+ 14862 1
= 14863 150
imp 14864 89
all 14865
imp 14866 89
imp 123 14867
imp 14861 14868
all 14869
all 14870
spec 159 163 2691
spec 14871 163 14872
spec 14855 51 14873
spec 14840 5 14874
spec 107 163 2691
mp 14828 14875 14876
mp 255 14877 2691
mp 14795 14824 14878
= 14821 6000
= 14786 1
imp 14881 14805
spec 125 14821 2691
spec 14882 6000 14883
+ 5 3749
= 1 14265
= 14265 1
* 6375 5
* 6570 17
= 14889 1
+ 1988 163
+ 4719 161
= 14892 1
+ 5 163
+ 17 161
= 14895 25
refl 14894
law 14897
subst 14896 163 3749 10283 14898
+ 1 161
= 14892 14900
spec 56 5 2691
refl 14891
law 14903
subst 14901 1988 5 14902 14904
subst 14893 14894 14885 14899 14905
* 6570 1
+ 55 1620
= 14907 14908
spec 6561 127 6562
spec 14909 5 14910
subst 14890 14891 14885 14906 14911
= 14265 2591
= 591 1
= 1 6389
= 6389 1
s 10930
+ 142 0
s 14918
= 14919 208
refl 14917
law 14921
subst 14920 10930 127 10932 14922
addS 127 0
law 14924
subst 14916 14917 313 14923 14925
refl 6387
law 14927
subst 14915 6387 313 14926 14928
subst 14914 6387 6375 6395 14929
refl 6000
law 14931
subst 14913 313 6375 14930 14932
subst 14887 14888 14885 14912 14933
subst 14886 6000 14885 14934 14932
+ 3749 5
spec 14749 5 14750
= 14786 42
refl 14821
law 14939
subst 14938 163 3749 10283 14940
subst 14881 14936 14885 14937 14941
subst 14881 14885 6000 14935 14942
mp 14880 14884 14943
mp 14791 14879 14944
mp 14718 14785 14945
mp 14678 14712 14946
= 3280 142
imp 14948 89
all 14949
imp 14950 89
= 14685 761
imp 14952 89
all 14953
imp 14954 89
imp 136 14955
imp 14951 14956
= 3332 394
imp 14958 89
all 14959
imp 14960 89
= 13772 1586
imp 14962 89
all 14963
imp 14964 89
imp 123 14965
imp 14961 14966
all 14967
= 8481 127
imp 14969 89
all 14970
imp 14971 89
* 4181 17
+ 14973 1
= 14974 163
imp 14975 89
all 14976
imp 14977 89
imp 123 14978
imp 14972 14979
all 14980
all 14981
spec 172 313 2691
spec 14982 17 14983
spec 14968 5 14984
spec 14957 1 14985
mp 1294 14986 2691
mp 123 14987 2691
mp 14270 14947 14988
intro 14989
intro 14990
intro 14991
gen 14992
gen 14993
gen 14994
gen 14995
mp 1307 14674 14996
intro 14997
= 1249 183
imp 14999 89
all 15000
imp 15001 89
= 8178 1243
imp 15003 89
all 15004
imp 15005 89
imp 15006 89
imp 15002 15007
imp 15008 89
imp 15009 89
all 15010
imp 15011 89
imp 1289 15012
all 15013
= 1249 0
imp 15015 89
all 15016
imp 15017 89
= 246 1243
imp 15019 89
all 15020
imp 15021 89
imp 15022 89
imp 15018 15023
imp 15024 89
imp 15025 89
all 15026
imp 15027 89
ind 1289
spec 15026 0 2691
mp 1240 15030 2691
intro 15031
mp 15028 15029 15032
= 1249 591
imp 15034 89
all 15035
imp 15036 89
+ 2108 1
= 15038 1243
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
imp 15037 15043
imp 15044 89
imp 15045 89
all 15046
imp 15047 89
imp 1377 15048
spec 1285 5 2691
spec 15049 1 15050
mp 1268 15051 2691
mp 1283 2691 15052
intro 15053
gen 15054
mp 1288 2691 15055
intro 15056
dne 15057
intro 15058
gen 15059
mp 15014 15033 15060
mp 1290 14998 15061
intro 15062
= 14201 183
imp 15064 89
all 15065
imp 15066 89
* 8432 8432
= 8178 15068
imp 15069 89
all 15070
imp 15071 89
imp 15072 89
imp 15067 15073
imp 15074 89
spec 1281 208 2691
* 2010 2010
= 7 15077
imp 15078 89
all 15079
imp 15080 89
imp 15081 89
imp 14214 15082
imp 15083 89
= 8 13713
imp 15085 89
all 15086
imp 15087 89
= 1243 1
imp 15088 15089
imp 14214 15090
spec 229 14217 2691
spec 15091 6 15092
= 1273 5
imp 15094 89
all 15095
imp 15096 89
imp 15097 89
= 8 313
imp 15099 89
all 15100
imp 15101 89
imp 15098 15102
spec 1162 6 2691
spec 15103 14217 15104
mp 15007 15105 2691
mp 15067 15093 15106
mp 1265 2691 2691
intro 15108
intro 15109
mp 1267 2691 15110
intro 15111
dne 15112
mp 1265 15107 15113
spec 1256 208 2691
subst 15084 14217 6 15114 15115
mp 15075 15076 15116
intro 15117
mp 1283 2691 15118
intro 15119
spec 1281 1 2691
= 25 183
imp 15122 89
all 15123
imp 15124 89
imp 136 13729
imp 1366 15126
= 13945 17
imp 15128 89
all 15129
imp 15130 89
imp 123 13989
imp 15131 15132
all 15133
spec 140 13745 2691
spec 15134 5 15135
spec 15127 6 15136
mp 1261 15137 14546
spec 117 5 2691
mp 15125 15138 15139
mp 15002 2691 15140
mp 15006 15141 2691
intro 15142
mp 15009 15121 15143
intro 15144
mp 1283 2691 15145
intro 15146
mp 15007 15120 15147
intro 15148
dne 15149
intro 15150
gen 15151
gen 15152
mp 1286 15063 15153
intro 15154
spec 107 13745 2691
mp 1253 2691 15156
spec 1247 1 2691
mp 1247 15157 15158
intro 15159
gen 15160
mp 1257 15155 15161
intro 15162
s 13745
+ 1 1
+ 15164 15165
= 15166 14217
spec 1245 15165 2691
+ 5 5
+ 1241 15169
= 15170 1
+ 1 13745
+ 1 15172
+ 51 15173
= 1 1243
* 246 246
* 6435 6435
= 15177 1
+ 246 15172
spec 7722 1 7723
spec 7721 15172 15180
* 1 246
+ 7746 15182
* 51 6435
* 5 6435
+ 15184 15185
= 15186 1
+ 246 15182
+ 6435 15185
= 15189 7719
= 15185 1
+ 52 13745
+ 6636 369
+ 1 369
= 15193 15194
refl 15192
law 15196
subst 15195 52 1 6654 15197
spec 6661 1 6662
subst 15191 15192 15172 15198 15199
refl 15188
law 15201
subst 15190 15182 15172 15200 15202
+ 1 15185
= 15186 15204
= 15184 1
+ 1233 1988
= 15207 1
+ 51 55
+ 51 1988
= 15210 246
refl 15209
law 15212
subst 15211 55 1 6550 15213
+ 1 1988
= 15207 15215
refl 7747
law 15217
subst 15216 1233 51 7736 15218
subst 15208 15209 246 15214 15219
spec 7748 1 7754
subst 15206 7747 246 15220 15221
refl 15183
law 15223
subst 15205 7746 246 15222 15224
subst 15187 15188 15179 15203 15225
spec 6561 1 6562
spec 6560 246 15227
subst 15178 15183 15179 15226 15228
subst 15178 15179 15174 15181 15229
* 246 208
* 6435 6
= 15232 6558
refl 15231
law 15234
subst 15233 208 246 14611 15235
* 1 6
= 1243 15237
refl 14217
law 15239
subst 15238 208 246 14611 15240
subst 15089 15231 15176 15236 15241
subst 15089 15176 15174 15230 15242
subst 15175 14217 15174 15243 15240
+ 51 13745
+ 15245 15165
+ 51 369
+ 15247 15169
= 15248 1
+ 13745 15165
+ 51 15250
+ 369 15169
+ 51 15252
= 15253 246
= 15252 1
+ 13745 1
+ 1 15256
+ 369 5
+ 5 15258
= 15259 8
= 1249 15194
spec 15 13745 2691
spec 15261 1 15262
refl 15257
law 15264
subst 15260 15256 15172 15263 15265
+ 369 8
+ 5 1249
= 15267 15268
+ 1361 8
+ 5 1362
= 15270 15271
all 15272
spec 34 13745 2691
spec 15273 1 15274
spec 15269 1 15275
subst 15255 15257 15173 15266 15276
refl 15251
law 15278
subst 15254 15250 15173 15277 15279
+ 15247 1
+ 51 1249
= 15281 15282
spec 7722 13745 7723
spec 15283 15165 15284
subst 15249 15251 15174 15280 15285
+ 1 15169
= 15170 15287
= 1241 1
+ 13745 51
spec 15261 51 15262
+ 369 51
= 1 15292
= 15292 1
+ 13745 0
s 15295
+ 369 0
s 15297
= 15298 208
add0 13745
law 15300
refl 15296
law 15302
subst 15299 15295 13745 15301 15303
addS 13745 0
law 15305
subst 15294 15296 15164 15304 15306
refl 15290
law 15308
subst 15293 15290 15164 15307 15309
subst 15289 15290 15245 15291 15310
refl 15166
law 15312
subst 15288 15164 15245 15311 15313
subst 15171 15246 15174 15286 15314
subst 15171 15174 14217 15244 15315
mp 15167 15168 15316
intro 15317
gen 15318
mp 1248 15163 15319
intro 15320
+ 1227 0
= 15322 0
spec 1230 0 2691
= 15322 1
+ 0 0
add0 0
law 15327
= 15322 7695
mul0 0
law 15330
refl 15322
law 15332
subst 15329 1227 0 15331 15333
subst 15325 15326 0 15328 15334
mp 15323 15324 15335
intro 15336
mp 1232 2691 15337
= 7675 1233
spec 1235 0 2691
= 7675 1
= 1 1233
refl 1233
law 15343
subst 15342 1233 51 7736 15344
subst 15341 51 1233 15345 7679
mp 15339 15340 15346
intro 15347
mp 1237 15338 15348
intro 15349
mp 1240 15321 15350
intro 15351
imp 5087 89
imp 769 1212
imp 15353 15354
imp 1154 15355
spec 1216 5 2691
spec 15356 1 15357
mp 944 15358 2691
mp 1221 3703 2691
mp 3702 15360 3713
intro 15361
mp 1202 15359 15362
spec 13926 1 13927
mp 201 15364 2691
mp 202 15363 15365
intro 15366
intro 15367
intro 15368
gen 15369
gen 15370
mp 1226 15352 15371
intro 15372
mp 1202 9655 2691
mp 119 2691 15374
intro 15375
intro 15376
intro 15377
intro 15378
gen 15379
gen 15380
mp 1217 15373 15381
intro 15382
imp 1169 89
= 1 1175
imp 15385 89
= 1111 127
imp 15387 89
all 15388
imp 15389 89
imp 944 1115
imp 1185 15391
all 15392
spec 1158 845 2691
spec 15393 1 15394
spec 15392 17 15395
* 845 6
= 15397 1
spec 1113 6 2691
* 845 183
= 15400 1
s 1175
+ 1187 1
= 15403 5
imp 15404 89
all 15405
imp 15406 89
= 8 1187
imp 15408 89
all 15409
imp 15410 89
spec 228 15402 13368
spec 281 15402 10557
mp 1192 15413 2691
mp 15411 15412 15414
= 1175 1
imp 15416 89
+ 1165 1
= 15418 5
imp 15419 89
all 15420
imp 15421 89
* 845 127
+ 15423 51
+ 15424 1
= 15425 5
imp 15426 89
all 15427
imp 15428 89
= 1165 1
imp 15430 89
s 15424
+ 15432 1
= 15433 5
imp 15434 89
all 15435
imp 15436 89
imp 15431 15437
imp 15429 15438
spec 225 1175 2691
spec 15439 1 15440
spec 1161 1175 14198
mp 15384 15442 2691
mp 15422 15441 15443
= 1 1165
refl 1175
law 15446
subst 15445 1175 1 2691 15447
mp 15385 2691 15448
intro 15449
mp 15417 15444 15450
mp 15407 15415 15451
subst 1205 1 15402 15452 2936
+ 51 15169
+ 51 15454
= 1 1187
= 1187 1
+ 15454 51
+ 17 17
+ 51 15459
+ 15460 51
= 15461 1
+ 15169 51
+ 51 15463
+ 15459 51
+ 51 15465
= 15466 246
= 15465 1
+ 5 6435
spec 6379 5 6385
+ 5 5542
+ 17 5514
= 15472 25
refl 15471
law 15474
subst 15473 5542 6435 6461 15475
+ 15459 1
+ 17 25
= 15477 15478
spec 6403 5 6404
spec 15479 51 15480
subst 15468 15471 15469 15476 15481
subst 15468 15469 15454 15470 15482
refl 15464
law 15484
subst 15467 15463 15454 15483 15485
+ 15460 1
+ 51 15477
= 15487 15488
spec 7722 15169 7723
spec 15489 51 15490
subst 15462 15464 15455 15486 15491
s 15454
= 1 15461
+ 15454 0
s 15495
+ 15460 0
s 15497
= 15498 208
add0 15454
law 15500
refl 15496
law 15502
subst 15499 15495 15454 15501 15503
addS 15454 0
law 15505
subst 15462 15496 15493 15504 15506
refl 15458
law 15508
subst 15494 15458 15493 15507 15509
= 1187 208
= 1165 5524
= 1164 1
* 7672 5
* 7672 17
= 15515 1
+ 1988 1988
+ 4719 4719
= 15518 1
+ 5 1988
+ 17 4719
= 15521 25
refl 15520
law 15523
subst 15522 1988 5 14902 15524
+ 1 4719
= 15518 15526
refl 15517
law 15528
subst 15527 1988 5 14902 15529
subst 15519 15520 15169 15525 15530
spec 7768 5 7769
subst 15516 15517 15169 15531 15532
= 1164 2591
refl 1174
law 15535
subst 15534 845 7672 7688 15536
subst 15513 15514 15169 15533 15537
subst 15512 1174 15169 15538 15447
subst 15430 15463 15454 15483 15539
refl 15402
law 15541
subst 15511 1175 15454 15540 15542
subst 15457 15493 15458 15510 15543
subst 15457 15458 15455 15492 15544
subst 15456 15402 15455 15545 15542
* 7672 6435
* 7672 6437
= 15548 1
+ 6435 6435
+ 6437 6437
= 15551 1
+ 51 15469
+ 17 6437
+ 51 15554
= 15555 246
refl 15553
law 15557
subst 15556 15469 15454 15470 15558
+ 6437 1
= 15560 6378
spec 7722 5 7723
spec 15561 6435 15562
subst 15552 15553 15455 15559 15563
+ 15184 15184
* 51 6437
+ 15566 15566
= 15567 1
+ 6435 15184
+ 6437 15566
= 15570 15560
= 15566 1
+ 1233 4719
= 15573 1
+ 51 4719
= 15575 246
refl 15210
law 15577
subst 15576 1988 5 14902 15578
= 15573 15526
refl 15207
law 15581
subst 15580 1233 51 7736 15582
subst 15574 15210 6435 15579 15583
spec 7748 5 7754
subst 15572 15207 6435 15584 15585
refl 15569
law 15587
subst 15571 15184 6435 15586 15588
+ 1 15566
= 15567 15590
refl 15565
law 15592
subst 15591 15184 6435 15586 15593
subst 15568 15569 15550 15589 15594
spec 7768 6435 7769
subst 15549 15565 15550 15595 15596
subst 15549 15550 15455 15564 15597
* 7672 6
* 7672 183
= 15600 7766
refl 15599
law 15602
subst 15601 6 6435 6479 15603
* 1 183
= 15400 15605
refl 15397
law 15607
subst 15606 845 7672 7688 15608
subst 15401 15599 15547 15604 15609
subst 15401 15547 15455 15598 15610
subst 15401 15455 15402 15546 15611
subst 15401 15402 1 15453 15612
mp 15398 15399 15613
intro 15614
mp 1115 15396 15615
mp 446 15616 2691
mp 15390 2691 15617
intro 15618
mp 1170 2691 15619
intro 15620
subst 1205 1 1175 2691 2936
subst 7513 1175 1 15622 2691
mp 1170 2691 15623
intro 15624
mp 15386 15621 15625
intro 15626
dne 15627
mp 1170 2691 15628
intro 15629
= 7 15424
imp 15631 89
all 15632
imp 15633 89
imp 15634 7513
imp 1120 15635
spec 15636 1 2691
mp 1120 15637 2691
mp 1169 15638 2691
mp 1170 2691 15639
intro 15640
mp 15384 15630 15641
intro 15642
dne 15643
intro 15644
intro 15645
gen 15646
intro 15647
intro 15648
intro 15649
gen 15650
gen 15651
mp 1200 15383 15652
intro 15653
imp 219 89
spec 589 1 2691
spec 588 5 15656
mp 15655 15657 2691
mp 201 2691 15658
intro 15659
dne 15660
intro 15661
gen 15662
gen 15663
mp 1163 15654 15664
intro 15665
= 10388 17
spec 12741 59 2691
* 394 69
= 15669 1
* 10101 5
= 15671 1
= 15671 64
refl 10145
law 15674
subst 15673 761 127 2691 15675
subst 15672 268 17 2691 15676
= 1 15671
* 394 70
= 10102 15679
* 10110 1
* 542 59
= 15681 15682
all 15683
spec 86 142 2691
spec 15684 5 15685
spec 15680 1 15686
subst 15678 10145 10388 15687 15675
subst 15670 10145 17 15677 15688
mp 15667 15668 15689
intro 15690
mp 12743 2691 15691
intro 15692
gen 15693
mp 271 2691 15694
intro 15695
dne 15696
mp 5653 2691 15697
intro 15698
gen 15699
mp 271 2691 15700
intro 15701
dne 15702
intro 15703
intro 15704
gen 15705
gen 15706
gen 15707
mp 1159 15666 15708
intro 15709
spec 107 845 2691
mp 1135 2691 15711
mp 1115 2691 2691
= 184 845
imp 15714 89
all 15715
imp 15716 89
imp 1120 201
imp 15717 15718
spec 3876 845 3877
spec 15719 1 15720
mp 1139 15721 2691
mp 1120 15722 2691
mp 195 5464 15723
intro 15724
dne 15725
intro 15726
intro 15727
gen 15728
mp 1142 15713 15729
intro 15730
mp 1145 15712 15731
intro 15732
intro 15733
gen 15734
mp 1150 15710 15735
intro 15736
= 8 845
imp 15738 89
all 15739
imp 15740 89
spec 228 845 13368
spec 281 845 10557
mp 1125 15743 2691
mp 15741 15742 15744
mp 1120 15745 2691
subst 1205 1 845 15746 2936
subst 1170 845 1 15747 2691
intro 15748
intro 15749
gen 15750
intro 15751
gen 15752
mp 1131 15737 15753
intro 15754
imp 729 446
imp 1097 15756
all 15757
all 15758
imp 729 15759
all 15760
imp 294 15761
all 15762
imp 558 446
imp 541 15764
all 15765
all 15766
imp 1068 15767
spec 15762 5 2691
mp 3656 15769 3691
spec 15768 1 15770
mp 1041 15771 2691
intro 15772
= 7 8252
imp 15774 89
all 15775
imp 15776 89
+ 8257 5
= 720 15778
imp 15779 89
all 15780
imp 15781 89
imp 15782 89
imp 15777 15783
imp 15784 89
= 184 591
imp 15786 89
all 15787
imp 15788 89
imp 15789 15756
all 15790
all 15791
imp 15785 15792
all 15793
imp 453 15794
imp 15762 15795
all 15796
= 7 848
imp 15798 89
all 15799
imp 15800 89
+ 853 5
= 549 15802
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
imp 15801 15807
imp 15808 89
imp 2006 15764
all 15810
all 15811
imp 15809 15812
all 15813
imp 5336 15814
ind 15762
intro 9055
gen 15817
intro 15818
mp 15815 15816 15819
* 593 903
s 15821
= 7 15822
imp 15823 89
all 15824
imp 15825 89
* 1 15822
+ 15827 5
= 949 15828
imp 15829 89
all 15830
imp 15831 89
imp 15832 89
imp 15826 15833
imp 15834 89
imp 15835 89
all 15836
imp 8324 89
all 15838
imp 15839 89
= 3179 348
imp 15841 89
all 15842
imp 15843 89
imp 15844 89
imp 337 15845
imp 15846 89
imp 15847 89
all 15848
imp 15849 89
all 15850
spec 365 896 2691
spec 15851 720 15852
spec 15840 127 15853
* 2097 896
s 15855
= 7 15856
imp 15857 89
all 15858
imp 15859 89
* 1 15856
+ 15861 5
= 903 15862
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
imp 15860 15867
imp 15868 89
imp 15869 89
all 15870
spec 3022 142 3035
= 127 394
imp 15873 89
* 3172 949
s 15875
= 3280 15876
imp 15877 89
all 15878
imp 15879 89
* 1 15876
+ 15881 394
= 956 15882
imp 15883 89
all 15884
imp 15885 89
imp 15886 89
imp 15880 15887
imp 15888 89
= 1071 15876
imp 15890 89
all 15891
imp 15892 89
+ 15881 1069
= 956 15894
imp 15895 89
all 15896
imp 15897 89
imp 15898 89
imp 15893 15899
imp 15900 89
* 4913 956
s 15902
= 9419 15903
imp 15904 89
all 15905
imp 15906 89
* 1 15903
+ 15908 929
= 3179 15909
imp 15910 89
all 15911
imp 15912 89
imp 15913 89
imp 15907 15914
imp 15915 89
= 7 15903
imp 15917 89
all 15918
imp 15919 89
+ 15908 5
= 3179 15921
imp 15922 89
all 15923
imp 15924 89
imp 15925 89
imp 15920 15926
imp 15927 89
imp 15928 9432
imp 15916 15929
* 8057 3179
s 15931
= 184 15932
imp 15933 89
all 15934
imp 15935 89
* 1 15932
+ 15937 17
= 3210 15938
imp 15939 89
all 15940
imp 15941 89
imp 15942 89
imp 15936 15943
imp 15944 89
= 7 15932
imp 15946 89
all 15947
imp 15948 89
+ 15937 5
= 3210 15950
imp 15951 89
all 15952
imp 15953 89
imp 15954 89
imp 15949 15955
imp 15956 89
imp 15957 119
imp 15945 15958
all 15959
* 313 3210
s 15961
= 184 15962
imp 15963 89
all 15964
imp 15965 89
* 1 15962
+ 15967 17
= 3236 15968
imp 15969 89
all 15970
imp 15971 89
imp 15972 89
imp 15966 15973
imp 15974 89
= 7 15962
imp 15976 89
all 15977
imp 15978 89
+ 15967 5
= 3236 15980
imp 15981 89
all 15982
imp 15983 89
imp 15984 89
imp 15979 15985
imp 15986 89
imp 15987 119
imp 15975 15988
all 15989
all 15990
v n16
= 15992 492
imp 15993 89
all 15994
imp 15995 89
imp 15996 89
imp 490 15997
imp 15998 89
= 15992 647
imp 16000 89
all 16001
imp 16002 89
imp 16003 89
imp 646 16004
imp 16005 89
imp 16006 119
imp 15999 16007
all 16008
all 16009
all 16010
spec 660 949 2691
spec 16011 903 16012
spec 15991 593 16013
spec 15960 64 16014
spec 15930 142 16015
* 2097 949
s 16017
= 184 16018
imp 16019 89
all 16020
imp 16021 89
* 1 16018
+ 16023 17
= 956 16024
imp 16025 89
all 16026
imp 16027 89
imp 16028 89
imp 16022 16029
imp 16030 89
= 3332 720
imp 16032 89
all 16033
imp 16034 89
= 8481 896
imp 16036 89
all 16037
imp 16038 89
* 4181 956
s 16040
= 695 16041
imp 16042 89
all 16043
imp 16044 89
* 1 16041
+ 16046 127
= 3179 16047
imp 16048 89
all 16049
imp 16050 89
imp 16051 89
imp 16045 16052
imp 16053 89
* 4181 903
s 16055
= 7 16056
imp 16057 89
all 16058
imp 16059 89
* 1 16056
+ 16061 5
= 949 16062
imp 16063 89
all 16064
imp 16065 89
imp 16066 89
imp 16060 16067
imp 16068 89
= 9438 15903
imp 16070 89
all 16071
imp 16072 89
+ 15908 3749
= 3179 16074
imp 16075 89
all 16076
imp 16077 89
imp 16078 89
imp 16073 16079
imp 16080 89
imp 16069 16081
imp 16054 16082
imp 16039 16083
= 8494 903
imp 16085 89
all 16086
imp 16087 89
* 4636 3179
s 16089
= 184 16090
imp 16091 89
all 16092
imp 16093 89
* 1 16090
+ 16095 17
= 3210 16096
imp 16097 89
all 16098
imp 16099 89
imp 16100 89
imp 16094 16101
imp 16102 89
* 4636 949
s 16104
= 7 16105
imp 16106 89
all 16107
imp 16108 89
* 1 16105
+ 16110 5
= 956 16111
imp 16112 89
all 16113
imp 16114 89
imp 16115 89
imp 16109 16116
imp 16117 89
= 1071 15932
imp 16119 89
all 16120
imp 16121 89
+ 15937 1069
= 3210 16123
imp 16124 89
all 16125
imp 16126 89
imp 16127 89
imp 16122 16128
imp 16129 89
imp 16118 16130
imp 16103 16131
imp 16088 16132
all 16133
= 695 949
imp 16135 89
all 16136
imp 16137 89
* 313 956
s 16139
= 7 16140
imp 16141 89
all 16142
imp 16143 89
* 1 16140
+ 16145 5
= 3179 16146
imp 16147 89
all 16148
imp 16149 89
imp 16150 89
imp 16144 16151
imp 16152 89
* 1072 3210
s 16154
= 1071 16155
imp 16156 89
all 16157
imp 16158 89
* 1 16155
+ 16160 1069
= 3236 16161
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
imp 16159 16166
imp 16167 89
imp 16153 16168
imp 15975 16169
imp 16138 16170
all 16171
all 16172
spec 16173 394 2691
spec 16134 5 16174
spec 16084 1 16175
mp 16035 16176 2691
mp 16031 16177 2691
mp 15869 16178 2691
mp 15901 16016 16179
mp 15889 16180 2691
* 591 896
s 16182
= 695 16183
imp 16184 89
all 16185
imp 16186 89
* 1 16183
+ 16188 127
= 903 16189
imp 16190 89
all 16191
imp 16192 89
imp 16193 89
imp 16187 16194
imp 16195 89
= 592 542
imp 16197 89
all 16198
imp 16199 89
= 3280 549
imp 16201 89
all 16202
imp 16203 89
imp 15835 446
imp 16204 16205
imp 8324 527
imp 2338 16207
all 16208
= 7 16041
imp 16210 89
all 16211
imp 16212 89
+ 16046 5
= 3179 16214
imp 16215 89
all 16216
imp 16217 89
imp 16218 89
imp 16213 16219
imp 16220 89
imp 8363 446
imp 3567 16222
all 16223
all 16224
imp 16221 16225
= 3532 720
imp 16227 89
all 16228
imp 16229 89
= 3532 2097
imp 16231 89
all 16232
imp 16233 89
= 8481 5
imp 16235 89
all 16236
imp 16237 89
= 4819 5
imp 16239 89
all 16240
imp 16241 89
imp 16238 16242
imp 4823 16243
= 4828 17
imp 16245 89
all 16246
imp 16247 89
imp 123 4832
imp 16248 16249
all 16250
spec 140 394 2691
spec 16251 593 16252
spec 16244 549 16253
spec 117 394 2691
mp 16234 16254 16255
mp 16035 16256 2691
mp 16230 2691 16257
spec 16226 5 16258
mp 16031 16259 2691
spec 16209 127 16260
spec 16206 17 16261
= 143 542
imp 16263 89
all 16264
imp 16265 89
imp 4910 89
imp 16267 3525
imp 3529 16268
spec 225 127 2691
spec 16269 394 16270
= 592 2097
imp 16272 89
all 16273
imp 16274 89
= 3280 6
imp 16276 89
all 16277
imp 16278 89
imp 16279 3529
spec 282 127 2691
spec 16280 394 16281
mp 16275 16282 2691
mp 16266 16271 16283
mp 15874 16284 2691
mp 16200 16262 16285
mp 16196 16286 2691
mp 272 9739 16287
subst 4274 59 64 9717 16288
subst 4274 64 142 16181 16289
mp 1769 2691 16290
intro 16291
= 695 15856
imp 16293 89
all 16294
imp 16295 89
+ 15861 127
= 903 16297
imp 16298 89
all 16299
imp 16300 89
imp 16301 89
imp 16296 16302
imp 16303 89
= 592 16056
imp 16305 89
all 16306
imp 16307 89
+ 16061 142
= 949 16309
imp 16310 89
all 16311
imp 16312 89
imp 16313 89
imp 16308 16314
imp 16315 89
imp 16069 5112
imp 16316 16317
= 184 16105
imp 16319 89
all 16320
imp 16321 89
+ 16110 17
= 956 16323
imp 16324 89
all 16325
imp 16326 89
imp 16327 89
imp 16322 16328
imp 16329 89
imp 16118 119
imp 16330 16331
all 16332
= 184 16140
imp 16334 89
all 16335
imp 16336 89
+ 16145 17
= 3179 16338
imp 16339 89
all 16340
imp 16341 89
imp 16342 89
imp 16337 16343
imp 16344 89
imp 16153 119
imp 16345 16346
all 16347
all 16348
= 3210 492
imp 16350 89
all 16351
imp 16352 89
imp 16353 89
imp 490 16354
imp 16355 89
= 3210 647
imp 16357 89
all 16358
imp 16359 89
imp 16360 89
imp 646 16361
imp 16362 89
imp 16363 119
imp 16356 16364
all 16365
all 16366
all 16367
spec 660 896 2691
spec 16368 720 16369
spec 16349 394 16370
spec 16333 17 16371
spec 16318 1 16372
= 592 9293
imp 16374 89
all 16375
imp 16376 89
+ 9298 142
= 949 16378
imp 16379 89
all 16380
imp 16381 89
imp 16382 89
imp 16377 16383
imp 16384 89
subst 16385 127 394 2691 2691
mp 16304 16373 16386
mp 15869 16387 2691
subst 1501 17 1 16388 6933
= 64 64
= 59 1069
imp 16391 89
spec 16392 5 2691
mp 16390 16393 9496
intro 16394
subst 944 64 142 16181 16395
subst 1777 1 17 16389 16396
mp 1769 2691 16397
intro 16398
mp 15874 16292 16399
intro 16400
dne 16401
mp 1769 2691 16402
intro 16403
gen 16404
mp 15871 15872 16405
intro 16406
dne 16407
mp 5375 2691 16408
intro 16409
gen 16410
mp 15837 15854 16411
intro 16412
dne 16413
intro 16414
intro 16415
gen 16416
gen 16417
intro 16418
gen 16419
intro 16420
intro 16421
gen 16422
mp 15797 15820 16423
mp 15763 15773 16424
intro 16425
intro 16426
intro 16427
gen 16428
gen 16429
gen 16430
gen 16431
gen 16432
gen 16433
mp 1110 15755 16434
intro 16435
imp 927 119
imp 912 16437
all 16438
all 16439
imp 393 16440
all 16441
= 695 2735
imp 16443 89
all 16444
imp 16445 89
+ 2740 127
= 720 16447
imp 16448 89
all 16449
imp 16450 89
imp 16451 89
imp 16446 16452
imp 16453 89
* 591 394
s 16455
= 7 16456
imp 16457 89
all 16458
imp 16459 89
* 1 16456
+ 16461 5
= 542 16462
imp 16463 89
all 16464
imp 16465 89
imp 16466 89
imp 16460 16467
imp 16468 89
imp 16469 768
imp 16454 16470
* 593 720
s 16472
= 184 16473
imp 16474 89
all 16475
imp 16476 89
* 1 16473
+ 16478 17
= 896 16479
imp 16480 89
all 16481
imp 16482 89
imp 16483 89
imp 16477 16484
imp 16485 89
* 593 542
s 16487
= 7 16488
imp 16489 89
all 16490
imp 16491 89
* 1 16488
+ 16493 5
= 549 16494
imp 16495 89
all 16496
imp 16497 89
imp 16498 89
imp 16492 16499
imp 16500 89
imp 16501 119
imp 16486 16502
all 16503
spec 16441 17 2691
mp 2729 16505 3614
spec 16504 5 16506
spec 16471 1 16507
mp 891 16508 2691
mp 654 16509 2691
intro 16510
= 184 1888
imp 16512 89
all 16513
imp 16514 89
+ 1893 17
= 903 16516
imp 16517 89
all 16518
imp 16519 89
imp 16520 89
imp 16515 16521
imp 16522 89
* 1072 549
s 16524
= 7 16525
imp 16526 89
all 16527
imp 16528 89
* 1 16525
+ 16530 5
= 720 16531
imp 16532 89
all 16533
imp 16534 89
imp 16535 89
imp 16529 16536
imp 16537 89
imp 16538 119
imp 16523 16539
all 16540
all 16541
imp 786 16542
imp 16441 16543
all 16544
imp 15809 119
imp 2833 16546
all 16547
all 16548
imp 3845 16549
ind 16441
= 184 2789
imp 16552 89
all 16553
imp 16554 89
+ 2794 17
= 720 16556
imp 16557 89
all 16558
imp 16559 89
imp 16560 89
imp 16555 16561
imp 16562 89
imp 2802 119
imp 16563 16564
all 2847
imp 3002 119
imp 912 16567
all 16568
all 16569
= 949 492
imp 16571 89
all 16572
imp 16573 89
imp 16574 89
imp 490 16575
imp 16576 89
= 949 647
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
imp 646 16582
imp 16583 89
imp 16584 119
imp 16577 16585
all 16586
all 16587
all 16588
spec 660 542 2691
spec 16589 394 16590
spec 16570 0 16591
spec 16566 1 16592
spec 16565 51 16593
mp 15809 16594 2691
mp 861 16595 2691
subst 1205 1 51 16596 2936
= 846 2820
imp 16598 89
all 16599
imp 16600 89
+ 2825 51
= 896 16602
imp 16603 89
all 16604
imp 16605 89
imp 16606 89
imp 16601 16607
imp 16608 89
= 695 2849
imp 16610 89
all 16611
imp 16612 89
+ 2854 127
= 903 16614
imp 16615 89
all 16616
imp 16617 89
imp 16618 89
imp 16613 16619
imp 16620 89
imp 2874 768
imp 16621 16622
* 51 903
s 16624
= 184 16625
imp 16626 89
all 16627
imp 16628 89
* 1 16625
+ 16630 17
= 949 16631
imp 16632 89
all 16633
imp 16634 89
imp 16635 89
imp 16629 16636
imp 16637 89
= 7 16625
imp 16639 89
all 16640
imp 16641 89
+ 16630 5
= 949 16643
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
imp 16642 16648
imp 16649 89
imp 16650 119
imp 16638 16651
all 16652
= 184 3388
imp 16654 89
all 16655
imp 16656 89
+ 3393 17
= 956 16658
imp 16659 89
all 16660
imp 16661 89
imp 16662 89
imp 16657 16663
imp 16664 89
imp 3401 119
imp 16665 16666
all 16667
all 16668
= 3179 492
imp 16670 89
all 16671
imp 16672 89
imp 16673 89
imp 490 16674
imp 16675 89
= 3179 647
imp 16677 89
all 16678
imp 16679 89
imp 16680 89
imp 646 16681
imp 16682 89
imp 16683 119
imp 16676 16684
all 16685
all 16686
all 16687
spec 660 720 2691
spec 16688 549 16689
spec 16669 0 16690
spec 16653 5 16691
spec 16623 51 16692
mp 2833 16693 2691
mp 16609 16694 2691
subst 768 51 1 16597 16695
intro 16696
intro 16697
gen 16698
gen 16699
intro 16700
mp 16550 16551 16701
= 7 3262
imp 16703 89
all 16704
imp 16705 89
+ 3267 5
= 949 16707
imp 16708 89
all 16709
imp 16710 89
imp 16711 89
imp 16706 16712
imp 16713 89
imp 16714 89
all 16715
spec 15840 17 15853
imp 3314 89
all 16718
spec 3022 127 3035
* 4913 3179
s 16721
= 947 16722
imp 16723 89
all 16724
imp 16725 89
* 1 16722
+ 16727 945
= 3210 16728
imp 16729 89
all 16730
imp 16731 89
imp 16732 89
imp 16726 16733
imp 16734 89
* 4913 949
s 16736
= 7 16737
imp 16738 89
all 16739
imp 16740 89
* 1 16737
+ 16742 5
= 956 16743
imp 16744 89
all 16745
imp 16746 89
imp 16747 89
imp 16741 16748
imp 16749 89
imp 16750 89
imp 16735 16751
imp 16752 89
imp 16753 89
imp 944 16754
imp 16755 89
imp 16756 89
imp 941 16757
imp 16758 89
imp 16759 89
all 16760
imp 16761 89
imp 16762 89
all 16763
= 184 3286
imp 16765 89
all 16766
imp 16767 89
+ 3291 17
= 956 16769
imp 16770 89
all 16771
imp 16772 89
imp 16773 89
imp 16768 16774
imp 16775 89
= 695 3338
imp 16777 89
all 16778
imp 16779 89
+ 3343 127
= 3179 16781
imp 16782 89
all 16783
imp 16784 89
imp 16785 89
imp 16780 16786
imp 16787 89
s 1787
+ 16789 1
* 8057 3210
s 16791
= 16790 16792
imp 16793 89
all 16794
imp 16795 89
* 1 16792
+ 16797 1787
= 3236 16798
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
imp 16796 16803
imp 16804 89
* 8057 956
s 16806
= 7 16807
imp 16808 89
all 16809
imp 16810 89
* 1 16807
+ 16812 5
= 3179 16813
imp 16814 89
all 16815
imp 16816 89
imp 16817 89
imp 16811 16818
imp 16819 89
imp 16820 89
imp 16805 16821
imp 16822 89
imp 16823 89
imp 944 16824
imp 16825 89
imp 16826 89
imp 941 16827
imp 16828 89
imp 16829 89
all 16830
imp 16831 89
imp 16832 89
all 16833
imp 16834 89
imp 3366 16835
imp 16788 16836
imp 3336 16837
= 8481 903
imp 16839 89
all 16840
imp 16841 89
* 4181 3179
s 16843
= 184 16844
imp 16845 89
all 16846
imp 16847 89
* 1 16844
+ 16849 17
= 3210 16850
imp 16851 89
all 16852
imp 16853 89
imp 16854 89
imp 16848 16855
imp 16856 89
* 4181 949
s 16858
= 7 16859
imp 16860 89
all 16861
imp 16862 89
* 1 16859
+ 16864 5
= 956 16865
imp 16866 89
all 16867
imp 16868 89
imp 16869 89
imp 16863 16870
imp 16871 89
* 8450 3236
s 16873
= 947 16874
imp 16875 89
all 16876
imp 16877 89
* 1 16874
+ 16879 945
= 15992 16880
imp 16881 89
all 16882
imp 16883 89
imp 16884 89
imp 16878 16885
imp 16886 89
* 8450 3179
s 16888
= 7 16889
imp 16890 89
all 16891
imp 16892 89
* 1 16889
+ 16894 5
= 3210 16895
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
imp 16893 16900
imp 16901 89
imp 16902 89
imp 16887 16903
imp 16904 89
imp 16905 89
imp 944 16906
imp 16907 89
imp 16908 89
imp 941 16909
imp 16910 89
imp 16911 89
all 16912
imp 16913 89
imp 16914 89
all 16915
imp 16916 89
imp 16872 16917
imp 16857 16918
imp 16842 16919
all 16920
* 948 15992
s 16922
= 947 16923
imp 16924 89
all 16925
imp 16926 89
v n17
* 1 16923
+ 16929 945
= 16928 16930
imp 16931 89
all 16932
imp 16933 89
imp 16934 89
imp 16927 16935
imp 16936 89
* 948 3210
s 16938
= 7 16939
imp 16940 89
all 16941
imp 16942 89
* 1 16939
+ 16944 5
= 3236 16945
imp 16946 89
all 16947
imp 16948 89
imp 16949 89
imp 16943 16950
imp 16951 89
imp 16952 89
imp 16937 16953
imp 16954 89
imp 16955 89
imp 944 16956
imp 16957 89
imp 16958 89
imp 941 16959
imp 16960 89
imp 16961 89
all 16962
imp 16963 89
imp 16964 89
all 16965
imp 16966 89
imp 16153 16967
imp 15975 16968
imp 16138 16969
all 16970
all 16971
spec 16972 142 2691
spec 16921 5 16973
spec 16838 1 16974
mp 3284 16975 2691
mp 16776 16976 2691
mp 3314 16977 2691
= 142 127
= 394 142
= 945 1
= 929 1
= 3280 16737
imp 16983 89
all 16984
imp 16985 89
+ 16742 394
= 956 16987
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
imp 16986 16992
imp 16993 89
= 184 16807
imp 16995 89
all 16996
imp 16997 89
+ 16812 17
= 3179 16999
imp 17000 89
all 17001
imp 17002 89
imp 17003 89
imp 16998 17004
imp 17005 89
imp 16820 119
imp 17006 17007
= 184 16889
imp 17009 89
all 17010
imp 17011 89
+ 16894 17
= 3210 17013
imp 17014 89
all 17015
imp 17016 89
imp 17017 89
imp 17012 17018
imp 17019 89
imp 16902 119
imp 17020 17021
all 17022
spec 15991 2097 16013
spec 17023 1 17024
spec 17008 142 17025
mp 16750 17026 2691
mp 16994 17027 2691
= 762 17
imp 17029 89
imp 760 17030
imp 17031 89
imp 17032 89
all 17033
imp 17034 89
imp 389 17035
imp 17036 89
imp 11370 17037
imp 17038 89
imp 17039 1151
imp 5653 17040
all 17041
spec 843 5 2691
spec 17042 1 17043
spec 841 17 17044
mp 944 17045 2691
mp 941 17046 2691
subst 16982 1 142 17028 17047
= 70 929
= 695 16859
imp 17050 89
all 17051
imp 17052 89
+ 16864 127
= 956 17054
imp 17055 89
all 17056
imp 17057 89
imp 17058 89
imp 17053 17059
imp 17060 89
= 592 16844
imp 17062 89
all 17063
imp 17064 89
+ 16849 142
= 3210 17066
imp 17067 89
all 17068
imp 17069 89
imp 17070 89
imp 17065 17071
imp 17072 89
* 4636 3210
s 17074
= 3280 17075
imp 17076 89
all 17077
imp 17078 89
* 1 17075
+ 17080 394
= 3236 17081
imp 17082 89
all 17083
imp 17084 89
imp 17085 89
imp 17079 17086
imp 17087 89
* 4636 956
s 17089
= 7 17090
imp 17091 89
all 17092
imp 17093 89
* 1 17090
+ 17095 5
= 3179 17096
imp 17097 89
all 17098
imp 17099 89
imp 17100 89
imp 17094 17101
imp 17102 89
imp 17103 4910
imp 17088 17104
* 4794 3236
s 17106
= 184 17107
imp 17108 89
all 17109
imp 17110 89
* 1 17107
+ 17112 17
= 15992 17113
imp 17114 89
all 17115
imp 17116 89
imp 17117 89
imp 17111 17118
imp 17119 89
* 4794 3179
s 17121
= 7 17122
imp 17123 89
all 17124
imp 17125 89
* 1 17122
+ 17127 5
= 3210 17128
imp 17129 89
all 17130
imp 17131 89
imp 17132 89
imp 17126 17133
imp 17134 89
imp 17135 119
imp 17120 17136
all 17137
= 4819 903
imp 17139 89
all 17140
imp 17141 89
= 4828 4636
imp 17143 89
all 17144
imp 17145 89
= 8494 5
imp 17147 89
all 17148
imp 17149 89
imp 17150 4832
imp 17146 17151
+ 896 1
= 17153 17
imp 17154 89
all 17155
imp 17156 89
= 17153 5
imp 17158 89
all 17159
imp 17160 89
imp 123 17161
imp 17157 17162
all 17163
spec 140 542 2691
spec 17164 2097 17165
spec 17152 896 17166
mp 4823 17167 4838
mp 16842 17168 2691
mp 17142 2691 17169
spec 17138 127 17170
spec 17105 17 17171
mp 17073 17172 2691
mp 17061 17173 2691
refl 127
law 17175
subst 4290 127 17 17174 17176
subst 17049 17 127 17177 10209
subst 16981 1069 142 17048 17178
= 3332 16722
imp 17180 89
all 17181
imp 17182 89
+ 16727 542
= 3210 17184
imp 17185 89
all 17186
imp 17187 89
imp 17188 89
imp 17183 17189
imp 17190 89
= 8481 16792
imp 17192 89
all 17193
imp 17194 89
+ 16797 549
= 3236 17196
imp 17197 89
all 17198
imp 17199 89
imp 17200 89
imp 17195 17201
imp 17202 89
= 7 16792
imp 17204 89
all 17205
imp 17206 89
+ 16797 5
= 3236 17208
imp 17209 89
all 17210
imp 17211 89
imp 17212 89
imp 17207 17213
imp 17214 89
imp 17215 9572
imp 17203 17216
= 184 16874
imp 17218 89
all 17219
imp 17220 89
+ 16879 17
= 15992 17222
imp 17223 89
all 17224
imp 17225 89
imp 17226 89
imp 17221 17227
imp 17228 89
= 7 16874
imp 17230 89
all 17231
imp 17232 89
+ 16879 5
= 15992 17234
imp 17235 89
all 17236
imp 17237 89
imp 17238 89
imp 17233 17239
imp 17240 89
imp 17241 119
imp 17229 17242
all 17243
* 313 15992
s 17245
= 184 17246
imp 17247 89
all 17248
imp 17249 89
* 1 17246
+ 17251 17
= 16928 17252
imp 17253 89
all 17254
imp 17255 89
imp 17256 89
imp 17250 17257
imp 17258 89
= 7 17246
imp 17260 89
all 17261
imp 17262 89
+ 17251 5
= 16928 17264
imp 17265 89
all 17266
imp 17267 89
imp 17268 89
imp 17263 17269
imp 17270 89
imp 17271 119
imp 17259 17272
all 17273
all 17274
v n18
= 17276 492
imp 17277 89
all 17278
imp 17279 89
imp 17280 89
imp 490 17281
imp 17282 89
= 17276 647
imp 17284 89
all 17285
imp 17286 89
imp 17287 89
imp 646 17288
imp 17289 89
imp 17290 119
imp 17283 17291
all 17292
all 17293
all 17294
spec 660 3179 2691
spec 17295 956 17296
spec 17275 2097 17297
spec 17244 394 17298
spec 17217 3749 17299
mp 17191 17300 2691
mp 16735 17301 2691
subst 9572 3749 142 17179 17302
intro 17303
mp 16750 2691 2691
intro 17305
intro 17306
mp 16752 2691 17307
intro 17308
dne 17309
mp 16750 17304 17310
intro 17311
mp 16735 2691 2691
intro 17313
intro 17314
mp 16752 2691 17315
intro 17316
dne 17317
mp 16735 17312 17318
intro 17319
mp 16753 2691 2691
intro 17321
intro 17322
mp 16755 2691 17323
intro 17324
dne 17325
mp 16753 17320 17326
intro 17327
mp 944 2691 2691
intro 17329
intro 17330
mp 16755 2691 17331
intro 17332
dne 17333
mp 944 17328 17334
intro 17335
mp 16756 2691 2691
intro 17337
intro 17338
mp 16758 2691 17339
intro 17340
dne 17341
mp 16756 17336 17342
intro 17343
mp 941 2691 2691
intro 17345
intro 17346
mp 16758 2691 17347
intro 17348
dne 17349
mp 941 17344 17350
intro 17351
mp 16759 17352 2691
mp 16980 2691 17353
intro 17354
gen 17355
mp 16761 2691 17356
intro 17357
dne 17358
mp 16979 2691 17359
intro 17360
gen 17361
mp 16764 16978 17362
intro 17363
dne 17364
mp 6924 2691 17365
intro 17366
gen 17367
mp 16719 16720 17368
intro 17369
dne 17370
mp 37 2691 17371
intro 17372
gen 17373
mp 16716 16717 17374
intro 17375
dne 17376
intro 17377
intro 17378
gen 17379
gen 17380
intro 17381
intro 17382
gen 17383
mp 16545 16702 17384
mp 16442 16511 17385
intro 17386
intro 17387
intro 17388
intro 17389
intro 17390
gen 17391
gen 17392
gen 17393
gen 17394
gen 17395
gen 17396
gen 17397
mp 1013 16436 17398
intro 17399
= 161 1
= 161 1620
= 762 127
imp 17403 89
imp 760 17404
imp 17405 89
imp 17406 89
all 17407
imp 17408 89
imp 389 17409
imp 17410 89
imp 11370 17411
imp 17412 89
= 162 127
imp 17414 89
imp 760 17415
imp 17416 89
imp 17417 89
all 17418
imp 17419 89
imp 389 17420
imp 17421 89
imp 10955 17422
imp 17423 89
imp 3950 780
= 14829 142
imp 17426 89
imp 3040 17427
imp 17428 89
imp 17429 89
all 17430
imp 17431 89
imp 5665 17432
imp 17433 89
imp 17425 17434
imp 17435 89
imp 3950 206
imp 3040 12890
imp 17438 89
imp 17439 89
all 17440
imp 17441 89
imp 5665 17442
imp 17443 89
imp 17437 17444
imp 17445 89
imp 17446 768
imp 17436 17447
imp 10152 781
= 12901 394
imp 17450 89
imp 3099 17451
imp 17452 89
imp 17453 89
all 17454
imp 17455 89
imp 10626 17456
imp 17457 89
imp 17449 17458
imp 17459 89
imp 10152 206
= 11207 394
imp 17462 89
imp 3099 17463
imp 17464 89
imp 17465 89
all 17466
imp 17467 89
imp 10626 17468
imp 17469 89
imp 17461 17470
imp 17471 89
imp 17472 119
imp 17460 17473
all 17474
= 787 542
imp 17476 89
imp 786 17477
imp 17478 89
imp 17479 89
all 17480
imp 17481 89
imp 523 17482
imp 17483 89
imp 782 17484
imp 17485 89
= 800 542
imp 17487 89
imp 786 17488
imp 17489 89
imp 17490 89
all 17491
imp 17492 89
imp 523 17493
imp 17494 89
imp 799 17495
imp 17496 89
imp 17497 119
imp 17486 17498
all 17499
all 17500
spec 816 17 2691
spec 17501 127 17502
spec 17475 5 17503
spec 17448 1 17504
mp 17424 17505 2691
+ 268 0
= 17507 17
imp 17508 89
imp 389 17509
imp 17510 89
imp 3040 12922
imp 17512 89
imp 17513 89
all 17514
imp 17515 89
imp 5665 17516
imp 17517 89
imp 10982 17518
imp 17519 89
imp 17406 17520
imp 17439 17460
all 17522
imp 10896 17486
all 17524
all 17525
spec 826 17 2691
spec 17526 127 17527
spec 17523 1 17528
spec 17521 0 17529
mp 389 2691 3834
+ 761 0
= 17532 1
subst 10161 268 2532 10383 7094
+ 2532 0
add0 2532
law 17536
= 17532 7695
refl 17507
law 17539
subst 17538 268 2532 10383 17540
subst 17533 17535 2532 17537 17541
subst 17533 2532 268 17534 17542
subst 17533 268 17 2691 17543
mp 17508 17531 17544
intro 17545
mp 17511 17530 17546
mp 17413 17506 17547
subst 17402 5 1 17548 12661
subst 17401 268 17 2691 17549
mp 10233 2691 17550
intro 17551
* 0 17
= 17553 1
= 11131 1
= 11131 64
subst 4290 127 0 2691 17176
subst 17556 0 127 17557 14440
subst 17555 268 17 2691 17558
subst 14438 48 0 14437 14440
subst 17554 0 48 17560 11132
subst 17554 48 17 17559 17561
= 161 2591
subst 17563 127 0 2691 12661
subst 17401 11131 17 17562 17564
mp 10233 2691 17565
intro 17566
mp 2584 17552 17567
intro 17568
dne 17569
mp 10233 2691 17570
intro 17571
gen 17572
mp 271 2691 17573
intro 17574
dne 17575
intro 17576
intro 17577
gen 17578
gen 17579
gen 17580
mp 844 17400 17581
intro 17582
mp 782 2691 13239
spec 792 1 2691
mp 822 17585 2691
intro 17586
intro 17587
mp 795 17584 17588
intro 17589
intro 17590
gen 17591
gen 17592
gen 17593
gen 17594
mp 827 17583 17595
intro 17596
mp 523 11159 10572
mp 10963 2691 2691
intro 17599
intro 17600
mp 10965 2691 17601
intro 17602
dne 17603
mp 389 17604 3834
imp 6924 202
= 14829 542
imp 17607 89
imp 3040 17608
imp 17609 89
imp 16979 769
imp 17611 89
imp 17610 17612
imp 11190 17613
spec 11218 17 11270
spec 17614 1 17615
mp 11185 17616 2691
mp 10959 17617 2691
mp 6924 2691 2691
intro 17619
intro 17620
mp 17606 17618 17621
intro 17622
dne 17623
intro 17624
mp 10956 2691 2691
intro 17626
intro 17627
mp 10958 2691 17628
intro 17629
dne 17630
mp 10956 17625 17631
intro 17632
mp 10958 2691 9530
intro 17634
dne 17635
mp 760 17633 17636
intro 17637
mp 10959 17638 2691
mp 6924 2691 17639
intro 17640
gen 17641
mp 10961 17605 17642
intro 17643
dne 17644
intro 17645
mp 788 17646 11328
intro 17647
mp 786 17648 11336
intro 17649
mp 791 17650 2691
mp 37 2691 17651
intro 17652
gen 17653
mp 793 17598 17654
intro 17655
dne 17656
mp 119 2691 17657
intro 17658
mp 799 2691 2691
intro 17660
intro 17661
mp 810 2691 17662
intro 17663
dne 17664
mp 780 17665 2691
subst 1205 1 0 17666 2936
mp 782 2691 2691
intro 17668
intro 17669
mp 797 2691 17670
intro 17671
dne 17672
mp 780 17673 2691
subst 768 0 1 17667 17674
mp 119 2691 17675
intro 17676
mp 1760 17659 17677
intro 17678
dne 17679
intro 17680
intro 17681
gen 17682
gen 17683
gen 17684
gen 17685
mp 817 17597 17686
intro 17687
= 394 208
imp 17689 89
all 17690
spec 367 142 2691
imp 3674 259
imp 7165 17693
spec 5596 183 5597
spec 17694 142 17695
spec 13226 17 13227
mp 3845 17697 3847
mp 7161 17696 17698
intro 11283
intro 17700
mp 755 2691 17701
intro 17702
dne 17703
mp 750 17699 17704
mp 5665 17692 17705
= 142 17
imp 767 89
imp 17707 17708
imp 17709 89
= 592 6
imp 17711 89
all 17712
imp 17713 89
* 208 142
+ 17715 127
= 17716 542
imp 17717 89
imp 17714 17718
imp 17719 89
* 208 17
+ 17721 5
= 17722 542
imp 17723 89
imp 188 17724
imp 17725 89
= 128 394
imp 17727 89
all 17728
imp 17729 89
= 8 542
imp 17731 89
all 17732
imp 17733 89
imp 17734 9567
imp 3540 17735
spec 229 142 2691
spec 17736 17 17737
* 6 127
+ 17739 17
= 17740 549
+ 58 142
= 17742 549
imp 17743 393
imp 17741 17744
imp 13862 17745
= 592 313
imp 17747 89
all 17748
imp 17749 89
+ 2007 127
= 17751 720
+ 2245 394
= 17753 720
imp 17754 219
imp 17752 17755
imp 17750 17756
all 17757
= 3280 591
imp 17759 89
all 17760
imp 17761 89
+ 6000 142
= 17763 896
= 617 896
imp 17765 219
imp 17764 17766
imp 17762 17767
all 17768
all 17769
= 599 903
= 602 903
imp 17772 219
imp 17771 17773
imp 597 17774
all 17775
all 17776
all 17777
= 599 949
= 602 949
imp 17780 219
imp 17779 17781
imp 597 17782
all 17783
all 17784
all 17785
all 17786
spec 611 542 2691
spec 17787 1 17788
spec 17778 5 17789
spec 17770 127 17790
spec 17758 17 17791
spec 17746 142 17792
mp 188 17793 2691
mp 17723 17794 2691
mp 17717 17795 2691
mp 14032 17738 17796
= 3280 183
imp 17798 89
all 17799
imp 17800 89
+ 1912 142
= 17802 549
+ 58 17
= 17804 549
imp 17805 17734
imp 17803 17806
imp 17801 17807
= 3332 313
imp 17809 89
all 17810
imp 17811 89
+ 2007 394
= 17813 720
+ 2245 127
= 17815 720
imp 17816 219
imp 17814 17817
imp 17812 17818
all 17819
= 8481 591
imp 17821 89
all 17822
imp 17823 89
+ 6000 542
= 17825 896
imp 17826 17766
imp 17824 17827
all 17828
all 17829
spec 17778 127 17789
spec 17830 5 17831
spec 17820 142 17832
spec 17808 17 17833
mp 17714 17834 2691
mp 17717 17835 2691
mp 17723 17836 2691
mp 17730 17797 17837
mp 17707 2691 17838
+ 17715 5
= 17716 17840
= 6392 42
imp 17842 17707
= 6585 13
imp 17844 11212
all 17845
spec 46 127 2691
spec 17846 5 17847
spec 17843 17715 17848
= 17802 1
= 17740 17804
refl 142
law 17852
subst 4301 142 17 17838 17853
refl 17722
law 17855
subst 17851 17 142 17854 17856
= 1 17740
subst 17858 17722 542 2691 17856
subst 8522 17722 17840 17857 17859
subst 17850 542 17840 17860 2691
mp 17841 17849 17861
mp 767 17839 17862
intro 17863
intro 17864
mp 17723 2691 2691
intro 17866
intro 17867
mp 17725 2691 17868
intro 17869
dne 17870
mp 17723 17865 17871
intro 17872
mp 188 2691 2691
intro 17874
intro 17875
mp 17725 2691 17876
intro 17877
dne 17878
mp 188 17873 17879
intro 17880
+ 2532 17
= 17882 549
imp 17883 89
imp 3664 17884
imp 17885 89
subst 17886 394 208 2691 2691
mp 17726 17881 17887
intro 17888
mp 17717 2691 2691
intro 17890
intro 17891
mp 17719 2691 17892
intro 17893
dne 17894
mp 17717 17889 17895
intro 17896
mp 17714 2691 2691
intro 17898
intro 17899
mp 17719 2691 17900
intro 17901
dne 17902
mp 17714 17897 17903
intro 17904
+ 4216 142
= 17906 549
imp 17907 89
imp 3525 17908
imp 17909 89
subst 17910 394 208 2691 2691
mp 17720 17905 17911
mp 17710 2691 17912
intro 17913
gen 17914
mp 17691 17706 17915
intro 17916
dne 17917
intro 17918
intro 17919
gen 17920
gen 17921
gen 17922
gen 17923
gen 17924
gen 17925
mp 779 17688 17926
intro 17927
imp 393 298
imp 259 17929
all 17930
+ 394 17
+ 17932 1
= 17933 5
imp 17934 89
all 17935
imp 17936 89
imp 17937 89
imp 17931 17938
imp 17939 89
imp 17940 89
imp 259 17941
imp 17942 89
imp 17943 89
all 17944
+ 542 127
+ 17946 1
= 17947 5
imp 17948 89
all 17949
imp 17950 89
imp 17951 89
imp 301 17952
imp 17953 89
imp 17954 89
imp 259 17955
imp 17956 89
imp 17957 89
all 17958
imp 17959 89
spec 311 128 2691
spec 17960 5 17961
imp 2056 355
imp 2214 17963
all 17964
all 17965
imp 17966 89
imp 2274 17967
imp 17968 89
imp 17969 89
all 17970
imp 17971 89
imp 17972 89
all 17973
imp 17974 89
imp 729 680
imp 713 17976
all 17977
all 17978
imp 17979 89
all 17980
imp 3947 298
imp 259 17982
all 17983
imp 2056 680
imp 2214 17985
all 17986
all 17987
imp 17988 89
all 17989
imp 17990 89
imp 3540 17991
imp 17984 17992
imp 259 17993
imp 3078 680
imp 541 17995
all 17996
all 17997
imp 17998 89
all 17999
imp 18000 89
imp 16242 18001
imp 301 18002
imp 259 18003
all 18004
= 949 551
imp 18006 89
all 18007
imp 18008 89
imp 18009 89
imp 548 18010
imp 18011 89
imp 18012 680
imp 541 18013
all 18014
all 18015
imp 18016 89
all 18017
imp 18018 89
imp 4832 18019
imp 301 18020
imp 259 18021
all 18022
all 18023
spec 693 142 2691
spec 18024 127 18025
spec 18005 17 18026
spec 17994 1 18027
mp 259 18028 2691
mp 17931 18029 2691
= 3494 17932
imp 18031 89
all 18032
imp 18033 89
= 3532 17946
imp 18035 89
all 18036
imp 18037 89
imp 17951 3540
imp 18038 18039
= 4819 17
imp 18041 89
all 18042
imp 18043 89
imp 123 16242
imp 18044 18045
all 18046
spec 140 142 2691
spec 18047 6536 18048
spec 18040 1 18049
= 6536 6536
spec 18032 5 2691
refl 6536
law 18053
mp 18051 18052 18054
intro 18055
mp 18034 18050 18056
mp 17937 18057 2691
mp 3529 18030 18058
imp 3078 355
imp 2338 18060
all 18061
all 18062
imp 18063 89
imp 6143 18064
imp 18065 89
imp 18066 89
all 18067
imp 18068 89
imp 18069 89
all 18070
imp 18071 89
= 592 7870
imp 18073 89
all 18074
imp 18075 89
* 1 7870
+ 18077 142
= 5 18078
imp 18079 89
all 18080
imp 18081 89
imp 18082 89
imp 18076 18083
imp 18084 89
= 142 1034
imp 18086 89
all 18087
imp 18088 89
imp 18089 89
imp 1032 18090
imp 18091 89
= 127 1034
imp 18093 89
all 18094
imp 18095 89
imp 18096 89
imp 1032 18097
imp 18098 89
imp 18092 18099
imp 2214 18100
all 18101
all 18102
imp 18103 89
imp 18085 18104
imp 18105 89
imp 18106 89
all 18107
imp 3947 446
imp 259 18109
all 18110
imp 17734 527
imp 259 18112
all 18113
* 2097 142
s 18115
= 184 18116
imp 18117 89
all 18118
imp 18119 89
* 1 18116
+ 18121 17
= 5 18122
imp 18123 89
all 18124
imp 18125 89
imp 18126 89
imp 18120 18127
imp 18128 89
= 394 551
imp 18130 89
all 18131
imp 18132 89
imp 18133 89
imp 548 18134
imp 18135 89
imp 18136 565
imp 2338 18137
all 18138
all 18139
imp 18140 89
imp 18129 18141
imp 18142 89
imp 18143 89
all 18144
imp 18145 89
imp 294 18146
imp 18114 18147
imp 523 18148
imp 294 398
imp 259 18150
all 18151
= 5 4948
imp 18153 89
all 18154
imp 18155 89
imp 18156 89
imp 4947 18157
imp 18158 89
= 542 722
imp 18160 89
all 18161
imp 18162 89
imp 18163 89
imp 719 18164
imp 18165 89
= 127 722
imp 18167 89
all 18168
imp 18169 89
imp 18170 89
imp 719 18171
imp 18172 89
imp 18166 18173
imp 541 18174
all 18175
all 18176
imp 18177 89
imp 18159 18178
imp 18179 89
imp 18180 89
all 18181
imp 18182 89
imp 393 18183
imp 18152 18184
imp 389 18185
all 18186
spec 581 1 2691
spec 580 5 18188
spec 18187 127 18189
spec 18149 17 18190
mp 255 18191 2691
mp 18111 18192 2691
= 17947 17
imp 18194 89
all 18195
imp 18196 89
= 128 17946
imp 18198 89
all 18199
imp 18200 89
+ 549 142
= 143 18202
imp 18203 89
all 18204
imp 18205 89
+ 18202 1
= 18207 5
imp 18208 89
all 18209
imp 18210 89
imp 18211 665
imp 18206 18212
spec 14391 17932 14392
spec 18213 5 18214
+ 17 394
= 18216 17932
spec 18199 394 2691
spec 12295 394 12296
mp 18217 18218 18219
intro 18220
mp 18201 18215 18221
mp 18197 18222 2691
mp 132 18193 18223
= 3332 4565
imp 18225 89
all 18226
imp 18227 89
+ 4570 542
= 17 18229
imp 18230 89
all 18231
imp 18232 89
imp 18233 89
imp 18228 18234
imp 18235 89
imp 3019 355
imp 3567 18237
all 18238
all 18239
imp 18240 89
imp 18236 18241
imp 18242 89
imp 18243 89
all 18244
imp 18245 89
imp 18246 89
all 18247
imp 18248 89
spec 18247 1 2691
imp 2056 18099
imp 2214 18251
all 18252
all 18253
imp 18254 89
imp 18085 18255
imp 18256 89
spec 18067 17 2691
mp 18085 2691 2691
= 394 1061
imp 18260 89
all 18261
imp 18262 89
imp 18263 89
imp 1060 18264
imp 18265 89
= 142 1061
imp 18267 89
all 18268
imp 18269 89
imp 18270 89
imp 1060 18271
imp 18272 89
imp 18266 18273
imp 4827 18274
= 394 722
imp 18276 89
all 18277
imp 18278 89
imp 18279 89
imp 719 18280
imp 18281 89
imp 18166 18282
imp 3567 18283
all 18284
spec 18285 5 2691
spec 18275 1 18286
mp 2214 18287 2691
imp 3002 18266
imp 4827 18289
imp 3019 18166
imp 3567 18291
all 18292
spec 18293 5 2691
spec 18290 1 18294
mp 2214 18295 2691
mp 2056 18296 2691
mp 18092 18288 18297
intro 18298
intro 18299
gen 18300
gen 18301
mp 18254 18259 18302
intro 18303
mp 18257 18258 18304
intro 18305
mp 18069 18250 18306
intro 18307
intro 18308
mp 18103 2691 2691
intro 18310
intro 18311
mp 18105 2691 18312
intro 18313
dne 18314
mp 18103 18309 18315
intro 18316
intro 18259
intro 18318
mp 18105 2691 18319
intro 18320
dne 18321
mp 18085 18317 18322
intro 18323
mp 18106 18324 2691
mp 18249 2691 18325
intro 18326
gen 18327
mp 18108 18224 18328
intro 18329
dne 18330
mp 18072 2691 18331
intro 18332
gen 18333
mp 17981 18059 18334
intro 18335
dne 18336
intro 18337
mp 17937 2691 2691
intro 18339
intro 18340
mp 17939 2691 18341
intro 18342
dne 18343
mp 17937 18338 18344
intro 18345
mp 17931 2691 2691
intro 18347
intro 18348
mp 17939 2691 18349
intro 18350
dne 18351
mp 17931 18346 18352
intro 18353
mp 17940 2691 2691
intro 18355
intro 18356
mp 17942 2691 18357
intro 18358
dne 18359
mp 17940 18354 18360
intro 18361
mp 17942 2691 3580
intro 18363
dne 18364
mp 259 18362 18365
intro 18366
mp 17943 18367 2691
mp 17975 2691 18368
intro 18369
gen 18370
mp 17945 17962 18371
intro 18372
dne 18373
gen 18374
gen 18375
gen 18376
gen 18377
mp 746 17928 18378
intro 18379
imp 729 18099
imp 1097 18381
all 18382
all 18383
imp 18384 89
all 18385
imp 18386 89
imp 294 18387
all 18388
spec 18388 5 2691
mp 3656 18390 3691
intro 18391
imp 15789 18381
all 18393
all 18394
imp 18395 89
all 18396
imp 18397 89
imp 453 18398
imp 18388 18399
all 18400
imp 2006 681
all 18402
all 18403
imp 18404 89
all 18405
imp 18406 89
imp 5336 18407
ind 18388
= 0 348
imp 18410 89
all 18411
imp 18412 89
imp 18413 89
imp 337 18414
imp 18415 89
imp 1041 18416
imp 2006 18417
all 18418
all 18419
spec 18405 0 2691
mp 18420 18421 9055
intro 18422
intro 18423
mp 18408 18409 18424
mp 294 2691 2691
imp 2056 565
imp 7054 18427
all 18428
all 18429
imp 18430 89
all 18431
imp 18432 89
imp 1068 89
all 18434
imp 729 89
all 18436
imp 18437 89
= 896 348
imp 18439 89
all 18440
imp 18441 89
imp 18442 89
imp 337 18443
imp 18444 89
imp 18445 89
all 18446
imp 18447 89
all 18448
spec 365 394 2691
spec 18449 142 18450
spec 18438 5 18451
imp 3078 18173
imp 2101 18453
all 18454
all 18455
imp 18456 89
all 18457
imp 18458 89
= 184 16456
imp 18460 89
all 18461
imp 18462 89
+ 16461 17
= 5 18464
imp 18465 89
all 18466
imp 18467 89
imp 18468 89
imp 18463 18469
imp 18470 89
imp 18282 18173
imp 713 18472
all 18473
all 18474
imp 18475 89
imp 18471 18476
imp 18477 89
imp 18478 89
all 18479
imp 3947 1777
imp 259 18481
all 18482
= 184 16488
imp 18484 89
all 18485
imp 18486 89
+ 16493 17
= 5 18488
imp 18489 89
all 18490
imp 18491 89
imp 18492 89
imp 18487 18493
imp 18494 89
= 542 2049
imp 18496 89
all 18497
imp 18498 89
imp 18499 89
imp 2047 18500
imp 18501 89
= 127 2049
imp 18503 89
all 18504
imp 18505 89
imp 18506 89
imp 2047 18507
imp 18508 89
imp 18502 18509
imp 2214 18510
all 18511
all 18512
imp 18513 89
imp 18495 18514
imp 18515 89
imp 18516 89
all 18517
imp 18518 89
imp 3947 18519
imp 18483 18520
imp 5665 18521
imp 294 4335
imp 259 18523
all 18524
= 5 8766
imp 18526 89
all 18527
imp 18528 89
imp 18529 89
imp 8765 18530
imp 18531 89
= 549 3071
imp 18533 89
all 18534
imp 18535 89
imp 18536 89
imp 3069 18537
imp 18538 89
= 127 3071
imp 18540 89
all 18541
imp 18542 89
imp 18543 89
imp 3069 18544
imp 18545 89
imp 18539 18546
imp 541 18547
all 18548
all 18549
imp 18550 89
imp 18532 18551
imp 18552 89
imp 18553 89
all 18554
imp 18555 89
imp 17734 18556
imp 18525 18557
imp 10626 18558
all 18559
= 720 551
imp 18561 89
all 18562
imp 18563 89
imp 18564 89
imp 548 18565
imp 18566 89
imp 18567 565
imp 541 18568
all 18569
all 18570
imp 18571 89
imp 537 18572
imp 18573 89
imp 18574 89
all 18575
imp 18576 89
imp 294 18577
imp 530 18578
imp 523 18579
all 18580
all 18581
spec 581 5 2691
spec 18582 127 18583
spec 18560 17 18584
spec 18522 1 18585
mp 389 18586 2691
= 8 549
imp 18588 89
all 18589
imp 18590 89
imp 18591 1777
imp 259 18592
spec 18593 1 2691
mp 259 18594 2691
imp 3529 123
imp 2754 18596
spec 140 1 2691
spec 139 127 18598
spec 18597 394 18599
mp 393 18600 2691
mp 16266 18601 2691
mp 17734 18595 18602
intro 18603
intro 18604
gen 18605
mp 401 18587 18606
= 4819 142
imp 18608 89
all 18609
imp 18610 89
imp 4832 123
imp 8417 18612
spec 139 542 18598
spec 18613 127 18614
= 8 720
imp 18616 89
all 18617
imp 18618 89
imp 2748 18619
= 8 896
imp 18621 89
all 18622
imp 18623 89
imp 2056 18624
all 18625
= 8 903
imp 18627 89
all 18628
imp 18629 89
imp 8754 18630
all 18631
all 18632
spec 586 542 2691
spec 18633 394 18634
spec 18626 17 18635
spec 18620 1 18636
mp 1068 18637 2691
mp 18591 18615 18638
mp 18611 18639 2691
mp 393 18607 18640
imp 3019 18509
imp 4185 18642
all 18643
all 18644
imp 18645 89
all 18646
imp 18647 89
spec 18646 1 2691
= 5 394
imp 18650 89
= 695 549
imp 18652 89
all 18653
imp 18654 89
= 542 8837
imp 18656 89
all 18657
imp 18658 89
imp 18659 89
imp 8836 18660
imp 18661 89
= 142 8837
imp 18663 89
all 18664
imp 18665 89
imp 18666 89
imp 8836 18667
imp 18668 89
imp 18662 18669
imp 18655 18670
= 394 3071
imp 18672 89
all 18673
imp 18674 89
imp 18675 89
imp 3069 18676
imp 18677 89
imp 18539 18678
imp 2338 18679
all 18680
spec 18681 5 2691
spec 18671 1 18682
mp 713 18683 2691
imp 2904 18662
imp 18655 18685
imp 8324 18539
imp 2338 18687
all 18688
spec 18689 5 2691
spec 18686 1 18690
mp 713 18691 2691
mp 3078 18692 2691
mp 18282 18684 18693
intro 18694
spec 8419 394 8420
spec 7625 394 7626
mp 2101 18697 2691
mp 10552 18696 18698
mp 18651 18699 2691
mp 713 18695 18700
mp 18173 2691 18701
intro 18702
= 184 9241
imp 18704 89
all 18705
imp 18706 89
+ 9246 17
= 142 18708
imp 18709 89
all 18710
imp 18711 89
imp 18712 89
imp 18707 18713
imp 18714 89
subst 1399 5 394 2691 3712
* 4181 720
s 18717
= 7 18718
imp 18719 89
all 18720
imp 18721 89
* 1 18718
+ 18723 5
= 142 18724
imp 18725 89
all 18726
imp 18727 89
imp 18728 89
imp 18722 18729
imp 18730 89
= 592 15856
imp 18732 89
all 18733
imp 18734 89
+ 15861 142
= 903 18736
imp 18737 89
all 18738
imp 18739 89
imp 18740 89
imp 18735 18741
imp 18742 89
= 3280 16056
imp 18744 89
all 18745
imp 18746 89
+ 16061 394
= 949 18748
imp 18749 89
all 18750
imp 18751 89
imp 18752 89
imp 18747 18753
imp 18754 89
imp 16069 4910
imp 18755 18756
spec 16333 127 16371
spec 18757 1 18758
mp 18743 18759 2691
mp 15869 18760 2691
subst 18731 127 1 18761 2691
intro 18762
= 184 9293
imp 18764 89
all 18765
imp 18766 89
+ 9298 17
= 949 18768
imp 18769 89
all 18770
imp 18771 89
imp 18772 89
imp 18767 18773
imp 18774 89
subst 4336 394 5 18716 9601
subst 18775 5 394 18776 2691
mp 15869 18763 18777
subst 18715 394 5 18716 18778
mp 18173 2691 18779
intro 18780
mp 18651 18703 18781
intro 18782
dne 18783
intro 18784
intro 18785
gen 18786
gen 18787
mp 18456 18649 18788
intro 18789
intro 18790
mp 18475 2691 2691
intro 18792
intro 18793
mp 18477 2691 18794
intro 18795
dne 18796
mp 18475 18791 18797
intro 18798
mp 18471 2691 2691
intro 18800
intro 18801
mp 18477 2691 18802
intro 18803
dne 18804
mp 18471 18799 18805
intro 18806
mp 18478 18807 2691
mp 18648 2691 18808
intro 18809
gen 18810
mp 18480 18641 18811
intro 18812
dne 18813
mp 18459 2691 18814
intro 18815
gen 18816
mp 18435 18452 18817
intro 18818
dne 18819
mp 18433 2691 18820
intro 18821
gen 18822
mp 18386 18426 18823
intro 18824
dne 18825
intro 18826
imp 201 123
imp 15125 18828
spec 139 208 18598
spec 18829 17 18830
spec 117 1 2691
mp 117 18831 18832
mp 453 18833 2691
mp 294 18827 18834
intro 18835
intro 18836
gen 18837
mp 18401 18425 18838
mp 18389 18392 18839
intro 18840
intro 18841
intro 18842
gen 18843
gen 18844
gen 18845
gen 18846
mp 694 18380 18847
intro 18848
+ 500 5
= 18850 394
imp 18851 89
all 18852
imp 18853 89
imp 18854 89
imp 646 18855
imp 18856 89
+ 500 17
= 18858 394
imp 18859 89
all 18860
imp 18861 89
imp 18862 89
imp 490 18863
imp 18864 89
= 695 16456
imp 18866 89
all 18867
imp 18868 89
* 16456 1
+ 18870 127
= 18871 542
imp 18872 89
all 18873
imp 18874 89
imp 18875 89
imp 18869 18876
imp 18877 89
+ 18870 5
= 18879 542
imp 18880 89
all 18881
imp 18882 89
imp 18883 89
imp 16460 18884
imp 18885 89
imp 18886 768
imp 18878 18887
* 16488 1
+ 18889 17
= 18890 549
imp 18891 89
all 18892
imp 18893 89
imp 18894 89
imp 18487 18895
imp 18896 89
+ 18889 5
= 18898 549
imp 18899 89
all 18900
imp 18901 89
imp 18902 89
imp 16492 18903
imp 18904 89
imp 18905 119
imp 18897 18906
all 18907
= 617 720
imp 18909 89
all 18910
imp 18911 89
imp 18912 89
imp 616 18913
imp 18914 89
= 319 720
imp 18916 89
all 18917
imp 18918 89
imp 18919 89
imp 317 18920
imp 18921 89
imp 18922 119
imp 18915 18923
all 18924
all 18925
spec 636 142 2691
spec 18926 332 18927
spec 18908 5 18928
spec 18888 1 18929
imp 16469 18886
* 544 1
+ 18932 5
= 18933 549
imp 18934 89
all 18935
imp 18936 89
imp 18937 89
imp 548 18938
imp 18939 89
imp 558 18940
all 18941
= 720 348
imp 18943 89
all 18944
imp 18945 89
imp 18946 89
imp 337 18947
imp 18948 89
= 339 720
imp 18950 89
all 18951
imp 18952 89
imp 18953 89
imp 337 18954
imp 18955 89
imp 18949 18956
all 18957
all 18958
spec 641 142 2691
spec 18959 127 18960
spec 18942 17 18961
spec 18931 5 18962
mp 499 18963 2691
mp 18865 18930 18964
spec 18931 1 18962
mp 654 18966 2691
mp 18857 18965 18967
intro 18968
intro 18969
gen 18970
gen 18971
gen 18972
gen 18973
gen 18974
mp 661 18849 18975
intro 18976
mp 337 2691 2691
intro 18978
intro 18979
mp 354 2691 18980
intro 18981
dne 18982
mp 337 2691 18983
mp 352 2691 2691
intro 18985
intro 18986
mp 354 2691 18987
intro 18988
dne 18989
spec 18860 1 2691
* 458 5
+ 18992 17
= 18993 1
subst 4301 142 348 2691 17853
= 18993 42
= 500 491
spec 66 333 2691
spec 18997 1 18998
refl 339
law 19000
subst 18996 338 347 18999 19001
subst 18994 348 142 18995 19002
mp 340 18991 19003
intro 19004
mp 18862 2691 19005
intro 19006
gen 19007
mp 351 18990 19008
intro 19009
dne 19010
mp 343 18984 19011
intro 19012
intro 19013
gen 19014
gen 19015
gen 19016
gen 19017
mp 642 18977 19018
intro 19019
imp 603 89
all 19021
+ 598 17
= 599 19023
= 6392 12294
imp 19025 16979
spec 17846 17 17847
spec 19026 598 19027
+ 4598 142
= 19029 1
+ 6912 127
+ 4598 127
= 19031 19032
= 695 593
imp 19034 89
all 19035
imp 19036 89
+ 2218 127
= 19038 542
+ 6912 142
= 19040 542
imp 19041 219
imp 19039 19042
imp 16275 19043
= 3280 4181
imp 19045 89
all 19046
imp 19047 89
+ 2342 142
= 19049 549
* 2097 1
+ 19051 394
= 19052 549
imp 19053 219
imp 19050 19054
imp 19048 19055
all 19056
= 3332 4636
imp 19058 89
all 19059
imp 19060 89
+ 4564 394
= 19062 720
* 4181 1
+ 19064 17
= 19065 720
imp 19066 219
imp 19063 19067
imp 19061 19068
all 19069
all 19070
= 592 4794
imp 19072 89
all 19073
imp 19074 89
+ 4637 127
= 19076 896
* 4636 1
+ 19078 17
= 19079 896
imp 19080 219
imp 19077 19081
imp 19075 19082
all 19083
all 19084
all 19085
all 17778
spec 611 394 2691
spec 19087 142 19088
spec 19086 17 19089
spec 19071 127 19090
spec 19057 1 19091
spec 19044 5 19092
mp 19037 19093 2691
mp 603 19094 2691
mp 600 19095 2691
mp 123 13391 19096
= 3280 2097
imp 19098 89
all 19099
imp 19100 89
= 19029 542
= 19031 542
imp 19103 294
imp 19102 19104
imp 19101 19105
= 3332 4181
imp 19107 89
all 19108
imp 19109 89
+ 2342 394
= 19111 549
+ 19051 142
= 19113 549
imp 19114 219
imp 19112 19115
imp 19110 19116
all 19117
= 8481 4636
imp 19119 89
all 19120
imp 19121 89
+ 4564 542
= 19123 720
imp 19124 19067
imp 19122 19125
all 19126
all 19127
spec 19086 127 19089
spec 19128 17 19129
spec 19118 5 19130
spec 19106 1 19131
mp 597 19132 2691
mp 600 19133 2691
mp 603 19134 2691
mp 219 19097 19135
subst 1399 5 1 19136 3712
subst 1205 1 5 19137 2936
refl 19023
law 19139
subst 19033 5 1 19138 19140
= 1 19038
refl 602
law 19143
subst 19142 602 394 2691 19144
subst 9572 602 19023 19141 19145
subst 19030 394 19023 19146 2691
mp 19024 19028 19147
mp 6924 2691 19148
intro 19149
gen 19150
mp 19022 2691 19151
intro 19152
dne 19153
mp 37 2691 19154
intro 19155
gen 19156
mp 620 2691 19157
intro 19158
dne 19159
intro 19160
mp 628 2691 2691
intro 19162
intro 19163
mp 630 2691 19164
intro 19165
dne 19166
mp 628 19161 19167
intro 19168
mp 317 2691 2691
intro 19170
intro 19171
mp 630 2691 19172
intro 19173
dne 19174
mp 317 19169 19175
intro 19176
mp 631 19177 2691
intro 19178
mp 621 2691 2691
intro 19180
intro 19181
mp 623 2691 19182
intro 19183
dne 19184
mp 621 19179 19185
intro 19186
intro 13307
intro 19188
mp 623 2691 19189
intro 19190
dne 19191
mp 616 19187 19192
intro 19193
mp 624 19194 2691
intro 19195
intro 19196
gen 19197
gen 19198
gen 19199
gen 19200
mp 637 19020 19201
intro 19202
s 19029
+ 19204 1
= 19205 19029
imp 19206 89
all 19207
imp 19208 89
spec 196 599 2691
+ 19038 1
= 19211 19029
imp 19212 89
all 19213
imp 19214 89
= 19205 19038
imp 19216 89
all 19217
imp 19218 89
+ 4989 394
s 19220
+ 19221 1
+ 13771 142
= 19222 19223
imp 19224 89
all 19225
imp 19226 89
+ 19223 1
= 19228 5
imp 19229 89
all 19230
imp 19231 89
= 19222 5
imp 19233 89
all 19234
imp 19235 89
imp 19232 19236
imp 19227 19237
* 4181 142
+ 19239 542
s 19240
+ 19241 1
= 19242 17
imp 19243 89
all 19244
imp 19245 89
= 19242 5
imp 19247 89
all 19248
imp 19249 89
imp 123 19250
imp 19246 19251
all 19252
s 599
spec 140 19254 2691
spec 19253 602 19255
spec 19238 599 19256
+ 4598 593
+ 19258 1
= 19259 19038
imp 19260 89
all 19261
imp 19262 89
= 19205 19258
imp 19264 89
all 19265
imp 19266 89
+ 4989 2097
= 19222 19268
imp 19269 89
all 19270
imp 19271 89
+ 19268 1
= 19273 5
imp 19274 89
all 19275
imp 19276 89
imp 19277 19236
imp 19272 19278
+ 598 591
spec 19253 19280 19255
spec 19279 602 19281
+ 4598 591
+ 19283 1
= 19284 19258
imp 19285 89
all 19286
imp 19287 89
= 19205 19283
imp 19289 89
all 19290
imp 19291 89
+ 4989 593
= 19222 19293
imp 19294 89
all 19295
imp 19296 89
+ 19293 1
= 19298 5
imp 19299 89
all 19300
imp 19301 89
imp 19302 19236
imp 19297 19303
+ 598 313
spec 19253 19305 19255
spec 19304 19280 19306
= 19254 19305
= 19204 1
imp 19309 19236
spec 125 19254 2691
spec 19310 19305 19311
= 1 19283
addS 598 127
law 19314
refl 19305
law 19316
subst 19313 19305 19254 19315 19317
mp 19308 19312 19318
mp 19292 19307 19319
= 13759 4598
imp 19321 89
all 19322
imp 19323 89
+ 4989 1
= 19325 4989
imp 19326 89
all 19327
imp 19328 89
+ 4989 5
= 19298 19330
imp 19331 89
all 19332
imp 19333 89
imp 3525 19334
imp 19329 19335
+ 19239 1
= 19337 19239
imp 19338 89
all 19339
imp 19340 89
+ 19239 17
+ 19342 1
+ 19239 5
= 19343 19344
imp 19345 89
all 19346
imp 19347 89
imp 123 19348
imp 19341 19349
all 19350
+ 8583 1
= 19352 127
imp 19353 89
all 19354
imp 19355 89
+ 8583 17
+ 19357 1
= 19358 150
imp 19359 89
all 19360
imp 19361 89
imp 123 19362
imp 19356 19363
all 19364
all 19365
spec 159 598 2691
spec 19366 598 19367
spec 19351 313 19368
spec 19336 591 19369
spec 107 598 2691
mp 19324 19370 19371
mp 597 19372 2691
mp 19288 19320 19373
mp 19267 19282 19374
+ 2218 1
= 19376 19038
imp 19377 89
all 19378
imp 19379 89
= 19259 2218
imp 19381 89
all 19382
imp 19383 89
= 19273 13771
imp 19385 89
all 19386
imp 19387 89
= 13772 5
imp 19389 89
all 19390
imp 19391 89
imp 19392 19277
imp 19388 19393
+ 19239 4181
+ 19395 1
= 19396 17
imp 19397 89
all 19398
imp 19399 89
= 19396 5
imp 19401 89
all 19402
imp 19403 89
imp 123 19404
imp 19400 19405
all 19406
spec 140 19280 2691
spec 19407 601 19408
spec 19394 602 19409
* 593 183
+ 19411 1
= 19412 2218
imp 19413 89
all 19414
imp 19415 89
= 19259 19411
imp 19417 89
all 19418
imp 19419 89
* 2097 313
= 19273 19421
imp 19422 89
all 19423
imp 19424 89
+ 19421 1
= 19426 5
imp 19427 89
all 19428
imp 19429 89
imp 19430 19277
imp 19425 19431
* 591 6
spec 19407 19433 19408
spec 19432 601 19434
= 19280 19433
= 19258 1
imp 19437 19277
spec 125 19280 2691
spec 19438 19433 19439
= 1 19411
mulS 591 5
law 19442
refl 19433
law 19444
subst 19441 19433 19280 19443 19445
mp 19436 19440 19446
mp 19420 19435 19447
= 19426 2342
imp 19449 89
all 19450
imp 19451 89
imp 3664 19452
imp 4988 19453
= 8481 4181
imp 19455 89
all 19456
imp 19457 89
= 14974 4564
imp 19459 89
all 19460
imp 19461 89
imp 123 19462
imp 19458 19463
all 19464
= 8494 127
imp 19466 89
all 19467
imp 19468 89
* 4636 17
+ 19470 1
= 19471 163
imp 19472 89
all 19473
imp 19474 89
imp 123 19475
imp 19469 19476
all 19477
all 19478
spec 172 591 2691
spec 19479 591 19480
spec 19465 6 19481
spec 19454 1 19482
mp 3935 19483 4085
mp 201 19484 2691
mp 19416 19448 19485
mp 19384 19410 19486
= 602 602
spec 19378 17 2691
mp 19488 19489 19144
intro 19490
mp 19380 19487 19491
mp 19263 19375 19492
mp 19219 19257 19493
= 602 599
= 19038 1
imp 19496 19232
spec 125 602 2691
spec 19497 599 19498
= 1 19029
refl 599
law 19501
subst 19500 599 394 2691 19502
subst 19496 394 599 19503 2691
mp 19495 19499 19504
mp 19215 19494 19505
mp 19209 19210 19506
intro 19507
mp 201 19508 15658
intro 19509
dne 19510
intro 19511
intro 19512
intro 19513
gen 19514
gen 19515
gen 19516
gen 19517
gen 19518
gen 19519
mp 612 19203 19520
intro 19521
mp 219 14321 13004
imp 768 136
spec 125 5 2691
spec 19524 1 19525
subst 1205 1 5 2691 2936
mp 119 19526 19527
mp 123 2691 19528
intro 19529
mp 1321 19523 19530
intro 19531
gen 19532
gen 19533
mp 590 19522 19534
intro 19535
+ 5 347
= 19537 142
spec 2752 347 2691
* 5 458
+ 17 19540
= 19541 1
spec 6459 347 6460
subst 19542 348 142 18995 19543
mp 19538 19539 19544
intro 19545
mp 2754 2691 19546
intro 19547
gen 19548
mp 351 18990 19549
intro 19550
dne 19551
intro 19552
gen 19553
gen 19554
gen 19555
gen 19556
mp 587 19536 19557
intro 19558
* 1913 1
* 16456 17
s 19561
= 19560 19562
imp 19563 89
all 19564
imp 19565 89
imp 786 19566
all 19567
imp 19568 89
all 19569
imp 219 398
imp 259 19571
all 19572
* 9172 1
* 878 17
s 19575
= 19574 19576
imp 19577 89
all 19578
imp 19579 89
imp 453 19580
all 19581
imp 19582 89
all 19583
imp 19584 89
imp 19573 19585
imp 389 19586
spec 472 17 2691
spec 19587 5 19588
mp 523 19589 2691
mp 530 19590 2691
+ 16461 127
= 5 19592
imp 19593 89
all 19594
imp 19595 89
imp 19596 89
imp 18869 19597
imp 19598 89
imp 729 18173
imp 713 19600
all 19601
all 19602
imp 19603 89
imp 19599 19604
imp 19605 89
imp 19606 89
all 19607
imp 19608 89
s 18992
* 457 394
+ 19611 17
* 19610 19612
+ 394 19613
= 19614 492
imp 19615 89
all 19616
imp 19617 89
imp 19618 89
imp 490 19619
imp 19620 89
* 16488 127
s 19622
* 16487 549
+ 19624 142
* 19623 19625
+ 549 19626
= 19627 551
imp 19628 89
all 19629
imp 19630 89
imp 19631 89
imp 548 19632
imp 19633 89
imp 558 19634
imp 541 19635
all 19636
all 19637
imp 19638 89
imp 19621 19639
imp 19640 89
s 338
* 332 142
+ 19643 5
* 19642 19644
+ 142 19645
spec 19607 19646 2691
= 25 457
imp 19648 89
all 19649
imp 19650 89
spec 13867 332 13868
= 143 457
imp 19653 89
all 19654
imp 19655 89
imp 3529 136
imp 17730 19657
= 143 17
imp 19659 89
all 19660
imp 19661 89
imp 123 665
imp 19662 19663
all 19664
spec 140 5 2691
spec 19665 127 19666
spec 19658 332 19667
mp 10470 19668 2691
+ 862 1
= 19670 457
imp 19671 89
all 19672
imp 19673 89
= 143 862
imp 19675 89
all 19676
imp 19677 89
= 3494 1014
imp 19679 89
all 19680
imp 19681 89
+ 1014 1
= 19683 5
imp 19684 89
all 19685
imp 19686 89
imp 19687 3529
imp 19682 19688
spec 3543 5115 3544
spec 19689 332 19690
= 127 5115
spec 12874 5115 12875
= 1 862
spec 56 127 2691
refl 5115
law 19696
subst 19694 5115 127 19695 19697
mp 19692 19693 19698
mp 19678 19691 19699
= 19683 598
imp 19701 89
all 19702
imp 19703 89
imp 3529 19704
imp 7165 19705
= 246 593
imp 19707 89
all 19708
imp 19709 89
+ 4719 1
= 19711 2218
imp 19712 89
all 19713
imp 19714 89
imp 123 19715
imp 19710 19716
all 19717
= 19711 163
imp 19719 89
all 19720
imp 19721 89
imp 123 19722
imp 523 19723
all 19724
all 19725
spec 172 51 2691
spec 19726 183 19727
spec 19718 127 19728
spec 19706 127 19729
mp 7161 19730 7174
spec 107 127 2691
mp 2733 19731 19732
mp 19674 19700 19733
mp 19656 19669 19734
mp 19651 19652 19735
mp 490 2691 19736
* 1 19644
+ 19738 142
* 19739 333
+ 19740 5
= 19646 19741
spec 19616 19739 2691
s 500
* 19744 19612
+ 394 19745
* 1 19612
+ 19747 394
* 19748 458
+ 19749 17
= 19746 19750
s 18870
* 16455 542
+ 19753 5
* 19752 19754
+ 542 19755
* 1 19754
+ 19757 542
* 19758 16456
+ 19759 5
= 19756 19760
all 19761
s 18889
* 16487 17
+ 19764 5
* 19763 19765
+ 17 19766
* 1 19765
+ 19768 17
* 19769 16488
+ 19770 5
= 19767 19771
all 19772
all 19773
spec 485 332 2691
spec 19774 142 19775
spec 19762 5 19776
spec 19751 1 19777
mp 19742 19743 19778
intro 19779
mp 19618 19737 19780
intro 19781
mp 19621 2691 19782
= 18932 19626
imp 19784 89
all 19785
imp 19786 89
* 914 1
= 19788 5
imp 19789 89
all 19790
imp 19791 89
+ 720 5
= 19793 8766
imp 19794 89
all 19795
imp 19796 89
imp 19797 89
imp 8765 19798
imp 19799 89
imp 19792 19800
imp 8773 19801
+ 19753 127
* 19562 19803
= 184 3048
imp 19805 89
all 19806
imp 19807 89
+ 3053 17
= 896 19809
imp 19810 89
all 19811
imp 19812 89
imp 19813 89
imp 19808 19814
imp 19815 89
* 3048 1
= 19817 5
imp 19818 89
all 19819
imp 19820 89
+ 896 5
= 19822 19809
imp 19823 89
all 19824
imp 19825 89
imp 19826 89
imp 19808 19827
imp 19828 89
imp 19821 19829
imp 19816 19830
all 19831
* 898 1
= 19833 5
imp 19834 89
all 19835
imp 19836 89
+ 903 5
= 19838 905
imp 19839 89
all 19840
imp 19841 89
imp 19842 89
imp 902 19843
imp 19844 89
imp 19837 19845
imp 912 19846
all 19847
all 19848
+ 949 5
= 19850 492
imp 19851 89
all 19852
imp 19853 89
imp 19854 89
imp 490 19855
imp 19856 89
imp 504 19857
imp 16577 19858
all 19859
all 19860
all 19861
spec 518 542 2691
spec 19862 394 19863
spec 19849 5 19864
spec 19832 1 19865
spec 19802 19804 19866
mp 558 19867 2691
= 18932 19623
imp 19869 89
all 19870
imp 19871 89
* 2097 549
s 19873
* 19874 142
s 19875
= 19788 19876
imp 19877 89
all 19878
imp 19879 89
* 19876 5
= 19788 19881
imp 19882 89
all 19883
imp 19884 89
imp 19880 19885
= 19817 17
imp 19887 89
all 19888
imp 19889 89
= 19817 69
imp 19891 89
all 19892
imp 19893 89
imp 19890 19894
all 19895
spec 279 1913 2691
spec 19896 19562 19897
spec 19886 19803 19898
* 9146 1
= 19900 19876
imp 19901 89
all 19902
imp 19903 89
imp 3040 19904
spec 19905 5 2691
mp 541 19906 2691
mp 19872 19899 19907
mp 19787 19868 19908
intro 19909
intro 19910
gen 19911
gen 19912
mp 19638 19783 19913
intro 19914
mp 19641 19647 19915
intro 19916
mp 19609 2691 19917
intro 19918
gen 19919
mp 19570 19591 19920
intro 19921
dne 19922
intro 19923
intro 19924
intro 19925
gen 19926
gen 19927
gen 19928
gen 19929
mp 582 19559 19930
intro 19931
mp 490 2691 2691
intro 19933
intro 19934
mp 498 2691 19935
intro 19936
dne 19937
mp 490 2691 19938
mp 496 2691 2691
intro 19940
intro 19941
mp 498 2691 19942
intro 19943
dne 19944
+ 542 17
= 19946 19592
imp 19947 89
all 19948
imp 19949 89
= 18870 17
imp 19951 89
all 19952
+ 16493 142
= 5810 19954
imp 19955 89
all 19956
imp 19957 89
* 8 16456
+ 19959 127
= 19946 19960
spec 19956 8 2691
* 18 16488
+ 19963 142
= 12294 19964
* 5 16456
+ 19966 127
refl 542
law 19968
subst 9335 542 19967 2691 19969
* 17 16488
+ 19971 142
+ 19972 1
= 19973 19964
* 16488 5
= 1 19975
refl 18870
law 19977
subst 19976 18870 17 2691 19978
subst 1501 17 18870 19979 6933
+ 19972 19975
= 19981 1
* 1 10036
* 5 10036
+ 4276 127
+ 19984 19985
+ 5 19986
+ 4216 19987
+ 19983 19988
+ 1 19989
= 1 19964
= 19964 1
+ 19984 4276
+ 5 19993
+ 4216 19994
+ 19983 19995
+ 1 19996
+ 19997 127
* 5 10096
* 17 10096
+ 20000 11879
+ 17 20001
+ 2439 20002
+ 19999 20003
+ 5 20004
+ 20005 142
= 20006 1
+ 19996 127
+ 1 20008
+ 20004 142
+ 5 20010
= 20011 8
= 20010 1
+ 19995 127
+ 19983 20014
+ 20003 142
+ 19999 20016
+ 19999 1
= 20017 20018
= 20016 1
+ 19994 127
+ 4216 20021
+ 20002 142
+ 2439 20023
+ 2439 1
= 20024 20025
= 20023 1
+ 19993 127
+ 5 20028
+ 20001 142
+ 17 20030
= 20031 25
+ 20001 1
+ 11879 1
+ 20000 20034
= 20033 20035
* 542 549
* 127 20037
+ 20038 5
+ 20039 1
+ 20038 8
= 20040 20041
all 20042
spec 23 19984 2691
spec 20043 4276 20044
spec 20036 127 20045
refl 20029
law 20047
subst 20032 20028 19986 20046 20048
+ 20002 1
+ 17 20033
= 20050 20051
spec 6403 19993 6404
spec 20052 127 20053
subst 20027 20029 19987 20049 20054
refl 20022
law 20056
subst 20026 20021 19987 20055 20057
+ 20003 1
+ 2439 20050
= 20059 20060
+ 12014 5
+ 20062 1
+ 12014 8
= 20063 20064
all 20065
spec 23 4216 2691
spec 20066 19994 20067
spec 20061 127 20068
subst 20020 20022 19988 20058 20069
refl 20015
law 20071
subst 20019 20014 19988 20070 20072
+ 20004 1
+ 19999 20059
= 20074 20075
* 17 20037
+ 20077 5
+ 20078 1
+ 20077 8
= 20079 20080
all 20081
spec 23 19983 2691
spec 20082 19995 20083
spec 20076 127 20084
subst 20013 20015 19989 20073 20085
refl 20009
law 20087
subst 20012 20008 19989 20086 20088
+ 20005 1
+ 5 20074
= 20090 20091
spec 23 1 2691
spec 22 19996 20093
spec 20092 127 20094
subst 20007 20009 19990 20089 20095
= 19964 6392
= 19963 1
+ 10036 394
+ 51 20099
* 13 20100
+ 10096 542
+ 51 20102
* 12704 20103
= 20104 1
+ 19983 4216
+ 1 20106
+ 20107 19994
+ 19999 2439
+ 5 20109
+ 20110 20002
= 20111 1
+ 20106 19994
+ 1 20113
+ 20109 20002
+ 5 20115
= 20116 8
+ 20109 1
+ 19999 20025
= 20118 20119
spec 20082 4216 20083
spec 20120 19994 20121
refl 20114
law 20123
subst 20117 20113 19996 20122 20124
+ 20110 1
+ 5 20118
= 20126 20127
spec 22 20106 20093
spec 20128 19994 20129
subst 20112 20114 19997 20125 20130
* 1 20100
* 5 20100
+ 20132 20133
* 5 20103
* 17 20103
+ 20135 20136
= 20137 1
+ 20107 20133
+ 20110 20136
= 20140 20126
= 20136 1
* 5 20099
+ 6636 20143
* 17 20102
+ 9811 20145
= 20146 1
+ 5 20143
+ 17 20145
= 20149 25
+ 10096 1
* 17 20151
+ 20000 70
= 20152 20153
* 127 8
+ 163 268
= 20155 20156
all 20157
spec 74 5 2691
spec 20158 10036 20159
spec 20154 394 20160
refl 20148
law 20162
subst 20150 20143 19993 20161 20163
+ 1 20145
= 20146 20165
refl 20144
law 20167
subst 20166 6636 5 13930 20168
subst 20147 20148 19994 20164 20169
* 17 246
+ 9811 70
= 20171 20172
spec 20158 51 20159
spec 20173 20099 20174
subst 20142 20144 19994 20170 20175
refl 20139
law 20177
subst 20141 20133 19994 20176 20178
+ 1 20136
= 20137 20180
= 20135 1
* 1 20099
+ 52 20183
* 5 20102
+ 6636 20185
= 20186 1
+ 1 20183
+ 5 20185
= 20189 8
* 5 20151
+ 19999 59
= 20191 20192
spec 73 10036 6646
spec 20193 394 20194
refl 20188
law 20196
subst 20190 20183 20106 20195 20197
+ 1 20185
= 20186 20199
refl 20184
law 20201
subst 20200 52 1 6654 20202
subst 20187 20188 20107 20198 20203
spec 6661 20099 6662
subst 20182 20184 20107 20204 20205
refl 20134
law 20207
subst 20181 20132 20107 20206 20208
subst 20138 20139 20108 20179 20209
* 12704 1
+ 59 70
= 20211 20212
spec 80 1 2691
spec 79 5 20214
spec 20213 20100 20215
subst 20105 20134 20108 20210 20216
subst 20105 20108 19997 20131 20217
* 13 16456
* 12704 16488
= 20220 20211
= 16488 1
+ 20099 51
+ 20102 51
= 20224 1
+ 51 394
+ 10036 20226
+ 10096 246
+ 51 20151
= 20228 20229
+ 20037 8
+ 20037 1
+ 5 20232
= 20231 20233
all 20234
spec 34 10036 2691
spec 20235 51 20236
spec 20230 394 20237
+ 10036 6582
+ 542 51
+ 10096 20240
= 20241 20151
spec 12366 51 12367
refl 20239
law 20244
subst 20242 6582 20226 20243 20245
+ 20102 1
+ 10096 3532
= 20247 20248
+ 20037 5
+ 20250 1
= 20251 20231
all 20252
spec 23 10036 2691
spec 20253 394 20254
spec 20249 51 20255
subst 20225 20239 20227 20246 20256
subst 20225 20227 20100 20238 20257
s 20099
= 1 20224
+ 20099 0
s 20261
+ 20102 0
s 20263
= 20264 208
add0 20099
law 20266
refl 20262
law 20268
subst 20265 20261 20099 20267 20269
addS 20099 0
law 20271
subst 20225 20262 20259 20270 20272
refl 20223
law 20274
subst 20260 20223 20259 20273 20275
= 16488 208
= 16487 1
* 6570 394
* 20226 542
= 20280 1
+ 394 10036
spec 12366 10036 12367
+ 1014 10036
+ 847 10096
+ 1 10096
= 20285 20286
spec 56 394 2691
refl 20284
law 20289
subst 20287 1014 394 20288 20290
* 20226 1
+ 55 1588
= 20292 20293
spec 6561 142 6562
spec 20294 394 20295
subst 20281 20284 20282 20291 20296
subst 20281 20282 20099 20283 20297
= 16487 4253
= 593 1
= 1 6582
= 6582 1
= 6098 208
add0 142
law 20304
refl 14919
law 20306
subst 20303 14918 142 20305 20307
addS 142 0
law 20309
subst 20302 14919 591 20308 20310
refl 6389
law 20312
subst 20301 6389 591 20311 20313
subst 20300 6389 6570 6588 20314
refl 16455
law 20316
subst 20299 591 6570 20315 20317
subst 20278 20279 20099 20298 20318
refl 16456
law 20320
subst 20277 16455 20099 20319 20321
subst 20222 20259 20223 20276 20322
subst 20222 20223 20100 20258 20323
refl 20219
law 20325
subst 20221 16456 20100 20324 20326
= 19963 16493
refl 19959
law 20329
subst 20328 8 13 12726 20330
subst 20098 20219 20101 20327 20331
subst 20098 20101 19997 20218 20332
refl 19960
law 20334
subst 20097 19959 19997 20333 20335
subst 19992 19998 19990 20096 20336
subst 19991 19960 19990 20337 20335
+ 19987 20107
+ 11879 142
+ 20000 20340
+ 17 20341
+ 20342 20110
= 20343 1
+ 4216 19986
+ 19983 20345
+ 1 20346
+ 5 20347
+ 2439 20341
+ 19999 20349
+ 5 20350
+ 17 20351
= 20352 1
+ 5 20346
+ 1 20354
+ 17 20350
+ 5 20356
= 20357 8
= 20356 1
+ 5 20345
+ 19983 20360
+ 17 20349
+ 19999 20362
= 20363 20018
+ 17 20025
+ 2439 25
= 20365 20366
spec 6383 4216 6384
spec 20367 19986 20368
refl 20361
law 20370
subst 20364 20360 19988 20369 20371
+ 17 20018
+ 19999 25
= 20373 20374
spec 6383 19983 6384
spec 20375 20345 20376
subst 20359 20361 19989 20372 20377
refl 20355
law 20379
subst 20358 20354 19989 20378 20380
spec 6383 1 6384
spec 32 20346 20382
subst 20353 20355 19990 20381 20383
+ 19986 20107
+ 5 20385
+ 20341 20110
+ 17 20387
= 20388 25
= 20387 1
+ 4216 19985
+ 19983 20391
+ 1 20392
+ 19984 20393
+ 2439 20340
+ 19999 20395
+ 5 20396
+ 20000 20397
= 20398 1
+ 19984 20392
+ 1 20400
+ 20000 20396
+ 5 20402
= 20403 8
= 20402 1
+ 19984 20391
+ 19983 20406
+ 20000 20395
+ 19999 20408
= 20409 20018
+ 20000 20025
+ 20000 1
+ 2439 20412
= 20411 20413
+ 20038 1
+ 5 20415
= 20041 20416
all 20417
spec 34 19984 2691
spec 20418 4216 20419
spec 20414 19985 20420
refl 20407
law 20422
subst 20410 20406 20345 20421 20423
+ 20000 20018
+ 19999 20412
= 20425 20426
spec 20418 19983 20419
spec 20427 20391 20428
subst 20405 20407 20346 20424 20429
refl 20401
law 20431
subst 20404 20400 20346 20430 20432
+ 20000 8
+ 5 20412
= 20434 20435
spec 20418 1 20419
spec 20436 20392 20437
subst 20399 20401 20347 20433 20438
+ 19985 20107
+ 19984 20440
+ 20340 20110
+ 20000 20442
= 20443 20412
= 20442 1
+ 4216 127
+ 19983 20446
+ 1 20447
+ 4276 20448
+ 2439 142
+ 19999 20450
+ 5 20451
+ 11879 20452
= 20453 1
+ 4276 20447
+ 1 20455
+ 11879 20451
+ 5 20457
= 20458 8
= 20457 1
+ 4276 20446
+ 19983 20461
+ 11879 20450
+ 19999 20463
= 20464 20018
+ 11879 20025
+ 2439 20034
= 20466 20467
+ 11944 8
+ 11944 1
+ 5 20470
= 20469 20471
all 20472
spec 34 4276 2691
spec 20473 4216 20474
spec 20468 127 20475
refl 20462
law 20477
subst 20465 20461 20391 20476 20478
+ 11879 20018
+ 19999 20034
= 20480 20481
spec 20473 19983 20474
spec 20482 20446 20483
subst 20460 20462 20392 20479 20484
refl 20456
law 20486
subst 20459 20455 20392 20485 20487
+ 11879 8
+ 5 20034
= 20489 20490
spec 20473 1 20474
spec 20491 20447 20492
subst 20454 20456 20393 20488 20493
+ 127 20107
+ 4276 20495
+ 142 20110
+ 11879 20497
= 20498 20034
= 20497 1
+ 127 20106
+ 1 20501
+ 142 20109
+ 5 20503
= 20504 8
= 20503 1
+ 127 4216
+ 19983 20507
+ 142 2439
+ 19999 20509
= 20510 20018
spec 6393 4216 6394
refl 20508
law 20513
subst 20511 20507 20446 20512 20514
+ 142 20018
+ 19999 143
= 20516 20517
spec 6452 19983 6453
spec 20518 4216 20519
subst 20506 20508 20447 20515 20520
refl 20502
law 20522
subst 20505 20501 20447 20521 20523
spec 6452 1 6453
spec 6577 20106 20525
subst 20500 20502 20448 20524 20526
refl 20496
law 20528
subst 20499 20495 20448 20527 20529
+ 20340 1
+ 11879 143
= 20531 20532
+ 11944 5
+ 20534 1
= 20535 20469
all 20536
spec 23 4276 2691
spec 20537 127 20538
spec 20533 20107 20539
subst 20445 20496 20449 20530 20540
subst 20445 20449 20393 20494 20541
refl 20441
law 20543
subst 20444 20440 20393 20542 20544
+ 20341 1
+ 20000 20531
= 20546 20547
spec 20043 19985 20044
spec 20548 20107 20549
subst 20390 20441 20394 20545 20550
subst 20390 20394 20347 20439 20551
refl 20386
law 20553
subst 20389 20385 20347 20552 20554
+ 20342 1
+ 17 20546
= 20556 20557
spec 6403 19986 6404
spec 20558 20107 20559
subst 20344 20386 20348 20555 20560
subst 20344 20348 19990 20384 20561
+ 19987 18870
+ 20342 19975
= 20564 20556
= 19975 1
* 20100 1
* 20103 5
= 20568 1
* 20099 1
+ 55 20570
* 20102 5
+ 1988 20572
= 20573 1
+ 1 20570
+ 5 20572
= 20576 8
= 20572 1
+ 10307 1588
* 10096 5
+ 20580 10110
= 20581 1
+ 19983 1588
+ 19999 10110
= 20584 20018
= 4343 4253
spec 66 394 2691
spec 20586 1 20587
refl 20583
law 20589
subst 20585 1588 4216 20588 20590
= 20581 13024
= 20580 1
* 142 4216
* 394 2439
= 20595 1
* 4174 394
* 4276 1
* 5 1588
= 20598 20599
spec 85 142 10377
spec 20600 394 20601
* 1620 394
* 1586 542
= 20604 4253
refl 20603
law 20606
subst 20605 1620 4174 6520 20607
= 1 20604
spec 15684 1 15685
spec 10292 394 20610
subst 20609 20603 20594 20611 20607
subst 20596 20603 20597 20608 20612
subst 20596 20597 19983 20602 20613
* 394 10110
= 20615 1588
refl 10308
law 20617
subst 20616 1588 4216 20588 20618
* 10096 1
* 394 4343
= 20620 20621
spec 15684 394 15685
spec 20622 1 20623
subst 20593 10308 20594 20619 20624
subst 20593 20594 19983 20614 20625
refl 20579
law 20627
subst 20592 10307 19983 20626 20628
subst 20582 20583 20106 20591 20629
* 20102 1
+ 20620 4343
= 20631 20632
* 20250 1
* 20037 1
+ 20635 59
= 20634 20636
all 20637
spec 80 10036 2691
spec 20638 394 20639
spec 20633 1 20640
subst 20578 20579 20106 20630 20641
refl 20575
law 20643
subst 20577 20570 20106 20642 20644
+ 1 20572
= 20573 20646
refl 20571
law 20648
subst 20647 55 1 6550 20649
subst 20574 20575 20107 20645 20650
* 20103 1
+ 55 20631
= 20652 20653
spec 6561 20099 6562
spec 20654 1 20655
subst 20569 20571 20107 20651 20656
= 19975 64
subst 20658 16456 20100 20324 19978
subst 20566 20567 20107 20657 20659
refl 20563
law 20661
subst 20565 18870 20107 20660 20662
+ 1 19975
= 19981 20664
= 19972 1
= 19972 6392
= 19971 1
= 19971 70
refl 19966
law 20670
subst 20669 16456 20100 20324 20671
subst 20668 20133 19994 20176 20672
refl 19967
law 20674
subst 20667 19966 19994 20673 20675
subst 20666 20021 19987 20055 20676
+ 19967 18870
refl 20678
law 20679
subst 20665 19967 19987 20677 20680
subst 19982 20563 20339 20663 20681
subst 19982 20339 19990 20562 20682
subst 19982 19990 19960 20338 20683
subst 19974 18870 17 19980 20684
subst 19965 19967 542 19970 20685
mp 19961 19962 20686
intro 20687
mp 19958 2691 20688
intro 20689
gen 20690
mp 19953 2691 20691
intro 20692
dne 20693
mp 19950 2691 20694
intro 20695
gen 20696
mp 495 19945 20697
intro 20698
dne 20699
mp 509 19939 20700
intro 20701
intro 20702
intro 20703
gen 20704
gen 20705
gen 20706
gen 20707
gen 20708
mp 519 19932 20709
intro 20710
* 696 752
+ 127 20712
= 20713 1
* 1 3749
* 17 13944
* 1 20716
+ 17 929
+ 5 20718
+ 20717 20719
+ 10360 20720
+ 20715 20721
+ 64 20722
* 5 752
+ 20724 127
* 20725 591
+ 20726 17
= 1 20727
= 20727 1
+ 20717 20718
+ 10360 20730
+ 20715 20731
+ 64 20732
+ 20733 5
* 5 945
* 127 13992
* 5 20736
+ 127 9759
+ 20737 20738
+ 10260 20739
+ 20735 20740
+ 1069 20741
+ 20742 17
= 20743 1
+ 20732 5
+ 64 20745
+ 20741 17
+ 1069 20747
+ 1069 1
= 20748 20749
= 20747 1
+ 20731 5
+ 20715 20752
+ 20740 17
+ 20735 20754
+ 20735 1
= 20755 20756
= 20754 1
+ 20730 5
+ 10360 20759
+ 20739 17
+ 10260 20761
+ 10260 1
= 20762 20763
= 20761 1
+ 20718 5
+ 20717 20766
+ 20738 17
+ 20737 20768
+ 20737 1
= 20769 20770
= 20768 1
+ 5 929
+ 17 20773
+ 127 25
+ 17 128
= 20775 20776
spec 6578 5 6579
spec 20777 929 20778
+ 929 5
+ 17 20780
+ 9759 17
+ 127 20782
= 20783 128
+ 9759 1
+ 1 9759
= 20785 20786
spec 15 929 2691
spec 20787 5 20788
refl 20781
law 20790
subst 20784 20780 20773 20789 20791
+ 20738 1
+ 127 20785
= 20793 20794
spec 6597 929 6598
spec 20795 5 20796
subst 20772 20781 20774 20792 20797
subst 20772 20774 20719 20779 20798
refl 20767
law 20800
subst 20771 20766 20719 20799 20801
+ 20739 1
+ 20737 20793
= 20803 20804
* 142 14093
* 17 20806
+ 20807 5
+ 20808 1
+ 20807 8
= 20809 20810
all 20811
spec 23 20717 2691
spec 20812 20718 20813
spec 20805 5 20814
subst 20765 20767 20720 20802 20815
refl 20760
law 20817
subst 20764 20759 20720 20816 20818
+ 20740 1
+ 10260 20803
= 20820 20821
* 17 10036
+ 20823 5
+ 20824 1
+ 20823 8
= 20825 20826
all 20827
spec 23 10360 2691
spec 20828 20730 20829
spec 20822 5 20830
subst 20758 20760 20721 20819 20831
refl 20753
law 20833
subst 20757 20752 20721 20832 20834
+ 20741 1
+ 20735 20820
= 20836 20837
* 17 9952
+ 20839 5
+ 20840 1
+ 20839 8
= 20841 20842
all 20843
spec 23 20715 2691
spec 20844 20731 20845
spec 20838 5 20846
subst 20751 20753 20722 20835 20847
refl 20746
law 20849
subst 20750 20745 20722 20848 20850
+ 20742 1
+ 1069 20836
= 20852 20853
+ 20780 1
+ 929 8
= 20855 20856
all 20857
spec 23 64 2691
spec 20858 20732 20859
spec 20854 5 20860
subst 20744 20746 20723 20851 20861
= 20727 42
= 20726 1
+ 10360 17
+ 64 20865
* 20866 6375
+ 10260 127
+ 1069 20868
* 20869 6570
= 20870 1
+ 64 20715
+ 20872 20731
+ 1069 20735
+ 20874 1
+ 1069 20756
= 20875 20876
spec 20858 20715 20859
spec 20877 20731 20878
* 64 6375
* 20865 6375
+ 20880 20881
* 1069 6570
* 20868 6570
+ 20883 20884
= 20885 1
+ 20872 20881
+ 20874 20884
= 20888 20875
= 20884 1
+ 10360 20717
+ 20891 20718
+ 10260 20737
+ 20893 1
+ 10260 20770
= 20894 20895
spec 20828 20717 20829
spec 20896 20718 20897
* 10360 6375
* 17 6375
+ 20899 20900
* 10260 6570
* 127 6570
+ 20902 20903
= 20904 1
+ 20891 20900
+ 20893 20903
= 20907 20894
= 20903 1
+ 9811 929
* 127 51
+ 20911 9759
= 20912 20786
refl 20910
law 20914
subst 20913 9811 17 9812 20915
* 127 246
+ 20911 268
= 20917 20918
* 142 8
+ 761 1620
= 20920 20921
all 20922
spec 74 17 2691
spec 20923 51 20924
spec 20919 127 20925
subst 20909 20910 20718 20916 20926
refl 20906
law 20928
subst 20908 20900 20718 20927 20929
+ 1 20903
= 20904 20931
= 20902 1
* 10360 51
* 10360 127
+ 20934 20935
* 10260 51
* 10260 142
+ 20937 20938
= 20939 1
+ 10360 20935
+ 10260 20938
= 20942 20763
= 20938 1
* 929 127
* 1 20945
* 9759 142
* 5 20947
= 20948 59
spec 10429 127 10430
refl 20946
law 20951
subst 20949 20945 20716 20950 20952
* 10260 1
* 5 10427
= 20954 20955
spec 85 929 10377
spec 20956 127 20957
subst 20944 20946 20717 20953 20958
refl 20941
law 20960
subst 20943 20935 20717 20959 20961
+ 1 20938
= 20939 20963
spec 53 10360 2691
refl 20936
law 20966
subst 20964 20934 10360 20965 20967
subst 20940 20941 20891 20962 20968
* 10260 246
+ 20937 20954
= 20970 20971
* 20823 8
* 20823 5
* 20823 1
+ 20974 20975
= 20973 20976
all 20977
spec 74 10360 2691
spec 20978 51 20979
spec 20972 127 20980
subst 20933 20936 20891 20969 20981
refl 20901
law 20983
subst 20932 20899 20891 20982 20984
subst 20905 20906 20892 20930 20985
* 20868 1
+ 20954 268
= 20987 20988
* 20824 1
+ 20975 59
= 20990 20991
all 20992
spec 80 10360 2691
spec 20993 17 20994
spec 20989 6375 20995
subst 20890 20901 20892 20986 20996
subst 20890 20892 20731 20898 20997
refl 20887
law 20999
subst 20889 20881 20731 20998 21000
+ 1 20884
= 20885 21002
= 20883 1
* 64 51
* 64 127
+ 21005 21006
* 1069 51
* 1069 142
+ 21008 21009
= 21010 1
+ 64 21006
+ 1069 21009
= 21013 20749
* 1069 1
* 5 70
= 21015 21016
spec 85 5 10377
spec 21017 127 21018
refl 21012
law 21020
subst 21014 21006 20715 21019 21021
+ 1 21009
= 21010 21023
spec 53 64 2691
refl 21007
law 21026
subst 21024 21005 64 21025 21027
subst 21011 21012 20872 21022 21028
* 1069 246
+ 21008 21015
= 21030 21031
* 929 8
* 929 5
+ 21034 10399
= 21033 21035
all 21036
spec 74 64 2691
spec 21037 51 21038
spec 21032 127 21039
subst 21004 21007 20872 21029 21040
refl 20882
law 21042
subst 21003 20880 20872 21041 21043
subst 20886 20887 20873 21001 21044
* 20869 1
+ 21015 20987
= 21046 21047
* 20780 1
+ 10399 59
= 21049 21050
all 21051
spec 80 64 2691
spec 21052 20865 21053
spec 21048 6375 21054
subst 20871 20882 20873 21045 21055
subst 20871 20873 20733 20879 21056
* 20866 313
* 20869 591
= 21059 21046
refl 21058
law 21061
subst 21060 313 6375 14930 21062
* 1 591
= 20726 21064
= 20725 1
+ 64 10360
+ 21067 17
+ 1069 10260
+ 21069 1
+ 1069 20763
= 21070 21071
spec 20858 10360 20859
spec 21072 17 21073
= 20725 12294
= 20724 1
* 1 20773
* 5 25
+ 1069 59
= 21078 21079
spec 73 5 6646
spec 21080 929 21081
= 20724 59
= 752 1
= 752 42
refl 475
law 21086
subst 21085 378 929 10369 21087
subst 21084 20780 20773 20789 21088
refl 478
law 21090
subst 21083 475 20773 21089 21091
subst 21076 21077 21067 21082 21092
refl 479
law 21094
subst 21075 478 21067 21093 21095
subst 21066 21068 20866 21074 21096
refl 480
law 21098
subst 21065 479 20866 21097 21099
subst 20864 21058 20867 21063 21100
subst 20864 20867 20733 21057 21101
refl 481
law 21103
subst 20863 480 20733 21102 21104
subst 20729 20734 20723 20862 21105
subst 20728 481 20723 21106 21104
+ 20717 20773
+ 10360 21108
+ 20715 21109
+ 64 21110
+ 17 21111
+ 17 9759
+ 20737 21113
+ 10260 21114
+ 20735 21115
+ 1069 21116
+ 127 21117
= 21118 1
+ 17 21110
+ 64 21120
+ 127 21116
+ 1069 21122
= 21123 20749
= 21122 1
+ 17 21109
+ 20715 21126
+ 127 21115
+ 20735 21128
= 21129 20756
= 21128 1
+ 17 21108
+ 10360 21132
+ 127 21114
+ 10260 21134
= 21135 20763
= 21134 1
+ 20717 20774
+ 127 21113
+ 20737 21139
= 21140 20770
refl 21138
law 21142
subst 21141 20774 20719 20779 21143
+ 127 20770
+ 20737 128
= 21145 21146
spec 6578 20717 6579
spec 21147 20773 21148
subst 21137 21138 20720 21144 21149
refl 21133
law 21151
subst 21136 21132 20720 21150 21152
+ 127 20763
+ 10260 128
= 21154 21155
spec 6578 10360 6579
spec 21156 21108 21157
subst 21131 21133 20721 21153 21158
refl 21127
law 21160
subst 21130 21126 20721 21159 21161
+ 127 20756
+ 20735 128
= 21163 21164
spec 6578 20715 6579
spec 21165 21109 21166
subst 21125 21127 20722 21162 21167
refl 21121
law 21169
subst 21124 21120 20722 21168 21170
+ 127 20749
+ 1069 128
= 21172 21173
spec 6578 64 6579
spec 21174 21110 21175
subst 21119 21121 20723 21171 21176
= 20713 128
= 20712 1
+ 1 2532
+ 51 21180
* 21181 20773
+ 5 9994
+ 51 21183
* 21184 21113
= 21185 1
+ 20715 20891
+ 64 21187
+ 20773 21188
+ 20735 20893
+ 1069 21190
+ 21113 21191
= 21192 1
+ 20717 929
+ 10360 21194
+ 20715 21195
+ 64 21196
+ 5 21197
+ 20737 9759
+ 10260 21199
+ 20735 21200
+ 1069 21201
+ 17 21202
= 21203 1
+ 5 21196
+ 64 21205
+ 17 21201
+ 1069 21207
= 21208 20749
= 21207 1
+ 5 21195
+ 20715 21211
+ 17 21200
+ 20735 21213
= 21214 20756
= 21213 1
+ 5 21194
+ 10360 21217
+ 17 21199
+ 10260 21219
= 21220 20763
+ 17 20770
+ 20737 25
= 21222 21223
spec 6383 20717 6384
spec 21224 929 21225
refl 21218
law 21227
subst 21221 21217 21108 21226 21228
+ 17 20763
+ 10260 25
= 21230 21231
spec 6383 10360 6384
spec 21232 21194 21233
subst 21216 21218 21109 21229 21234
refl 21212
law 21236
subst 21215 21211 21109 21235 21237
+ 17 20756
+ 20735 25
= 21239 21240
spec 6383 20715 6384
spec 21241 21195 21242
subst 21210 21212 21110 21238 21243
refl 21206
law 21245
subst 21209 21205 21110 21244 21246
+ 17 20749
+ 1069 25
= 21248 21249
spec 6383 64 6384
spec 21250 21196 21251
subst 21204 21206 21111 21247 21252
+ 929 21188
+ 5 21254
+ 9759 21191
+ 17 21256
= 21257 25
= 21256 1
+ 929 21187
+ 64 21260
+ 9759 21190
+ 1069 21262
= 21263 20749
= 21262 1
+ 929 20891
+ 20715 21266
+ 9759 20893
+ 20735 21268
= 21269 20756
= 21268 1
+ 929 20717
+ 10360 21272
+ 9759 20737
+ 10260 21274
= 21275 20763
spec 20787 20717 20788
refl 21273
law 21278
subst 21276 21272 21194 21277 21279
+ 9759 20763
+ 10260 20785
= 21281 21282
+ 10036 8
+ 10036 1
+ 5 21285
= 21284 21286
all 21287
spec 34 929 2691
spec 21288 10360 21289
spec 21283 20717 21290
subst 21271 21273 21195 21280 21291
refl 21267
law 21293
subst 21270 21266 21195 21292 21294
+ 9759 20756
+ 20735 20785
= 21296 21297
spec 21288 20715 21289
spec 21298 20891 21299
subst 21265 21267 21196 21295 21300
refl 21261
law 21302
subst 21264 21260 21196 21301 21303
+ 9759 20749
+ 1069 20785
= 21305 21306
spec 21288 64 21289
spec 21307 21187 21308
subst 21259 21261 21197 21304 21309
refl 21255
law 21311
subst 21258 21254 21197 21310 21312
+ 21113 1
+ 17 20785
= 21314 21315
spec 6403 929 6404
spec 21316 21188 21317
subst 21193 21255 21198 21313 21318
subst 21193 21198 21111 21253 21319
* 51 20773
* 21180 20773
+ 21321 21322
* 51 21113
* 21183 21113
+ 21324 21325
= 21326 1
+ 20773 21322
+ 21113 21325
= 21329 21314
= 21325 1
+ 20715 20717
+ 21067 21332
+ 20735 20737
+ 21069 21334
= 21335 1
+ 10360 21332
+ 64 21337
+ 10260 21334
+ 1069 21339
= 21340 20749
+ 10260 20756
+ 20735 20763
= 21342 21343
+ 20823 1
+ 5 21345
= 20826 21346
all 21347
spec 34 10360 2691
spec 21348 20715 21349
spec 21344 20717 21350
refl 21338
law 21352
subst 21341 21337 21187 21351 21353
spec 21072 21332 21073
subst 21336 21338 21188 21354 21355
* 2532 20773
+ 21077 21357
* 5 21113
* 9994 21113
+ 21359 21360
= 21361 1
+ 21067 21357
+ 21069 21360
= 21364 21070
= 21360 1
* 2532 5
* 2532 929
+ 21367 21368
* 9994 17
* 9994 9759
+ 21370 21371
= 21372 1
+ 20715 21368
+ 20735 21371
= 21375 20756
= 21371 1
* 127 929
* 1 21378
* 142 9759
* 5 21380
= 21381 59
= 21380 1
* 378 127
* 751 142
= 21385 4174
refl 21384
law 21387
subst 21386 378 929 10369 21388
= 1 21385
* 142 268
= 10347 21391
spec 10293 17 10294
spec 21392 127 21393
subst 21390 21384 21378 21394 21388
subst 21383 21384 20945 21389 21395
subst 21383 20945 20716 20950 21396
refl 21379
law 21398
subst 21382 21378 20716 21397 21399
spec 10376 929 10378
subst 21377 21379 20717 21400 21401
refl 21374
law 21403
subst 21376 21368 20717 21402 21404
+ 1 21371
= 21372 21406
= 21370 1
* 1 163
* 5 161
= 21410 59
refl 21409
law 21412
subst 21411 163 3749 10283 21413
spec 10376 5 10378
subst 21408 21409 20715 21414 21415
refl 21369
law 21417
subst 21407 21367 20715 21416 21418
subst 21373 21374 21332 21405 21419
* 9994 25
+ 21370 10374
= 21421 21422
* 1787 8
* 1787 5
* 1787 1
+ 21425 21426
= 21424 21427
all 21428
spec 74 2532 2691
spec 21429 5 21430
spec 21423 929 21431
subst 21366 21369 21332 21420 21432
refl 21363
law 21434
subst 21365 21357 21332 21433 21435
+ 1 21360
= 21361 21437
refl 21358
law 21439
subst 21438 21077 21067 21082 21440
subst 21362 21363 21333 21436 21441
* 21183 1
+ 59 10374
= 21443 21444
spec 79 2532 20214
spec 21445 20773 21446
subst 21331 21358 21333 21442 21447
subst 21331 21333 21188 21356 21448
refl 21328
law 21450
subst 21330 21322 21188 21449 21451
+ 1 21325
= 21326 21453
= 21324 1
* 51 929
+ 1988 21456
* 51 9759
+ 4719 21458
= 21459 1
+ 5 21456
+ 17 21458
= 21462 25
spec 56 929 2691
refl 21461
law 21465
subst 21463 21456 929 21464 21466
+ 1 21458
= 21459 21468
refl 21457
law 21470
subst 21469 1988 5 14902 21471
subst 21460 21461 20773 21467 21472
* 51 25
+ 4719 55
= 21474 21475
spec 7752 5 7753
spec 21476 929 21477
subst 21455 21457 20773 21473 21478
refl 21323
law 21480
subst 21454 21321 20773 21479 21481
subst 21327 21328 21189 21452 21482
* 21184 1
+ 55 21443
= 21484 21485
spec 6561 21180 6562
spec 21486 20773 21487
subst 21186 21323 21189 21483 21488
subst 21186 21189 21111 21320 21489
* 21181 475
* 21184 752
= 21492 21484
refl 21491
law 21494
subst 21493 475 20773 21089 21495
* 1 752
= 20712 21497
= 696 1
+ 21180 51
+ 21183 51
= 21501 1
+ 51 2532
+ 1 21503
+ 5 246
= 21505 7720
spec 34 1 2691
spec 33 51 21507
spec 21506 2532 21508
+ 2532 51
+ 1 21510
+ 9994 51
+ 5 21512
= 21513 8
+ 9994 1
+ 1 9994
= 21515 21516
spec 15 2532 2691
spec 21517 51 21518
refl 21511
law 21520
subst 21514 21510 21503 21519 21521
+ 21183 1
+ 5 21515
= 21523 21524
spec 22 2532 20093
spec 21525 51 21526
subst 21502 21511 21504 21522 21527
subst 21502 21504 21181 21509 21528
s 21180
= 1 21501
+ 21180 0
s 21532
+ 21183 0
s 21534
= 21535 208
add0 21180
law 21537
refl 21533
law 21539
subst 21536 21532 21180 21538 21540
addS 21180 0
law 21542
subst 21502 21533 21530 21541 21543
refl 21500
law 21545
subst 21531 21500 21530 21544 21546
= 696 208
= 598 1
* 6375 1
* 6570 5
= 21551 1
+ 55 268
+ 1988 761
= 21554 1
+ 1 268
+ 5 761
= 21557 8
refl 21556
law 21559
subst 21558 268 2532 10383 21560
+ 1 761
= 21554 21562
refl 21553
law 21564
subst 21563 55 1 6550 21565
subst 21555 21556 21180 21561 21566
spec 14909 1 14910
subst 21552 21553 21180 21567 21568
= 598 64
refl 318
law 21571
subst 21570 313 6375 14930 21572
subst 21549 21550 21180 21569 21573
refl 474
law 21575
subst 21548 318 21180 21574 21576
subst 21499 21530 21500 21547 21577
subst 21499 21500 21181 21529 21578
refl 476
law 21580
subst 21498 474 21181 21579 21581
subst 21179 21491 21182 21496 21582
subst 21179 21182 21111 21490 21583
refl 477
law 21585
subst 21178 476 21111 21584 21586
subst 20714 21112 20723 21177 21587
subst 20714 20723 481 21107 21588
gen 21589
gen 21590
gen 21591
gen 21592
mp 486 20711 21593
intro 21594
imp 453 19566
all 21596
imp 21597 89
all 21598
imp 21599 89
imp 219 21600
all 21601
spec 21601 1 2691
mp 107 21603 14658
intro 21604
imp 317 19566
all 21606
imp 21607 89
all 21608
imp 21609 89
imp 409 21610
imp 21601 21611
all 21612
imp 7473 464
all 21614
imp 21615 89
all 21616
imp 21617 89
imp 112 21618
ind 21601
s 17739
* 21621 1
* 333 0
s 21623
= 21622 21624
imp 21625 89
all 21626
imp 21627 89
imp 7473 21628
all 21629
spec 21616 0 2691
mp 21630 21631 7487
intro 21632
intro 21633
mp 21619 21620 21634
spec 18829 5 18830
mp 117 21636 18832
mp 409 21637 2691
mp 219 2691 21638
* 16488 17
s 21640
= 19574 21641
imp 21642 89
all 21643
imp 21644 89
imp 9239 21645
all 21646
imp 21647 89
all 21648
imp 21649 89
* 414 5
= 21651 19752
imp 21652 89
all 21653
imp 21654 89
imp 21655 89
all 21656
* 544 5
= 21658 19763
imp 21659 89
all 21660
imp 21661 89
imp 21662 89
all 21663
imp 21664 89
imp 786 21665
imp 2733 21666
imp 18483 21667
imp 5665 21668
imp 17734 4335
imp 259 21670
all 21671
* 715 5
s 19788
= 21673 21674
imp 21675 89
all 21676
imp 21677 89
imp 21678 89
all 21679
imp 21680 89
imp 409 21681
imp 2754 21682
imp 21672 21683
imp 10626 21684
all 21685
imp 393 9334
imp 259 21687
all 21688
* 2043 5
* 1043 1
s 21691
= 21690 21692
imp 21693 89
all 21694
imp 21695 89
imp 21696 89
all 21697
imp 21698 89
imp 409 21699
imp 405 21700
imp 21689 21701
imp 10664 21702
all 21703
all 21704
spec 430 127 2691
spec 21705 17 21706
spec 21686 17 21707
spec 21669 5 21708
mp 389 21709 2691
mp 401 21710 2691
mp 2729 21711 3614
mp 2064 21712 2691
* 19874 17
s 21714
= 19900 21715
imp 21716 89
all 21717
imp 21718 89
imp 2597 21719
all 21720
imp 21721 89
all 21722
imp 21723 89
* 9241 1
* 18718 17
s 21726
= 21725 21727
imp 21728 89
all 21729
imp 21730 89
imp 9505 21731
all 21732
imp 21733 89
all 21734
imp 21735 89
* 142 21715
+ 21737 17
* 19874 21738
s 21739
= 19900 21740
imp 21741 89
all 21742
imp 21743 89
imp 2597 21744
all 21745
* 17 19752
+ 21747 1
spec 21734 21748 2691
* 2043 1
= 21750 5
imp 21751 89
all 21752
imp 21753 89
s 19975
* 19623 21755
* 127 21755
+ 21757 5
* 16488 21758
s 21759
= 1 21740
* 19874 1
s 21762
* 142 21763
+ 21764 1
* 19874 21765
s 21766
* 19876 21763
= 21767 21768
* 18718 1
s 21770
* 5 21771
+ 21772 1
* 18718 21773
s 21774
* 18718 5
s 21776
* 21777 21771
= 21775 21778
all 21779
spec 441 16488 2691
spec 21780 127 21781
spec 21769 5 21782
refl 21760
law 21784
subst 21761 21760 21756 21783 21785
imp 4290 89
* 19876 21715
= 19900 21788
imp 21789 89
all 21790
imp 21791 89
* 18718 394
s 21793
= 21750 21794
imp 21795 89
all 21796
imp 21797 89
* 21794 5
= 21750 21799
imp 21800 89
all 21801
imp 21802 89
imp 21798 21803
= 19833 17
imp 21805 89
all 21806
imp 21807 89
= 19833 69
imp 21809 89
all 21810
imp 21811 89
imp 21808 21812
all 21813
* 208 542
s 21815
spec 279 21816 2691
spec 21814 19623 21817
spec 21804 21755 21818
= 21725 21794
imp 21820 89
all 21821
imp 21822 89
imp 3040 21823
spec 21824 1 2691
spec 224 142 14320
spec 281 142 10557
mp 2597 21827 2691
mp 3947 21826 21828
mp 21787 21829 2691
mp 760 21825 21830
mp 19904 21819 21831
mp 21792 2691 21832
intro 21833
* 18718 127
s 21835
* 21794 21836
= 21725 21837
imp 21838 89
all 21839
imp 21840 89
subst 1205 1 142 2691 2936
* 2097 720
s 21843
* 21844 1
= 21845 5
imp 21846 89
all 21847
imp 21848 89
* 21755 19623
= 1 21788
* 19876 1
* 1 19876
= 21852 21853
spec 66 19623 2691
spec 21854 21755 21855
refl 21756
law 21857
subst 21851 21756 21850 21856 21858
* 8804 1
= 21860 21715
imp 21861 89
all 21862
imp 21863 89
= 21845 21836
imp 21865 89
all 21866
imp 21867 89
* 21836 5
= 21845 21869
imp 21870 89
all 21871
imp 21872 89
imp 21868 21873
* 4181 896
s 21875
* 21876 1
= 21877 17
imp 21878 89
all 21879
imp 21880 89
= 21877 69
imp 21882 89
all 21883
imp 21884 89
imp 21881 21885
all 21886
spec 279 8775 2691
spec 21887 21755 21888
spec 21874 19623 21889
* 8775 17
= 21891 21755
spec 21862 17 2691
mp 21892 21893 2691
intro 21894
mp 21864 21890 21895
subst 21849 21850 21756 21859 21896
subst 21841 142 1 21842 21897
mp 21792 2691 21898
intro 21899
mp 21787 21834 21900
intro 21901
dne 21902
subst 21754 21756 21760 21786 21903
intro 21904
gen 21905
mp 21746 21749 21906
intro 21907
mp 21736 2691 21908
intro 21909
gen 21910
mp 21654 2691 21911
intro 21912
dne 21913
mp 21724 2691 21914
intro 21915
gen 21916
mp 21657 21713 21917
intro 21918
dne 21919
mp 21650 2691 21920
intro 21921
gen 21922
mp 21599 21639 21923
intro 21924
dne 21925
intro 21926
intro 21927
gen 21928
mp 21613 21635 21929
mp 21602 21605 21930
intro 21931
intro 21932
gen 21933
gen 21934
mp 473 21595 21935
intro 21936
* 17 3315
+ 21938 5
* 127 21939
s 21940
= 21941 1
* 5 1361
* 1 21943
+ 2591 1069
+ 21944 21945
+ 51 21946
* 3143 3315
= 1 21948
= 21948 1
+ 51 1069
+ 51 2591
* 21951 21952
+ 51 929
* 21954 14743
= 21955 1
+ 21944 1069
+ 21952 21957
* 5 20716
+ 21959 929
+ 14743 21960
= 21961 1
+ 2591 21957
+ 51 21963
+ 3749 21960
+ 51 21965
= 21966 246
+ 21959 1
+ 3749 21968
+ 21959 6516
= 21969 21970
+ 945 8
+ 5 14747
= 21972 21973
all 21974
spec 34 2591 2691
spec 21975 21944 21976
spec 21971 1069 21977
refl 21964
law 21979
subst 21967 21963 21946 21978 21980
+ 14743 1
+ 51 6516
= 21982 21983
spec 7722 2591 7723
spec 21984 21957 21985
subst 21962 21964 21947 21981 21986
* 51 21952
* 1069 21952
+ 21988 21989
* 51 14743
* 929 14743
+ 21991 21992
= 21993 1
+ 21952 21989
+ 14743 21992
= 21996 21982
= 21992 1
+ 1069 21944
+ 1 929
= 930 22000
spec 15 1069 2691
spec 22001 21944 22002
* 1069 2591
+ 21008 22004
* 929 51
* 929 3749
+ 22006 22007
= 22008 1
+ 1069 22004
+ 929 22007
= 22011 930
= 22007 1
* 1 1361
* 5 22014
* 5 13944
* 17 22016
= 22017 1
* 64 1361
spec 21017 1361 21018
* 59 1361
* 69 13944
* 1 13944
= 22022 22023
refl 22021
law 22025
subst 22024 59 64 9717 22026
= 1 22022
spec 10275 1 10276
spec 84 1361 22029
subst 22028 22021 22015 22030 22026
subst 22018 22021 22019 22027 22031
subst 22018 22019 21944 22020 22032
* 17 2591
* 5 22034
* 127 3749
* 17 22036
= 22037 70
= 22036 1
* 2591 17
spec 10406 17 10407
* 70 17
* 163 127
= 22043 2532
refl 22042
law 22045
subst 22044 70 2591 6528 22046
= 1 22043
spec 10274 17 10417
subst 22048 22042 22034 22049 22046
subst 22039 22042 22040 22047 22050
subst 22039 22040 22014 22041 22051
refl 22035
law 22053
subst 22038 22034 22014 22052 22054
spec 12018 2591 12019
subst 22013 22035 22015 22055 22056
subst 22013 22015 21944 22033 22057
refl 22010
law 22059
subst 22012 22004 21944 22058 22060
+ 1 22007
= 22008 22062
spec 53 1069 2691
refl 22005
law 22065
subst 22063 21008 1069 22064 22066
subst 22009 22010 21999 22061 22067
* 929 246
+ 22006 10399
= 22069 22070
* 9759 8
+ 10262 10427
= 22072 22073
all 22074
spec 74 1069 2691
spec 22075 51 22076
spec 22071 2591 22077
subst 21998 22005 21999 22068 22078
subst 21998 21999 21957 22003 22079
refl 21995
law 22081
subst 21997 21989 21957 22080 22082
+ 1 21992
= 21993 22084
= 21991 1
* 51 2591
+ 1233 22087
* 51 3749
+ 1233 22089
= 22090 1
+ 51 22087
+ 51 22089
= 22093 246
spec 56 2591 2691
refl 22092
law 22096
subst 22094 22087 2591 22095 22097
+ 1 22089
= 22090 22099
refl 22088
law 22101
subst 22100 1233 51 7736 22102
subst 22091 22092 21952 22098 22103
spec 7748 2591 7754
subst 22086 22088 21952 22104 22105
refl 21990
law 22107
subst 22085 21988 21952 22106 22108
subst 21994 21995 21958 22083 22109
* 21954 1
+ 55 10399
= 22111 22112
spec 6561 1069 6562
spec 22113 21952 22114
subst 21956 21990 21958 22110 22115
subst 21956 21958 21947 21987 22116
* 21951 432
* 21954 3315
= 22119 22111
= 3315 1
+ 2591 51
+ 1 3749
= 6516 22123
spec 15 2591 2691
spec 22124 51 22125
s 2591
= 1 14746
= 14746 1
+ 2591 0
s 22130
= 14762 208
add0 2591
law 22133
refl 22131
law 22135
subst 22132 22130 2591 22134 22136
addS 2591 0
law 22138
subst 22129 22131 22127 22137 22139
refl 22122
law 22141
subst 22128 22122 22127 22140 22142
= 3315 208
refl 432
law 22145
subst 22144 70 2591 6528 22146
subst 22121 22127 22122 22143 22147
subst 22121 22122 21952 22126 22148
refl 22118
law 22150
subst 22120 432 21952 22149 22151
* 1 3315
= 21948 22153
= 3143 1
+ 1069 51
spec 22001 51 22002
+ 929 51
= 1 22158
= 22158 1
+ 1069 0
s 22161
+ 929 0
s 22163
= 22164 208
add0 1069
law 22166
refl 22162
law 22168
subst 22165 22161 1069 22167 22169
addS 1069 0
law 22171
subst 22160 22162 1070 22170 22172
refl 22156
law 22174
subst 22159 22156 1070 22173 22175
= 3143 208
refl 437
law 22178
subst 22177 69 1069 9787 22179
subst 22155 1070 22156 22176 22180
subst 22155 22156 21951 22157 22181
refl 438
law 22183
subst 22154 437 21951 22182 22184
subst 21950 22118 21953 22152 22185
subst 21950 21953 21947 22117 22186
subst 21949 438 21947 22187 22184
+ 21946 51
+ 3749 929
+ 21959 22190
+ 22191 51
= 22192 1
+ 51 21945
+ 21944 22194
+ 21959 246
+ 51 21968
= 22196 22197
* 17 20736
+ 22199 8
+ 22199 1
+ 5 22201
= 22200 22202
all 22203
spec 34 21944 2691
spec 22204 51 22205
spec 22198 21945 22206
+ 21945 51
+ 21944 22208
+ 22190 51
+ 21959 22210
= 22211 21968
= 22210 1
+ 2591 21951
+ 3749 246
= 22215 21983
spec 21975 51 21976
spec 22216 1069 22217
+ 2591 22156
+ 3749 22158
= 22220 6516
refl 22219
law 22222
subst 22221 22156 21951 22157 22223
+ 22190 1
+ 3749 930
= 22225 22226
+ 945 5
+ 22228 1
= 22229 21972
all 22230
spec 23 2591 2691
spec 22231 1069 22232
spec 22227 51 22233
subst 22213 22219 22214 22224 22234
subst 22213 22214 22194 22218 22235
refl 22209
law 22237
subst 22212 22208 22194 22236 22238
+ 22191 1
+ 21959 22225
= 22240 22241
+ 22199 5
+ 22243 1
= 22244 22200
all 22245
spec 23 21944 2691
spec 22246 21945 22247
spec 22242 51 22248
subst 22193 22209 22195 22239 22249
subst 22193 22195 21947 22207 22250
s 21946
= 1 22192
+ 21946 0
s 22254
+ 22191 0
s 22256
= 22257 208
add0 21946
law 22259
refl 22255
law 22261
subst 22258 22254 21946 22260 22262
addS 21946 0
law 22264
subst 22193 22255 22252 22263 22265
refl 22189
law 22267
subst 22253 22189 22252 22266 22268
= 21941 208
= 21940 1
* 1 1069
+ 22272 5
+ 1 22273
* 17 22274
* 5 929
+ 22276 17
+ 5 22277
* 127 22278
= 22279 1
* 17 22273
+ 70 22281
* 127 22277
+ 163 22283
= 22284 1
+ 2591 22281
+ 3749 22283
= 22287 6516
= 22283 1
* 17 22272
+ 22290 69
* 127 22276
+ 22292 378
= 22293 1
+ 21944 69
+ 21959 378
= 22296 21968
refl 22295
law 22298
subst 22297 69 1069 9787 22299
+ 1 378
= 22293 22301
= 22292 1
* 17 1069
* 1 22304
* 5 21378
= 22306 59
= 21378 1
* 1069 17
spec 12018 17 12019
* 69 17
= 21384 2532
refl 22311
law 22313
subst 22312 69 1069 9787 22314
= 1 21384
spec 12028 17 12029
subst 22316 22311 22304 22317 22314
subst 22308 22311 22309 22315 22318
subst 22308 22309 21943 22310 22319
refl 22305
law 22321
subst 22307 22304 21943 22320 22322
* 2591 1069
spec 10406 1069 10407
* 70 1069
* 163 929
= 22327 10360
refl 22326
law 22329
subst 22328 70 2591 6528 22330
= 1 22327
spec 10274 1069 10417
subst 22332 22326 22290 22333 22330
subst 22303 22326 22324 22331 22334
subst 22303 22324 22305 22325 22335
subst 22303 22305 21944 22323 22336
refl 22291
law 22338
subst 22302 22290 21944 22337 22339
subst 22294 22295 21957 22300 22340
+ 22276 1
* 127 22342
+ 22292 268
= 22343 22344
spec 20923 22272 20924
spec 22345 5 22346
subst 22289 22291 21957 22341 22347
refl 22286
law 22349
subst 22288 22281 21957 22348 22350
+ 1 22283
= 22284 22352
refl 22282
law 22354
subst 22353 70 2591 6528 22355
subst 22285 22286 21963 22351 22356
spec 20923 1 20924
spec 20157 22273 22358
subst 22280 22282 21963 22357 22359
subst 22280 21963 21946 21978 22360
= 21940 268
= 21939 1
+ 22273 1
+ 22277 5
= 22365 1
+ 22272 13
+ 22276 8
+ 5 22342
= 22368 22369
* 17 9759
+ 22371 8
+ 22371 1
+ 5 22373
= 22372 22374
all 22375
spec 34 22272 2691
spec 22376 1 22377
spec 22370 5 22378
+ 22272 8
+ 22276 18
= 22381 22342
refl 22380
law 22383
subst 22382 8 13 12726 22384
+ 22277 1
+ 22276 25
= 22386 22387
+ 22371 5
+ 22389 1
= 22390 22372
all 22391
spec 23 22272 2691
spec 22392 5 22393
spec 22388 1 22394
subst 22366 22380 22367 22385 22395
subst 22366 22367 22274 22379 22396
= 21939 13
= 21938 1
* 5 21952
* 17 14743
= 22401 1
+ 5 22272
spec 6459 22272 6460
* 5 2591
+ 6636 22405
* 17 3749
+ 9811 22407
= 22408 1
+ 5 22405
+ 17 22407
= 22411 25
= 22407 1
* 64 17
spec 21017 17 21018
* 59 17
* 69 127
= 22417 2532
refl 22416
law 22419
subst 22418 59 64 9717 22420
= 1 22417
spec 84 17 22029
subst 22422 22416 22405 22423 22420
subst 22413 22416 22414 22421 22424
subst 22413 22414 22272 22415 22425
refl 22410
law 22427
subst 22412 22405 22272 22426 22428
+ 1 22407
= 22408 22430
refl 22406
law 22432
subst 22431 6636 5 13930 22433
subst 22409 22410 22403 22429 22434
spec 20173 2591 20174
subst 22402 22406 22403 22435 22436
subst 22402 22403 22273 22404 22437
= 21938 70
refl 433
law 22440
subst 22439 432 21952 22149 22441
subst 22399 22400 22273 22438 22442
refl 434
law 22444
subst 22398 433 22273 22443 22445
subst 22363 22364 22274 22397 22446
refl 435
law 22448
subst 22362 434 22274 22447 22449
subst 22271 22275 21946 22361 22450
refl 436
law 22452
subst 22270 435 21946 22451 22453
subst 21942 22252 22189 22269 22454
subst 21942 22189 21947 22251 22455
subst 21942 21947 438 22188 22456
gen 22457
gen 22458
gen 22459
mp 442 21937 22460
intro 22461
* 878 5
* 8775 1
s 22464
= 22463 22465
imp 22466 89
all 22467
imp 22468 89
imp 22469 89
all 22470
imp 22471 89
= 58 394
imp 22473 89
all 22474
spec 18482 208 2691
spec 250 1 2691
mp 250 22476 22477
spec 5466 127 5467
+ 208 5
= 22480 17
spec 451 5 2691
+ 6 17
= 22483 1
+ 51 13
+ 183 5
= 1 22486
= 22486 1
+ 6437 5
= 22489 1
+ 51 18
= 22491 246
refl 7720
law 22493
subst 22492 8 13 12726 22494
spec 15561 1 15562
subst 22490 7720 22485 22495 22496
= 22486 13
refl 7
law 22499
subst 22498 6 6435 6479 22500
subst 22488 7719 22485 22497 22501
subst 22487 7 22485 22502 22500
+ 246 5
spec 7721 5 15180
= 22483 42
refl 22480
law 22507
subst 22506 208 246 14611 22508
subst 22484 22504 22485 22505 22509
subst 22484 22485 7 22503 22510
subst 22484 7 17 2691 22511
mp 22481 22482 22512
intro 22513
mp 453 22479 22514
mp 14011 22515 2691
mp 786 22478 22516
* 2735 5
s 21860
= 22518 22519
imp 22520 89
all 22521
imp 22522 89
imp 22523 89
all 22524
imp 22525 89
* 878 1
* 877 877
* 877 22528
s 22529
= 22527 22530
imp 22531 89
all 22532
= 246 877
imp 22534 89
all 22535
imp 22536 89
spec 376 410 2691
spec 7171 394 7172
mp 7161 22539 7174
mp 10626 22540 2691
mp 22537 22538 22541
* 16473 5
s 21845
= 22543 22544
imp 22545 89
all 22546
imp 22547 89
imp 22548 89
all 22549
imp 22550 89
* 591 2734
* 14265 22552
+ 22553 5
* 2735 22554
= 22555 22519
imp 22556 89
all 22557
imp 22558 89
* 313 877
* 6000 22560
+ 22561 1
spec 22549 22562 2691
* 878 22562
* 8775 22561
s 22565
= 22564 22566
spec 22557 22561 2691
= 22555 1
* 878 22561
+ 22570 22527
* 2735 22553
+ 22572 22518
= 22573 1
+ 22570 22530
* 2734 2734
* 2734 22576
s 22577
+ 22572 22578
= 22579 1
* 543 22561
s 22581
+ 22570 22582
* 913 22553
s 22584
+ 22572 22585
= 22586 1
+ 878 543
* 22588 22561
s 22589
+ 2735 913
* 22591 22553
s 22592
* 1 22553
s 22594
= 22593 22595
= 1 8804
= 8804 1
+ 313 183
* 22599 542
s 22600
+ 591 313
* 22602 549
s 22603
= 22604 1
+ 877 543
s 22606
= 1 22591
+ 2735 1
+ 2734 1
s 22610
= 22609 22611
spec 11 877 2691
spec 22612 543 22613
refl 22588
law 22615
subst 22608 22588 22607 22614 22616
= 22604 208
* 22602 1
+ 601 318
= 22619 22620
+ 593 5
* 22622 1
+ 6912 59
= 22623 22624
all 22625
spec 80 313 2691
spec 22626 183 22627
spec 22621 542 22628
refl 22601
law 22630
subst 22618 22600 22606 22629 22631
subst 22605 22607 22588 22617 22632
s 11896
= 8804 22634
+ 313 17
s 22636
= 1 22602
addS 313 17
law 22639
refl 22599
law 22641
subst 22638 22599 22637 22640 22642
= 593 208
+ 591 127
= 1 22645
refl 22636
law 22647
subst 22646 22636 142 2691 22648
refl 591
law 22650
subst 22644 142 22636 22649 22651
subst 20300 22637 22599 22643 22652
refl 8775
law 22654
subst 22635 591 22599 22653 22655
subst 22598 22601 22588 22633 22656
subst 22597 8775 22588 22657 22655
refl 22590
law 22659
subst 22596 22588 8775 22658 22660
+ 22570 22581
s 22662
+ 22572 22584
s 22664
= 22665 208
= 1 22592
* 22591 1
* 2735 1
* 913 1
+ 22669 22670
= 22668 22671
+ 16473 5
* 22673 1
* 16473 1
+ 22675 59
= 22674 22676
all 22677
spec 80 878 2691
spec 22678 543 22679
spec 22672 22561 22680
refl 22589
law 22682
subst 22667 22589 22662 22681 22683
refl 22663
law 22685
subst 22666 22662 22589 22684 22686
addS 22570 22581
law 22688
subst 22587 22663 22590 22687 22689
subst 22587 22590 22566 22661 22690
+ 22572 208
= 22579 22692
= 1 22584
= 22584 1
* 183 6000
* 542 22560
* 22696 22697
* 549 22552
* 1 22699
= 22700 22577
* 313 14265
= 1 22702
= 22702 1
* 313 2007
* 591 7992
= 22706 601
refl 22705
law 22708
subst 22707 2007 542 2691 22709
+ 22276 3749
+ 1069 22711
+ 5 22712
= 1 22706
= 22706 1
+ 5 1069
* 6375 22716
* 6570 20718
= 22718 1
+ 22716 22711
+ 20718 1
+ 17 930
= 22721 22722
spec 6403 1069 6404
spec 22723 22711 22724
* 51 22716
* 127 22716
+ 22726 22727
* 51 20718
* 142 20718
+ 22729 22730
= 22731 1
+ 22716 22727
+ 20718 22730
= 22734 22721
= 22730 1
+ 3749 22276
spec 14749 22276 14750
* 127 1069
+ 163 22739
* 142 929
+ 161 22741
= 22742 1
+ 3749 22739
+ 945 22741
= 22745 14747
= 22741 1
* 5 378
* 17 751
= 22749 70
refl 22748
law 22751
subst 22750 378 929 10369 22752
* 3749 17
spec 10271 17 10277
* 163 17
* 161 127
= 22757 2532
refl 22756
law 22759
subst 22758 163 3749 10283 22760
= 1 22757
spec 10289 17 10295
subst 22762 22756 22739 22763 22760
subst 22747 22756 22754 22761 22764
subst 22747 22754 22748 22755 22765
subst 22747 22748 22276 22753 22766
refl 22744
law 22768
subst 22746 22739 22276 22767 22769
+ 1 22741
= 22742 22771
refl 22740
law 22773
subst 22772 163 3749 10283 22774
subst 22743 22744 22737 22770 22775
* 142 25
+ 161 1620
= 22777 22778
* 394 8
+ 1586 1588
= 22780 22781
all 22782
spec 74 127 2691
spec 22783 5 22784
spec 22779 1069 22785
subst 22736 22740 22737 22776 22786
subst 22736 22737 22711 22738 22787
refl 22733
law 22789
subst 22735 22727 22711 22788 22790
+ 1 22730
= 22731 22792
= 22729 1
* 51 1069
+ 1988 22795
+ 4719 21456
= 22797 1
+ 5 22795
+ 17 21456
= 22800 25
spec 56 1069 2691
refl 22799
law 22803
subst 22801 22795 1069 22802 22804
+ 1 21456
= 22797 22806
refl 22796
law 22808
subst 22807 1988 5 14902 22809
subst 22798 22799 22716 22805 22810
spec 21476 1069 21477
subst 22794 22796 22716 22811 22812
refl 22728
law 22814
subst 22793 22726 22716 22813 22815
subst 22732 22733 22720 22791 22816
spec 14909 22716 14910
subst 22719 22728 22720 22817 22818
subst 22719 22720 22713 22725 22819
* 6375 2007
* 6570 7992
= 22822 14907
= 7992 1
* 6437 5
* 6375 17
= 22826 1
+ 1988 69
+ 4719 378
= 22829 1
+ 5 69
+ 17 378
= 22832 25
refl 22831
law 22834
subst 22833 69 1069 9787 22835
= 22829 22301
refl 22828
law 22838
subst 22837 1988 5 14902 22839
subst 22830 22831 22716 22836 22840
= 21550 21553
spec 6561 17 6562
spec 22842 5 22843
subst 22827 22828 22716 22841 22844
= 7992 2591
= 313 1
spec 12295 51 12296
= 1 6387
= 6387 1
= 14917 208
refl 6466
law 22852
subst 22851 6189 17 6191 22853
addS 17 0
law 22855
subst 22850 6466 183 22854 22856
refl 5514
law 22858
subst 22849 5514 183 22857 22859
subst 22847 5514 6437 22848 22860
refl 2007
law 22862
subst 22846 183 6437 22861 22863
subst 22824 22825 22716 22845 22864
refl 22821
law 22866
subst 22823 2007 22716 22865 22867
* 1 7992
= 22706 22869
subst 22870 313 6375 14930 22709
subst 22715 22821 22717 22868 22871
subst 22715 22717 22713 22820 22872
subst 22714 22705 22713 22873 22709
* 6437 14885
+ 17 945
* 6375 22876
= 22877 1
+ 1069 22276
+ 14885 22879
+ 929 22371
+ 22876 22881
= 22882 1
+ 3749 22879
+ 5 22884
+ 945 22881
+ 17 22886
= 22887 25
= 22886 1
+ 1069 22737
+ 945 22371
+ 929 22891
= 22892 930
refl 22890
law 22894
subst 22893 22737 22711 22738 22895
+ 945 930
+ 929 14747
= 22897 22898
+ 9952 8
+ 9952 1
+ 5 22901
= 22900 22902
all 22903
spec 34 3749 2691
spec 22904 1069 22905
spec 22899 22276 22906
subst 22889 22890 22712 22896 22907
refl 22885
law 22909
subst 22888 22884 22712 22908 22910
+ 22876 1
+ 17 14747
= 22912 22913
spec 6403 3749 6404
spec 22914 22879 22915
subst 22883 22885 22713 22911 22916
* 51 14885
* 17 14885
+ 22918 22919
* 51 22876
* 127 22876
+ 22921 22922
= 22923 1
+ 14885 22919
+ 22876 22922
= 22926 22912
= 22922 1
+ 69 22407
* 127 945
+ 378 22930
= 22931 1
+ 1069 22407
+ 929 22930
= 22934 930
= 22930 1
* 1069 127
spec 12018 127 12019
* 378 142
= 22939 4174
refl 22417
law 22941
subst 22940 69 1069 9787 22942
= 1 22939
spec 12028 127 12029
subst 22944 22417 22407 22945 22942
subst 22936 22417 22937 22943 22946
subst 22936 22937 22276 22938 22947
refl 22933
law 22949
subst 22935 22407 22276 22948 22950
+ 1 22930
= 22931 22952
refl 22929
law 22954
subst 22953 69 1069 9787 22955
subst 22932 22933 22879 22951 22956
* 127 25
+ 378 268
= 22958 22959
spec 20923 5 20924
spec 22960 3749 22961
subst 22928 22929 22879 22957 22962
refl 22925
law 22964
subst 22927 22919 22879 22963 22965
+ 1 22922
= 22923 22967
= 22921 1
+ 1988 22089
* 51 945
+ 4719 22971
= 22972 1
+ 5 22089
+ 17 22971
= 22975 25
spec 56 3749 2691
refl 22974
law 22978
subst 22976 22089 3749 22977 22979
+ 1 22971
= 22972 22981
refl 22970
law 22983
subst 22982 1988 5 14902 22984
subst 22973 22974 14885 22980 22985
spec 21476 3749 21477
subst 22969 22970 14885 22986 22987
refl 22920
law 22989
subst 22968 22918 14885 22988 22990
subst 22924 22925 22880 22966 22991
spec 22842 14885 22843
subst 22878 22920 22880 22992 22993
subst 22878 22880 22713 22917 22994
* 6437 6000
* 6375 14265
= 22997 21550
refl 22996
law 22999
subst 22998 6000 14885 14934 23000
* 1 14265
= 22702 23002
refl 22696
law 23004
subst 23003 183 6437 22861 23005
subst 22704 22996 22875 23001 23006
subst 22704 22875 22713 22995 23007
subst 22704 22713 22705 22874 23008
subst 22704 22705 877 22710 23009
subst 22703 22696 877 23010 23005
* 2734 1
= 23012 22577
= 1 22699
= 22699 1
* 542 313
* 23016 877
* 549 591
* 23018 2734
* 1 2734
= 23019 23020
spec 11897 313 11898
refl 23017
law 23023
subst 23021 23016 877 23022 23024
= 1 23019
* 23018 1
* 549 601
= 23027 23028
spec 11923 313 11924
spec 23029 877 23030
subst 23026 23017 22697 23031 23024
subst 23015 23017 22528 23025 23032
refl 22697
law 23034
subst 23014 22697 22528 23033 23035
refl 22529
law 23037
subst 23013 22528 22697 23036 23038
subst 22701 877 22696 23011 23039
* 14265 1
* 913 23041
* 22702 9287
= 23042 23043
* 3047 59
* 598 9373
= 23045 23046
all 23047
* 4598 59
* 2218 70
= 23049 23050
all 23051
all 23052
spec 384 183 2691
spec 23053 542 23054
spec 23048 6000 23055
spec 23044 22560 23056
subst 22695 22698 22529 23040 23057
refl 22581
law 23059
subst 22694 22581 22529 23058 23060
refl 22575
law 23062
subst 22693 22529 22581 23061 23063
subst 22580 22583 22566 22691 23064
+ 22572 1
= 22573 23066
refl 22571
law 23068
subst 23067 22527 22530 2691 23069
subst 22574 22575 22566 23065 23070
+ 22553 1
* 2735 23072
+ 22572 22669
= 23073 23074
* 16473 8
+ 22543 22675
= 23076 23077
all 23078
spec 74 878 2691
spec 23079 22561 23080
spec 23075 1 23081
subst 22569 22571 22566 23071 23082
mp 22567 22568 23083
intro 23084
mp 22559 22563 23085
intro 23086
mp 22551 2691 23087
intro 23088
gen 23089
mp 22533 22542 23090
intro 23091
dne 23092
mp 22526 2691 23093
intro 23094
gen 23095
mp 22475 22517 23096
intro 23097
dne 23098
mp 22472 2691 23099
intro 23100
gen 23101
mp 408 2691 23102
intro 23103
dne 23104
intro 23105
intro 23106
intro 23107
intro 23108
gen 23109
gen 23110
gen 23111
gen 23112
mp 431 22462 23113
intro 23114
* 751 69
= 23116 1
* 127 83
* 127 69
* 142 23119
= 23120 1
* 127 21016
* 161 163
= 1 23123
spec 10289 70 10295
refl 380
law 23126
subst 23124 380 23122 23125 23127
= 23120 1620
= 23119 1
* 17 163
= 1 23131
= 23131 1
= 23131 70
refl 21016
law 23135
subst 23134 70 2591 6528 23136
subst 23133 22405 22272 22426 23137
subst 23132 21016 22272 23138 23136
* 17 64
= 22739 1
* 1 69
= 22748 59
refl 23142
law 23144
subst 23143 69 1069 9787 23145
* 2591 5
spec 10406 5 10407
* 70 5
= 22756 2591
refl 23149
law 23151
subst 23150 70 2591 6528 23152
= 1 22756
spec 10274 5 10417
subst 23154 23149 23140 23155 23152
subst 23141 23149 23147 23153 23156
subst 23141 23147 23142 23148 23157
subst 23141 23142 22272 23146 23158
= 23119 268
refl 83
law 23161
subst 23160 59 64 9717 23162
subst 23130 23140 22272 23159 23163
subst 23130 22272 21016 23139 23164
refl 23118
law 23166
subst 23129 83 21016 23165 23167
subst 23121 23122 380 23128 23168
spec 21392 59 21393
subst 23117 23118 380 23169 23170
gen 23171
gen 23172
gen 23173
gen 23174
mp 385 23115 23175
intro 23176
* 17 1361
s 23178
= 2245 23179
imp 23180 89
all 23181
imp 23182 89
s 59
* 6 23184
= 23185 371
spec 23181 23184 2691
s 64
* 208 23188
* 1 13745
s 23190
= 23189 23191
* 6 5
s 23193
* 8432 23194
= 23195 1
+ 13745 23190
+ 13745 23197
+ 13745 23198
+ 1 23199
+ 1 23200
+ 1 23201
+ 51 23202
+ 51 23203
* 208 14217
s 23205
* 6 1243
s 23207
= 1 23208
= 23208 1
+ 23203 51
+ 369 370
+ 369 23212
+ 369 23213
+ 5 23214
+ 5 23215
+ 5 23216
+ 51 23217
+ 23218 51
= 23219 1
+ 23202 51
+ 51 23221
+ 23217 51
+ 51 23223
= 23224 246
= 23223 1
+ 51 23201
+ 1 23227
spec 21506 23201 21508
+ 23201 51
+ 1 23230
+ 23216 51
+ 5 23232
= 23233 8
= 23232 1
+ 51 23200
+ 1 23236
spec 21506 23200 21508
+ 23200 51
+ 1 23239
+ 23215 51
+ 5 23241
= 23242 8
= 23241 1
+ 51 23199
+ 1 23245
spec 21506 23199 21508
+ 23199 51
+ 1 23248
+ 23214 51
+ 5 23250
= 23251 8
= 23250 1
+ 51 23198
+ 13745 23254
+ 369 246
= 23256 15282
spec 15273 51 15274
spec 23257 23198 23258
+ 23198 51
+ 13745 23260
+ 23213 51
+ 369 23262
= 23263 1249
= 23262 1
+ 51 23197
+ 13745 23266
spec 23257 23197 23258
+ 23197 51
+ 13745 23269
+ 23212 51
+ 369 23271
= 23272 1249
= 23271 1
+ 51 23190
+ 13745 23275
spec 23257 23190 23258
+ 23190 51
+ 13745 23278
+ 370 51
+ 369 23280
= 23281 1249
+ 370 1
+ 1 370
= 23283 23284
spec 15 23190 2691
spec 23285 51 23286
refl 23279
law 23288
subst 23282 23278 23275 23287 23289
+ 23212 1
+ 369 23283
= 23291 23292
+ 1361 5
+ 23294 1
= 23295 15270
all 23296
spec 23 13745 2691
spec 23297 23190 23298
spec 23293 51 23299
subst 23274 23279 23276 23290 23300
subst 23274 23276 23266 23277 23301
refl 23270
law 23303
subst 23273 23269 23266 23302 23304
+ 23213 1
+ 369 23291
= 23306 23307
spec 23297 23197 23298
spec 23308 51 23309
subst 23265 23270 23267 23305 23310
subst 23265 23267 23254 23268 23311
refl 23261
law 23313
subst 23264 23260 23254 23312 23314
+ 23214 1
+ 369 23306
= 23316 23317
spec 23297 23198 23298
spec 23318 51 23319
subst 23253 23261 23255 23315 23320
subst 23253 23255 23245 23259 23321
refl 23249
law 23323
subst 23252 23248 23245 23322 23324
+ 23215 1
+ 5 23316
= 23326 23327
spec 22 23199 20093
spec 23328 51 23329
subst 23244 23249 23246 23325 23330
subst 23244 23246 23236 23247 23331
refl 23240
law 23333
subst 23243 23239 23236 23332 23334
+ 23216 1
+ 5 23326
= 23336 23337
spec 22 23200 20093
spec 23338 51 23339
subst 23235 23240 23237 23335 23340
subst 23235 23237 23227 23238 23341
refl 23231
law 23343
subst 23234 23230 23227 23342 23344
+ 23217 1
+ 5 23336
= 23346 23347
spec 22 23201 20093
spec 23348 51 23349
subst 23226 23231 23228 23345 23350
subst 23226 23228 23203 23229 23351
refl 23222
law 23353
subst 23225 23221 23203 23352 23354
+ 23218 1
+ 51 23346
= 23356 23357
spec 7722 23202 7723
spec 23358 51 23359
subst 23220 23222 23204 23355 23360
s 23203
= 1 23219
+ 23203 0
s 23364
+ 23218 0
s 23366
= 23367 208
add0 23203
law 23369
refl 23365
law 23371
subst 23368 23364 23203 23370 23372
addS 23203 0
law 23374
subst 23220 23365 23362 23373 23375
refl 23211
law 23377
subst 23363 23211 23362 23376 23378
= 23208 208
= 23207 1
* 246 15174
+ 5 369
+ 5 23383
+ 51 23384
* 6435 23385
= 23386 1
+ 1 23198
+ 15174 23388
+ 5 23213
+ 23385 23390
= 23391 1
+ 15173 23388
+ 51 23393
+ 23384 23390
+ 51 23395
= 23396 246
= 23395 1
+ 15172 23388
+ 1 23399
+ 23383 23390
+ 5 23401
= 23402 8
= 23401 1
+ 13745 23388
+ 1 23405
+ 369 23390
+ 5 23407
= 23408 8
spec 15269 23198 15275
refl 23406
law 23411
subst 23409 23405 23200 23410 23412
+ 23383 1
= 23414 15268
spec 22 13745 20093
spec 23415 23388 23416
subst 23404 23406 23201 23413 23417
refl 23400
law 23419
subst 23403 23399 23201 23418 23420
+ 23384 1
+ 5 23414
= 23422 23423
spec 22 15172 20093
spec 23424 23388 23425
subst 23398 23400 23202 23421 23426
refl 23394
law 23428
subst 23397 23393 23202 23427 23429
+ 23385 1
+ 51 23422
= 23431 23432
spec 7722 15173 7723
spec 23433 23388 23434
subst 23392 23394 23203 23430 23435
* 51 15174
* 1 15174
+ 23437 23438
* 51 23385
* 5 23385
+ 23440 23441
= 23442 1
+ 15174 23438
+ 23385 23441
= 23445 23431
= 23441 1
* 1 15173
+ 52 23448
* 5 23384
+ 6636 23450
= 23451 1
+ 1 23448
+ 5 23450
= 23454 8
= 23450 1
* 1 15172
+ 13745 23457
* 5 23383
+ 369 23459
= 23460 1249
* 5 8
+ 369 59
= 23462 23463
spec 73 1 6646
spec 23464 13745 23465
refl 23458
law 23467
subst 23461 23457 23197 23466 23468
spec 23464 15172 23465
subst 23456 23458 23198 23469 23470
refl 23453
law 23472
subst 23455 23448 23198 23471 23473
+ 1 23450
= 23451 23475
refl 23449
law 23477
subst 23476 52 1 6654 23478
subst 23452 23453 23388 23474 23479
spec 6661 15173 6662
subst 23447 23449 23388 23480 23481
refl 23444
law 23483
subst 23446 23438 23388 23482 23484
+ 1 23441
= 23442 23486
= 23440 1
* 51 15173
+ 1233 23489
* 51 23384
+ 1233 23491
= 23492 1
+ 51 23489
+ 51 23491
= 23495 246
= 23491 1
* 51 15172
+ 55 23498
* 51 23383
+ 1988 23500
= 23501 1
+ 1 23498
+ 5 23500
= 23504 8
= 23500 1
* 51 13745
+ 55 23507
* 51 369
+ 1988 23509
= 23510 1
+ 1 23507
+ 5 23509
= 23513 8
spec 56 13745 2691
refl 23512
law 23516
subst 23514 23507 13745 23515 23517
+ 1 23509
= 23510 23519
refl 23508
law 23521
subst 23520 55 1 6550 23522
subst 23511 23512 15172 23518 23523
spec 7752 1 7753
spec 7751 13745 23525
subst 23506 23508 15172 23524 23526
refl 23503
law 23528
subst 23505 23498 15172 23527 23529
+ 1 23500
= 23501 23531
refl 23499
law 23533
subst 23532 55 1 6550 23534
subst 23502 23503 15173 23530 23535
spec 7751 15172 23525
subst 23497 23499 15173 23536 23537
refl 23494
law 23539
subst 23496 23489 15173 23538 23540
+ 1 23491
= 23492 23542
refl 23490
law 23544
subst 23543 1233 51 7736 23545
subst 23493 23494 15174 23541 23546
spec 7748 15173 7754
subst 23488 23490 15174 23547 23548
refl 23439
law 23550
subst 23487 23437 15174 23549 23551
subst 23443 23444 23389 23485 23552
spec 6560 15174 15227
subst 23387 23439 23389 23553 23554
subst 23387 23389 23203 23436 23555
* 246 14217
* 6435 1243
= 23558 6558
refl 23557
law 23560
subst 23559 14217 15174 15243 23561
* 1 1243
= 23207 23563
refl 23205
law 23565
subst 23564 208 246 14611 23566
subst 23381 23557 23382 23562 23567
subst 23381 23382 23203 23556 23568
refl 23206
law 23570
subst 23380 23205 23203 23569 23571
subst 23210 23362 23211 23379 23572
subst 23210 23211 23204 23361 23573
subst 23209 23206 23204 23574 23571
+ 51 15172
* 7717 23576
+ 51 6435
+ 51 23383
* 23578 23579
= 23580 1
+ 1 23388
+ 51 23582
+ 23576 23583
+ 5 23390
+ 51 23585
+ 23579 23586
= 23587 1
+ 15172 23583
+ 51 23589
+ 23383 23586
+ 51 23591
= 23592 246
= 23591 1
+ 13745 23583
+ 1 23595
+ 369 23586
+ 5 23597
= 23598 8
= 23597 1
+ 13745 23582
+ 51 23601
+ 369 23585
+ 51 23603
= 23604 246
= 23603 1
spec 15269 23388 15275
subst 23606 23406 23201 23413 23607
refl 23602
law 23609
subst 23605 23601 23201 23608 23610
spec 23257 23582 23258
subst 23600 23602 23227 23611 23612
refl 23596
law 23614
subst 23599 23595 23227 23613 23615
spec 23415 23583 23416
subst 23594 23596 23228 23616 23617
subst 23594 23228 23203 23229 23618
refl 23590
law 23620
subst 23593 23589 23203 23619 23621
+ 23579 1
+ 51 23414
= 23623 23624
spec 7722 15172 7723
spec 23625 23583 23626
subst 23588 23590 23204 23622 23627
* 51 23576
* 246 23576
+ 23629 23630
* 51 23579
* 6435 23579
+ 23632 23633
= 23634 1
+ 23576 23630
+ 23579 23633
= 23637 23623
= 23633 1
+ 1 23197
+ 23576 23640
+ 5 23212
+ 23579 23642
= 23643 1
+ 15172 23640
+ 51 23645
+ 23383 23642
+ 51 23647
= 23648 246
= 23647 1
+ 13745 23640
+ 1 23651
+ 369 23642
+ 5 23653
= 23654 8
spec 15269 23197 15275
refl 23652
law 23657
subst 23655 23651 23388 23656 23658
spec 23415 23640 23416
subst 23650 23652 23582 23659 23660
refl 23646
law 23662
subst 23649 23645 23582 23661 23663
spec 23625 23640 23626
subst 23644 23646 23583 23664 23665
* 1 23576
+ 23629 23667
* 5 23579
+ 23632 23669
= 23670 1
+ 23576 23667
+ 23579 23669
= 23673 23623
= 23669 1
+ 52 23457
+ 6636 23459
= 23677 1
+ 1 23457
+ 5 23459
= 23680 8
refl 23679
law 23682
subst 23681 23457 23197 23466 23683
+ 1 23459
= 23677 23685
refl 23676
law 23687
subst 23686 52 1 6654 23688
subst 23678 23679 23640 23684 23689
spec 6661 15172 6662
subst 23675 23676 23640 23690 23691
refl 23672
law 23693
subst 23674 23667 23640 23692 23694
+ 1 23669
= 23670 23696
= 23632 1
+ 1233 23498
+ 1233 23500
= 23700 1
+ 51 23498
+ 51 23500
= 23703 246
refl 23702
law 23705
subst 23704 23498 15172 23527 23706
= 23700 23531
refl 23699
law 23709
subst 23708 1233 51 7736 23710
subst 23701 23702 23576 23707 23711
spec 7748 15172 7754
subst 23698 23699 23576 23712 23713
refl 23668
law 23715
subst 23697 23629 23576 23714 23716
subst 23671 23672 23641 23695 23717
spec 6560 23576 15227
subst 23639 23668 23641 23718 23719
subst 23639 23641 23583 23666 23720
refl 23636
law 23722
subst 23638 23630 23583 23721 23723
+ 1 23633
= 23634 23725
refl 23631
law 23727
subst 23726 23629 23576 23714 23728
subst 23635 23636 23584 23724 23729
* 23578 1
+ 55 6558
= 23731 23732
spec 6561 246 6562
spec 23733 23576 23734
subst 23581 23631 23584 23730 23735
subst 23581 23584 23204 23628 23736
* 208 1
s 23738
* 7717 23739
* 23578 23194
= 23741 23731
= 23194 1
+ 15172 51
+ 23383 51
= 23745 1
+ 1 15245
spec 21506 13745 21508
+ 1 15290
+ 5 15292
= 23750 8
refl 23749
law 23752
subst 23751 15290 15245 15291 23753
spec 23415 51 23416
subst 23746 23749 23747 23754 23755
subst 23746 23747 23576 23748 23756
s 15172
= 1 23745
+ 15172 0
s 23760
+ 23383 0
s 23762
= 23763 208
add0 15172
law 23765
refl 23761
law 23767
subst 23764 23760 15172 23766 23768
addS 15172 0
law 23770
subst 23746 23761 23758 23769 23771
refl 23744
law 23773
subst 23759 23744 23758 23772 23774
= 23194 208
= 23193 1
* 246 1
* 6435 5
= 23779 1
+ 55 13745
+ 1988 369
= 23782 15194
refl 23781
law 23784
subst 23783 55 1 6550 23785
spec 6560 1 15227
subst 23780 23781 15172 23786 23787
= 23193 64
refl 23738
law 23790
subst 23789 208 246 14611 23791
subst 23777 23778 15172 23788 23792
refl 23739
law 23794
subst 23776 23738 15172 23793 23795
subst 23743 23758 23744 23775 23796
subst 23743 23744 23576 23757 23797
refl 23740
law 23799
subst 23742 23739 23576 23798 23800
* 1 23194
= 23195 23802
s 208
= 8432 1
+ 246 51
+ 6435 51
= 23807 1
+ 51 5524
+ 51 5542
= 23810 246
refl 23809
law 23812
subst 23811 5524 246 14589 23813
spec 7721 51 15180
subst 23808 23809 7717 23814 23815
s 246
= 1 23807
+ 246 0
s 23819
+ 6435 0
s 23821
= 23822 208
add0 246
law 23824
refl 23820
law 23826
subst 23823 23819 246 23825 23827
addS 246 0
law 23829
subst 23808 23820 23817 23828 23830
refl 23806
law 23832
subst 23818 23806 23817 23831 23833
= 8432 208
refl 23804
law 23836
subst 23835 208 246 14611 23837
subst 23805 23817 23806 23834 23838
subst 23805 23806 7717 23816 23839
* 23804 23739
refl 23841
law 23842
subst 23803 23804 7717 23840 23843
subst 23196 23740 23577 23801 23844
subst 23196 23577 23204 23737 23845
subst 23196 23204 23206 23575 23846
subst 23192 208 5 13268 23847
mp 23186 23187 23848
intro 23849
mp 23183 2691 23850
intro 23851
gen 23852
mp 211 13261 23853
intro 23854
dne 23855
intro 23856
gen 23857
mp 377 23177 23858
intro 23859
spec 213 1 2691
mp 207 23861 5288
intro 23862
gen 23863
mp 368 23860 23864
intro 23865
imp 346 89
all 23867
= 18850 17
imp 23869 89
all 23870
imp 23871 89
imp 23872 89
imp 646 23873
imp 23874 89
imp 23875 89
all 23876
imp 23877 89
* 208 5
spec 330 23879 2691
spec 23878 17 23880
imp 654 89
all 23882
imp 23883 89
spec 23882 1 2691
imp 18857 654
* 411 1
+ 23887 5
= 23888 542
imp 23889 89
all 23890
imp 23891 89
imp 23892 89
imp 1032 23893
imp 23894 89
imp 23895 1041
all 23896
= 339 549
imp 23898 89
all 23899
imp 23900 89
imp 23901 89
imp 337 23902
imp 23903 89
= 549 348
imp 23905 89
all 23906
imp 23907 89
imp 23908 89
imp 337 23909
imp 23910 89
imp 23904 23911
all 23912
all 23913
spec 359 127 2691
spec 23914 17 23915
spec 23897 5 23916
spec 23886 1 23917
mp 346 23918 2691
mp 355 23885 23919
intro 23920
mp 23884 2691 23921
intro 23922
gen 23923
mp 23868 23881 23924
intro 23925
dne 23926
gen 23927
gen 23928
gen 23929
mp 366 23866 23930
intro 23931
mp 345 2691 18980
intro 23933
dne 23934
mp 337 2691 23935
mp 343 2691 2691
intro 23937
intro 23938
mp 345 2691 23939
intro 23940
dne 23941
spec 494 1 2691
= 1 18993
subst 23944 339 142 2691 19001
subst 9567 339 348 19002 23945
mp 349 23943 23946
intro 23947
mp 496 2691 23948
intro 23949
gen 23950
mp 342 23942 23951
intro 23952
dne 23953
mp 352 23936 23954
intro 23955
intro 23956
gen 23957
gen 23958
gen 23959
gen 23960
mp 360 23932 23961
intro 23962
= 319 183
imp 23964 89
all 23965
imp 23966 89
imp 23967 89
imp 317 23968
imp 23969 89
imp 23970 89
all 23971
imp 23972 89
imp 329 23973
all 23974
= 13269 0
imp 23976 89
all 23977
imp 23978 89
imp 23979 89
imp 5293 23980
imp 23981 89
imp 23982 89
all 23983
imp 23984 89
ind 329
+ 58 0
= 23987 0
imp 23988 89
all 23989
imp 23990 89
imp 23991 89
imp 250 23992
imp 23993 89
spec 23983 0 2691
mp 250 2691 22477
* 208 0
+ 23997 0
= 23998 0
spec 23989 0 2691
* 6 0
+ 24001 0
= 24002 1
mul0 208
law 24004
add0 23997
law 24006
subst 24003 23997 0 24005 24007
mp 23999 24000 24008
intro 24009
mp 23991 23996 24010
intro 24011
mp 23994 23995 24012
intro 24013
mp 23985 23986 24014
+ 601 5
= 24016 313
imp 24017 89
all 24018
imp 24019 89
imp 24020 89
imp 9239 24021
imp 24022 89
imp 24023 89
all 24024
imp 24025 89
mp 323 2691 2691
intro 24027
intro 24028
mp 325 2691 24029
intro 24030
dne 24031
+ 6912 5
= 24033 591
imp 24034 89
all 24035
imp 24036 89
imp 24037 89
imp 2597 24038
imp 24039 89
imp 24040 89
all 24041
imp 24042 89
= 6 313
imp 24044 89
= 8178 591
imp 24046 89
all 24047
imp 24048 89
+ 601 183
= 24050 313
imp 24051 89
all 24052
imp 24053 89
imp 24054 89
imp 24049 24055
imp 24056 89
spec 24041 6 2691
imp 6458 89
imp 24059 15097
imp 3664 24060
spec 225 6 2691
spec 24061 313 24062
mp 15789 24063 2691
mp 24045 24064 2691
mp 24049 2691 24065
+ 318 6
= 24067 183
spec 24052 1 2691
+ 598 183
= 24070 1
s 319
s 19023
= 24073 208
refl 24072
law 24075
subst 24074 319 17 2691 24076
addS 318 5
law 24078
subst 24071 24072 183 24077 24079
mp 24068 24069 24080
intro 24081
mp 24054 24066 24082
intro 24083
mp 24057 24058 24084
intro 24085
mp 24043 2691 24086
intro 24087
+ 601 0
= 24089 313
imp 24090 89
all 24091
imp 24092 89
imp 24093 89
imp 7165 24094
imp 24095 89
spec 24041 0 2691
spec 250 127 2691
mp 7165 2691 24098
* 313 208
+ 24100 0
= 24101 183
spec 24091 208 2691
+ 19433 0
= 24104 1
+ 318 313
= 19280 1
+ 64 1
+ 64 183
= 24108 24109
= 1 591
= 1 183
refl 6
law 24113
subst 24112 6 313 2691 24114
refl 313
law 24116
subst 24111 313 6 24115 24117
+ 58 6
refl 24119
law 24120
subst 24110 6 313 24118 24121
subst 24107 24067 183 24080 24122
mulS 313 1
law 24124
add0 24100
law 24126
subst 24105 24100 24106 24125 24127
subst 24105 24106 183 24123 24128
mp 24102 24103 24129
intro 24130
mp 24093 24099 24131
intro 24132
mp 24096 24097 24133
intro 24134
mp 24043 2691 24135
intro 24136
mp 24045 24088 24137
intro 24138
dne 24139
mp 24043 2691 24140
intro 24141
gen 24142
mp 322 24032 24143
intro 24144
dne 24145
intro 24146
mp 325 2691 19172
intro 24148
dne 24149
mp 317 24147 24150
mp 24026 2691 24151
intro 24152
gen 24153
mp 328 2691 24154
intro 24155
dne 24156
intro 24157
gen 24158
mp 23975 24015 24159
gen 24160
mp 331 23963 24161
intro 24162
imp 15102 298
imp 259 24164
all 24165
imp 24166 302
imp 24167 89
imp 24168 89
imp 259 24169
imp 24170 89
imp 24171 89
all 24172
imp 24173 89
imp 310 24174
all 24175
imp 1479 298
imp 259 24177
all 24178
imp 24179 215
imp 24180 89
imp 24181 89
imp 259 24182
imp 24183 89
imp 24184 89
all 24185
imp 24186 89
ind 310
= 59 183
imp 24189 89
all 24190
imp 24191 89
imp 1479 24192
imp 259 24193
all 24194
imp 117 89
imp 24195 24196
imp 24197 89
imp 24198 89
imp 250 24199
imp 24200 89
spec 24185 208 2691
= 246 0
imp 24203 89
all 24204
imp 24205 89
spec 196 0 2691
spec 5596 1 5597
spec 5595 0 24208
mp 259 24209 2691
mp 1479 24210 2691
mp 24206 24207 24211
intro 24212
dne 24213
intro 24214
intro 24215
gen 24216
mp 24195 2691 24217
mp 117 24218 18832
intro 24219
mp 24198 23996 24220
intro 24221
mp 24201 24202 24222
intro 24223
mp 24187 24188 24224
= 8 591
imp 24226 89
all 24227
imp 24228 89
imp 24229 298
imp 259 24230
all 24231
imp 24232 14046
imp 24233 89
imp 24234 89
imp 259 24235
imp 24236 89
imp 24237 89
all 24238
imp 24239 89
* 5 183
= 246 24241
imp 24242 89
all 24243
imp 24244 89
* 17 313
= 59 24246
imp 24247 89
all 24248
imp 24249 89
imp 15102 24250
imp 259 24251
all 24252
= 128 24241
imp 24254 89
all 24255
imp 24256 89
imp 24257 89
imp 24253 24258
imp 24259 89
imp 24260 89
imp 24245 24261
imp 24262 89
spec 24238 15237 2691
spec 265 6 3755
mp 259 24265 2691
spec 250 5 2691
mp 13221 24266 24267
mp 24245 2691 24268
imp 24112 89
spec 9796 183 9798
imp 393 446
imp 259 24272
spec 24273 1 2691
mp 259 24274 2691
spec 281 17 10557
spec 224 183 14320
mp 15102 24277 2691
mp 24270 24278 2691
mp 317 24276 24279
mp 294 24275 24280
mp 298 24271 24281
mp 24250 2691 24282
intro 24283
= 64 24241
spec 24248 5 2691
= 2591 24246
subst 1205 1 183 2691 2936
* 1 313
= 318 24289
spec 66 183 2691
spec 24290 5 24291
subst 24287 183 1 24288 24292
mp 24285 24286 24293
intro 24294
mp 24250 2691 24295
intro 24296
mp 24270 24284 24297
intro 24298
dne 24299
intro 24300
intro 24301
gen 24302
mp 24253 2691 24303
= 8 24241
imp 24305 89
all 24306
imp 24307 89
spec 14391 1 14392
spec 19664 15237 24309
mp 136 24310 2691
spec 289 1 2691
spec 288 6 24312
mp 13221 24313 24267
mp 24308 24311 24314
mp 24257 24304 24315
intro 24316
mp 24260 24269 24317
intro 24318
mp 24263 24264 24319
intro 24320
intro 24321
mp 303 2691 5488
intro 24323
dne 24324
mp 136 24322 24325
intro 24326
mp 301 2691 2691
intro 24328
intro 24329
mp 303 2691 24330
intro 24331
dne 24332
mp 301 24327 24333
intro 24334
mp 304 2691 2691
intro 24336
intro 24337
mp 306 2691 24338
intro 24339
dne 24340
mp 304 24335 24341
intro 24342
mp 306 2691 3580
intro 24344
dne 24345
mp 259 24343 24346
intro 24347
mp 307 24348 2691
mp 24240 2691 24349
intro 24350
gen 24351
mp 309 2691 24352
intro 24353
dne 24354
intro 24355
gen 24356
mp 24176 24225 24357
gen 24358
mp 312 24163 24359
intro 24360
+ 9811 1
= 24362 69
imp 24363 89
all 24364
imp 24365 89
= 25 9811
imp 24367 89
all 24368
imp 24369 89
= 128 20911
imp 24371 89
all 24372
imp 24373 89
+ 20911 1
= 24375 5
imp 24376 89
all 24377
imp 24378 89
imp 24379 136
imp 24374 24380
spec 19665 6636 19666
spec 24381 59 24382
= 5 6636
spec 19524 6636 19525
= 1 9811
refl 6636
law 24387
subst 24386 6636 5 13930 24388
mp 24384 24385 24389
mp 24370 24383 24390
= 24375 163
imp 24392 89
all 24393
imp 24394 89
imp 259 24395
imp 2729 24396
= 162 761
imp 24398 89
all 24399
imp 24400 89
imp 123 24401
imp 2733 24402
all 24403
spec 14040 5 14041
spec 24404 51 24405
spec 24397 1 24406
mp 3656 24407 3691
mp 259 24408 2691
mp 24366 24391 24409
intro 24410
gen 24411
gen 24412
mp 290 24361 24413
intro 24414
+ 5514 1
= 24416 5542
imp 24417 89
all 24418
imp 24419 89
= 6595 18
imp 24421 89
all 24422
imp 24423 89
imp 24424 19662
all 24425
spec 181 5 2691
spec 24426 1 24427
spec 179 51 24428
= 184 5542
imp 24430 89
all 24431
imp 24432 89
= 24416 183
imp 24434 89
all 24435
imp 24436 89
+ 6387 1
= 24438 313
imp 24439 89
all 24440
imp 24441 89
= 24438 5
imp 24443 89
all 24444
imp 24445 89
imp 3664 24446
imp 24442 24447
+ 6389 1
= 24449 17
imp 24450 89
all 24451
imp 24452 89
= 24449 5
imp 24454 89
all 24455
imp 24456 89
imp 123 24457
imp 24453 24458
all 24459
spec 140 5542 2691
spec 24460 6 24461
spec 24448 5524 24462
= 5542 6
imp 6463 24446
spec 125 5542 2691
spec 24465 6 24466
subst 24112 6 6435 6479 24114
subst 6463 6435 6 24468 6461
mp 24464 24467 24469
mp 24437 24463 24470
= 7 5542
imp 24472 89
all 24473
imp 24474 89
spec 13864 5524 13865
mp 188 24476 2691
= 208 5524
spec 14583 5524 14584
subst 14590 5524 246 14589 14602
subst 14582 246 5524 24480 14611
mp 24478 24479 24481
mp 24475 24477 24482
mp 24433 24471 24483
mp 24420 24429 24484
intro 24485
gen 24486
gen 24487
mp 283 24415 24488
intro 24489
= 1620 378
imp 24491 89
all 24492
imp 24493 89
* 127 64
= 24495 69
spec 24492 64 2691
* 142 1069
= 24498 1
* 268 5
* 761 17
= 24501 2591
refl 24500
law 24503
subst 24502 268 17 2691 24504
= 1 24501
spec 10389 5 10390
subst 24506 24500 24495 24507 24504
subst 24499 24500 69 24505 24508
mp 24496 24497 24509
intro 24510
mp 24494 2691 24511
intro 24512
gen 24513
mp 271 2691 24514
intro 24515
dne 24516
intro 24517
gen 24518
gen 24519
gen 24520
mp 280 24490 24521
intro 24522
+ 1233 1
= 24524 69
imp 24525 89
all 24526
imp 24527 89
= 24524 5
imp 24529 89
all 24530
imp 24531 89
imp 24532 259
imp 1237 24533
spec 5596 1233 5597
spec 24534 59 24535
= 51 1233
imp 2961 259
spec 125 51 2691
spec 24538 1233 24539
mp 24537 24540 15345
mp 1237 24536 24541
= 24524 163
imp 24543 89
all 24544
imp 24545 89
imp 259 24546
imp 523 24547
= 19711 761
imp 24549 89
all 24550
imp 24551 89
imp 123 24552
imp 389 24553
all 24554
spec 19726 5 19727
spec 24555 51 24556
spec 24548 1 24557
mp 255 24558 2691
mp 259 24559 2691
mp 24528 24542 24560
intro 24561
intro 24562
gen 24563
gen 24564
mp 267 24523 24565
intro 24566
gen 13229
mp 251 24567 24568
intro 24569
= 236 235
= 235 10237
imp 24572 10596
imp 14011 24573
= 10237 236
imp 24575 767
imp 19662 24576
all 24577
spec 241 5 2691
spec 24578 17 24579
spec 24574 1 24580
mp 405 24581 14050
* 127 6
= 1 24583
refl 235
law 24585
subst 24584 235 236 2691 24586
mp 24571 24582 24587
subst 1399 5 17 24588 3712
mp 37 2691 24589
intro 24590
= 10237 235
imp 24592 6924
imp 147 24593
* 142 208
= 24595 236
imp 24596 11196
imp 12784 24597
all 24598
spec 241 17 2691
spec 24599 5 24600
spec 24594 1 24601
mp 132 24602 2691
mp 237 24603 2691
mp 37 2691 24604
intro 24605
mp 14045 24591 24606
intro 24607
dne 24608
intro 24609
gen 24610
gen 24611
gen 24612
mp 245 24570 24613
intro 24614
= 15237 0
= 142 143
= 1 14918
refl 10930
law 24619
subst 24618 10930 127 10932 24620
subst 24617 0 1 5286 24621
subst 4910 128 17 2691 24622
intro 24623
= 24108 0
= 20749 0
imp 24626 206
spec 233 64 2691
spec 24627 1 24628
+ 1069 5
= 24630 1
= 1 24241
mulS 1 5
law 24633
refl 15237
law 24635
subst 24632 15237 24108 24634 24636
subst 24631 15237 0 2691 24637
mp 24625 24629 24638
mp 206 24624 24639
intro 24640
+ 24583 15237
+ 24583 0
= 24642 24643
+ 1 24241
= 24645 7695
= 24241 0
imp 24646 24647
+ 1 24246
= 24649 13
= 24246 5
imp 24650 24651
all 24652
spec 46 15237 2691
spec 24653 0 24654
spec 24648 24583 24655
* 142 183
+ 24657 24241
= 24658 1
* 128 6
* 6536 183
= 24661 1
* 17 6
* 127 183
= 24664 1
+ 24657 0
= 1 24666
add0 24583
law 24668
refl 24643
law 24670
subst 24667 24643 24583 24669 24671
= 1 24657
refl 24583
law 24674
subst 24673 24583 24663 2691 24675
subst 24665 24583 24643 24672 24676
= 24661 15605
refl 24660
law 24679
subst 24678 128 17 2691 24680
subst 24662 24663 24643 24677 24681
+ 3749 127
+ 64 24683
+ 1 24684
= 1 24661
* 12294 6435
+ 5 142
* 24688 6437
= 24689 1
+ 1 64
+ 24691 24683
+ 22716 1
+ 5 20749
= 24693 24694
spec 22 64 20093
spec 24695 24683 24696
* 1 6435
* 127 6435
+ 24698 24699
* 5 6437
* 142 6437
+ 24701 24702
= 24703 1
+ 24691 24699
+ 22716 24702
= 24706 24693
= 24702 1
+ 127 3749
spec 6393 3749 6394
+ 20911 163
+ 9843 161
= 24712 1
+ 127 163
+ 142 161
= 24715 143
refl 24714
law 24717
subst 24716 163 3749 10283 24718
= 24712 14900
spec 53 127 2691
refl 24711
law 24722
subst 24720 20911 127 24721 24723
subst 24713 24714 24709 24719 24724
* 142 246
+ 9843 1620
= 24726 24727
spec 22783 51 22784
spec 24728 5 24729
subst 24708 24711 24709 24725 24730
subst 24708 24709 24683 24710 24731
refl 24705
law 24733
subst 24707 24699 24683 24732 24734
+ 1 24702
= 24703 24736
= 24701 1
+ 52 64
+ 6636 1069
+ 1 1069
= 24740 24741
refl 24739
law 24743
subst 24742 52 1 6654 24744
spec 6661 5 6662
subst 24738 24739 24691 24745 24746
refl 24700
law 24748
subst 24737 24698 24691 24747 24749
subst 24704 24705 24692 24735 24750
* 24688 1
+ 59 1620
= 24752 24753
spec 79 127 20214
spec 24754 6435 24755
subst 24690 24700 24692 24751 24756
subst 24690 24692 24685 24697 24757
* 12294 6
* 24688 183
= 24760 24752
refl 24759
law 24762
subst 24761 6 6435 6479 24763
spec 6393 1 6394
subst 24678 128 12294 24765 24680
subst 24662 24759 24687 24764 24766
subst 24662 24687 24685 24758 24767
subst 24686 24660 24685 24768 24680
+ 24683 24691
+ 945 142
+ 24771 22716
= 24772 1
+ 64 127
+ 1 24774
+ 3749 24775
+ 1069 142
+ 5 24777
+ 945 24778
= 24779 1
+ 3749 24774
+ 1 24781
+ 945 24777
+ 5 24783
= 24784 8
+ 945 20749
+ 1069 14747
= 24786 24787
spec 22904 64 22905
spec 24788 127 24789
refl 24782
law 24791
subst 24785 24781 24684 24790 24792
spec 22904 1 22905
spec 21974 24774 24794
subst 24780 24782 24685 24793 24795
+ 127 24691
+ 3749 24797
+ 142 22716
+ 945 24799
= 24800 14747
= 24799 1
+ 127 64
+ 1 24803
+ 142 1069
+ 5 24805
= 24806 8
spec 6393 64 6394
refl 24804
law 24809
subst 24807 24803 24774 24808 24810
spec 6577 64 20525
subst 24802 24804 24775 24811 24812
refl 24798
law 24814
subst 24801 24797 24775 24813 24815
+ 24771 1
+ 945 143
= 24817 24818
+ 9952 5
+ 24820 1
= 24821 22900
all 24822
spec 23 3749 2691
spec 24823 127 24824
spec 24819 24691 24825
subst 24773 24798 24776 24816 24826
subst 24773 24776 24685 24796 24827
+ 24683 15237
+ 24771 24241
= 24830 24817
= 24241 1
= 24241 59
subst 24833 6 6435 6479 24636
subst 24832 24698 24691 24747 24834
refl 24829
law 24836
subst 24831 15237 24691 24835 24837
= 24658 24645
= 24657 1
= 24657 1620
subst 24841 6 6435 6479 24675
subst 24840 24699 24683 24732 24842
refl 24642
law 24844
subst 24839 24583 24683 24843 24845
subst 24659 24829 24770 24838 24846
subst 24659 24770 24685 24828 24847
subst 24659 24685 24660 24769 24848
subst 24659 24660 24643 24682 24849
mp 24644 24656 24850
mp 24616 24641 24851
mp 6924 2691 24852
intro 24853
gen 24854
mp 131 2691 24855
intro 24856
dne 24857
intro 24858
intro 24859
gen 24860
gen 24861
gen 24862
mp 242 24615 24863
intro 24864
+ 5 208
= 24866 0
= 208 0
imp 24867 24868
imp 232 24869
all 24870
= 7695 0
imp 24872 11409
ind 232
mp 24873 24874 11425
= 9 0
nz 8
law 24877
s 18
= 24879 1
+ 17 6
= 1 24881
addS 5 1
law 24883
refl 24866
law 24885
subst 24882 24866 9 24884 24886
subst 24880 24866 0 2691 24887
mp 24876 24878 24888
intro 24889
dne 24890
intro 24891
intro 24892
gen 24893
mp 24871 24875 24894
gen 24895
mp 234 24865 24896
intro 24897
spec 3677 1 3678
spec 3875 5 24899
spec 8419 1 8420
mp 123 24901 2691
mp 202 24902 2691
mp 201 24900 24903
mp 219 24904 2691
mp 3651 3652 24905
intro 24906
dne 24907
intro 24908
intro 24909
gen 24910
gen 24911
mp 230 24898 24912
intro 24913
mp 207 23861 2691
spec 1292 1 2691
+ 591 5
= 24917 1
= 1 148
refl 150
law 24920
subst 24919 150 17 2691 24921
subst 1501 17 150 24922 6933
= 24917 143
+ 51 12294
+ 127 208
+ 142 6
= 1 24927
= 24927 1
+ 142 6435
= 24930 1
+ 51 6536
= 24932 246
refl 6573
law 24934
subst 24933 128 12294 24765 24935
spec 6448 1 6454
subst 24931 6573 24925 24936 24937
= 24927 143
refl 24926
law 24940
subst 24939 208 246 14611 24941
subst 24929 6572 24925 24938 24942
subst 24928 24926 24925 24943 24941
+ 6375 1
+ 6570 5
= 24946 1
+ 6570 1
= 24948 6447
spec 7722 127 7723
spec 24949 1 24950
subst 24947 6573 24925 24936 24951
= 24917 13
refl 695
law 24954
subst 24953 313 6375 14930 24955
subst 24918 24945 24925 24952 24956
subst 24918 24925 24926 24944 24957
subst 24924 208 5 13268 24958
subst 24918 150 17 24923 24959
mp 3870 24916 24960
intro 24961
mp 1294 2691 24962
intro 24963
gen 24964
mp 211 24915 24965
intro 24966
dne 24967
mp 3873 2691 24968
intro 24969
= 127 128
= 1 10930
refl 6189
law 24973
subst 24972 6189 17 6191 24974
subst 24971 0 1 5286 24975
subst 5112 25 5 2691 24976
mp 37 2691 24977
intro 24978
dne 24979
mp 3873 2691 24980
intro 24981
mp 207 24970 24982
intro 24983
dne 24984
mp 3873 2691 24985
intro 24986
gen 24987
mp 122 2691 24988
intro 24989
dne 24990
intro 24991
intro 24992
gen 24993
gen 24994
mp 226 24914 24995
intro 24996
= 8 183
imp 24998 89
all 24999
imp 25000 89
imp 1160 25001
all 25002
imp 221 25003
all 25004
imp 112 89
imp 25006 1479
all 25007
ind 221
mp 112 2691 5224
intro 25010
dne 25011
intro 25012
gen 25013
mp 25008 25009 25014
spec 189 17 3948
spec 14047 1 2691
imp 665 17714
spec 190 17 2691
spec 25018 1 25019
mp 136 25020 2691
subst 3674 208 5 13268 25021
mp 3873 2691 25022
intro 25023
mp 302 25017 25024
mp 294 25016 25025
subst 24229 208 5 13268 25026
mp 10484 2691 25027
intro 25028
gen 25029
mp 211 24915 25030
intro 25031
dne 25032
mp 25001 2691 25033
intro 25034
spec 112 6 2691
subst 15102 0 1 5286 25036
mp 25001 2691 25037
intro 25038
mp 207 25035 25039
intro 25040
dne 25041
intro 25042
gen 25043
intro 25044
gen 25045
mp 25005 25015 25046
mp 222 24997 25047
intro 25048
imp 24868 89
= 6 208
imp 25051 89
all 25052
imp 25053 89
imp 25050 25054
imp 213 25055
all 25056
imp 11409 89
= 0 208
imp 25059 89
all 25060
imp 25061 89
imp 25058 25062
ind 213
mp 11409 2691 3830
intro 25065
dne 25066
intro 25067
mp 25063 25064 25068
= 208 208
spec 25052 1 2691
refl 208
law 25072
mp 25070 25071 25073
intro 25074
intro 25075
intro 25076
gen 25077
mp 25057 25069 25078
mp 214 25049 25079
intro 25080
mp 201 24900 2691
spec 125 1 2691
spec 124 5 25083
subst 1399 5 1 2691 3712
mp 1205 25084 25085
mp 219 25082 25086
mp 3651 3652 25087
intro 25088
intro 25089
gen 25090
gen 25091
mp 205 25081 25092
intro 25093
nz 1
law 25095
= 24866 6464
+ 1 6
= 25098 7695
= 6 0
imp 25099 25100
+ 1 183
= 25102 13
= 183 5
imp 25103 25104
all 25105
spec 46 208 2691
spec 25106 0 25107
spec 25101 5 25108
= 24881 1
= 1 6189
refl 6464
law 25112
subst 25111 6464 5 6469 25113
subst 22488 5 6464 25114 2691
+ 17 6435
= 25116 1
spec 6379 1 6385
subst 25117 7720 22485 22495 25118
= 24881 25
subst 25120 208 246 14611 24886
subst 25110 21505 22485 25119 25121
subst 25110 22485 7 22503 25122
subst 25110 7 6464 25115 25123
mp 25097 25109 25124
mp 24868 25096 25125
mp 89 2691 25126
intro 25127
gen 25128
mp 194 2691 25129
intro 25130
dne 25131
intro 25132
gen 25133
mp 197 25094 25134
intro 25135
spec 13860 1 2691
+ 313 5
= 25138 208
= 1 150
refl 25
law 25141
subst 25140 25 5 2691 25142
subst 1399 5 25 25143 3712
= 25138 1
+ 51 42
s 25
= 1 6364
= 6364 1
+ 42 51
= 6371 1
+ 1 6437
spec 21506 17 21508
+ 1 5514
= 6388 8
refl 25154
law 25156
subst 25155 5514 6437 22848 25157
+ 6367 1
= 25159 6381
spec 22 17 20093
spec 25160 51 25161
subst 25151 25154 25152 25158 25162
subst 25151 25152 25146 25153 25163
s 42
= 1 6371
+ 42 0
s 25167
= 6412 208
add0 42
law 25170
refl 25168
law 25172
subst 25169 25167 42 25171 25173
addS 42 0
law 25175
subst 25151 25168 25165 25174 25176
refl 25150
law 25178
subst 25166 25150 25165 25177 25179
= 6364 208
refl 25147
law 25182
subst 25181 25 42 12297 25183
subst 25149 25165 25150 25180 25184
subst 25149 25150 25146 25164 25185
subst 25148 25147 25146 25186 25183
+ 6375 5
= 25188 1
= 6440 246
refl 6378
law 25191
subst 25190 25 42 12297 25192
= 24945 6573
spec 7722 17 7723
spec 25194 1 25195
subst 25189 6378 25146 25193 25196
= 25138 13
refl 184
law 25199
subst 25198 183 6437 22861 25200
subst 25145 15560 25146 25197 25201
subst 25145 25146 25147 25187 25202
subst 25139 25 5 25144 25203
mp 185 25137 25204
intro 25205
mp 13862 2691 25206
intro 25207
gen 25208
mp 122 2691 25209
intro 25210
dne 25211
intro 25212
gen 25213
gen 25214
mp 191 25136 25215
intro 25216
spec 145 1 2691
+ 128 5
= 25219 18
= 6595 128
= 6536 127
imp 25221 25222
= 17933 8
= 17932 5
imp 25224 25225
all 25226
spec 40 128 2691
spec 25227 17 25228
spec 25223 5 25229
+ 6536 17
= 25231 1
+ 1 6367
+ 148 5
= 1 25234
= 25234 1
+ 6372 5
= 25237 1
+ 5 12294
spec 32 127 20382
+ 17 6536
= 25241 25
refl 6381
law 25243
subst 25242 128 12294 24765 25244
spec 6401 1 6405
subst 25238 6381 25239 25245 25246
subst 25238 25239 25233 25240 25247
= 25234 13
refl 174
law 25250
subst 25249 150 6367 6428 25251
subst 25236 25159 25233 25248 25252
subst 25235 174 25233 25253 25251
+ 12294 5
+ 24688 17
= 25256 1
+ 1 150
+ 5 148
= 25259 8
refl 25258
law 25261
subst 25260 150 6367 6428 25262
+ 24688 1
= 25264 6576
spec 22 127 20093
spec 25265 5 25266
subst 25257 25258 25233 25263 25267
= 25231 42
refl 25219
law 25270
subst 25269 128 12294 24765 25271
subst 25232 25255 25233 25268 25272
subst 25232 25233 174 25254 25273
subst 25232 174 18 2691 25274
mp 25220 25230 25275
mp 129 25218 25276
intro 25277
mp 147 2691 25278
intro 25279
gen 25280
mp 177 2691 25281
intro 25282
dne 25283
intro 25284
gen 25285
gen 25286
gen 25287
mp 182 25217 25288
intro 25289
= 14829 161
imp 25291 89
all 25292
imp 25293 89
= 14841 10241
imp 25295 89
all 25296
imp 25297 89
+ 3749 1620
+ 10241 25299
= 25300 161
spec 25296 25299 2691
+ 945 64
+ 14696 25303
= 25304 2532
= 1 19946
refl 505
law 25307
subst 25306 505 142 2691 25308
subst 4301 142 505 25309 17853
* 19946 5
+ 945 25311
+ 14696 25312
* 19946 1
= 25313 25314
= 1 6536
refl 128
law 25317
subst 25316 128 17 2691 25318
subst 1501 17 128 25319 6933
= 25313 1
+ 3749 9952
+ 4216 25322
+ 64 25323
* 505 128
* 19946 6536
= 1 25326
= 25326 1
+ 5 394
* 25329 12294
+ 17 542
* 25331 24688
= 25332 1
+ 64 3749
+ 4216 9952
+ 25334 25335
+ 1069 945
+ 2439 9962
+ 25337 25338
= 25339 1
+ 3749 25335
+ 64 25341
+ 945 25338
+ 1069 25343
= 25344 20749
+ 945 20025
+ 2439 14747
= 25346 25347
spec 22904 4216 22905
spec 25348 9952 25349
refl 25342
law 25351
subst 25345 25341 25323 25350 25352
+ 25337 1
= 25354 24787
spec 20858 3749 20859
spec 25355 25335 25356
subst 25340 25342 25324 25353 25357
* 5 12294
* 394 12294
+ 25359 25360
* 17 24688
* 542 24688
+ 25362 25363
= 25364 1
+ 25334 25360
+ 25337 25363
= 25367 25354
= 25363 1
+ 1588 10241
+ 10110 14696
= 25371 1
+ 4216 10241
+ 2439 14696
= 25374 20025
spec 20586 127 20587
refl 25373
law 25377
subst 25375 10241 9952 25376 25378
+ 1 14696
= 25371 25380
refl 25370
law 25382
subst 25381 1588 4216 20588 25383
subst 25372 25373 25335 25379 25384
* 542 8
+ 10110 4343
= 25386 25387
spec 13055 1 13056
spec 25388 127 25389
subst 25369 25370 25335 25385 25390
refl 25366
law 25392
subst 25368 25360 25335 25391 25393
+ 1 25363
= 25364 25395
= 25362 1
+ 59 3749
+ 69 945
= 25399 14748
refl 25398
law 25401
subst 25400 59 64 9717 25402
spec 20158 1 20159
spec 72 127 25404
subst 25397 25398 25334 25403 25405
refl 25361
law 25407
subst 25396 25359 25334 25406 25408
subst 25365 25366 25336 25394 25409
* 25331 1
+ 70 4343
= 25411 25412
* 150 1
+ 268 59
= 25414 25415
all 25416
spec 80 5 2691
spec 25417 394 25418
spec 25413 12294 25419
subst 25333 25361 25336 25410 25420
subst 25333 25336 25324 25358 25421
* 25329 128
* 25331 6536
= 25424 25411
refl 25423
law 25426
subst 25425 128 12294 24765 25427
* 1 6536
= 25326 25429
spec 12366 5 12367
refl 25325
law 25432
subst 25430 505 25329 25431 25433
subst 25328 25423 25330 25428 25434
subst 25328 25330 25324 25422 25435
subst 25327 25325 25324 25436 25433
+ 4216 3749
+ 64 25438
+ 9952 25439
+ 2439 945
+ 1069 25441
+ 9962 25442
= 25443 1
+ 9952 25438
+ 64 25445
+ 9962 25441
+ 1069 25447
= 25448 20749
= 25447 1
+ 9952 3749
+ 4216 25451
+ 9962 945
+ 2439 25453
= 25454 20025
+ 9962 1
+ 1 9962
= 25456 25457
spec 15 9952 2691
spec 25458 3749 25459
refl 25452
law 25461
subst 25455 25451 25322 25460 25462
+ 9962 20025
+ 2439 25456
= 25464 25465
+ 10059 8
+ 10059 1
+ 5 25468
= 25467 25469
all 25470
spec 34 9952 2691
spec 25471 4216 25472
spec 25466 3749 25473
subst 25450 25452 25323 25463 25474
refl 25446
law 25476
subst 25449 25445 25323 25475 25477
+ 9962 20749
+ 1069 25456
= 25479 25480
spec 25471 64 25472
spec 25481 25438 25482
subst 25444 25446 25324 25478 25483
* 505 1
+ 3749 25485
+ 9952 25486
+ 9962 25312
= 25488 25456
= 25312 1
+ 64 4216
+ 3749 25491
+ 1069 2439
+ 945 25493
= 25494 1
+ 3749 4216
+ 64 25496
+ 945 2439
+ 1069 25498
= 25499 20749
spec 14749 4216 14750
refl 25497
law 25502
subst 25500 25496 25438 25501 25503
spec 24788 4216 24789
subst 25495 25497 25439 25504 25505
= 25312 14747
= 25311 1
* 25329 1
* 25331 5
= 25510 1
+ 59 1588
+ 69 10110
= 25513 1
+ 64 1588
+ 1069 10110
= 25516 20749
refl 25515
law 25518
subst 25517 1588 4216 20588 25519
= 25513 13024
refl 25512
law 25522
subst 25521 59 64 9717 25523
subst 25514 25515 25491 25520 25524
spec 25413 1 25419
subst 25511 25512 25491 25525 25526
= 25311 64
refl 25485
law 25529
subst 25528 505 25329 25431 25530
subst 25508 25509 25491 25527 25531
refl 25486
law 25533
subst 25507 25485 25491 25532 25534
subst 25490 25492 25439 25506 25535
refl 25487
law 25537
subst 25489 25486 25439 25536 25538
+ 1 25312
= 25313 25540
+ 10241 25486
refl 25542
law 25543
subst 25541 10241 9952 25376 25544
subst 25321 25487 25440 25539 25545
subst 25321 25440 25324 25484 25546
subst 25321 25324 25325 25437 25547
subst 25315 128 17 25320 25548
subst 25305 505 142 25310 25549
mp 25301 25302 25550
intro 25551
mp 25298 2691 25552
intro 25553
gen 25554
mp 131 2691 25555
intro 25556
dne 25557
mp 25294 2691 25558
intro 25559
gen 25560
mp 146 2691 25561
intro 25562
dne 25563
intro 25564
intro 25565
gen 25566
gen 25567
gen 25568
gen 25569
mp 173 25290 25570
intro 25571
+ 6350 1
= 25573 148
imp 25574 89
all 25575
imp 25576 89
+ 2300 1
= 25578 6350
imp 25579 89
all 25580
imp 25581 89
+ 6350 8
= 25583 148
spec 25580 8 2691
+ 2300 18
= 25586 12294
+ 19946 1
= 25586 25588
= 25586 1
+ 5 6498
+ 1 25591
+ 505 128
+ 19946 6536
= 1 25594
= 25594 1
+ 25329 12294
+ 25331 24688
= 25598 1
+ 1 6498
+ 5 25600
spec 32 6498 20382
+ 394 12294
+ 5 25603
+ 542 24688
+ 17 25605
= 25606 25
= 25605 1
+ 1 6350
+ 5 2300
= 25610 8
spec 12366 127 12367
refl 25609
law 25613
subst 25611 6350 6498 25612 25614
+ 549 8
+ 5 4819
= 25616 25617
all 25618
spec 34 394 2691
spec 25619 1 25620
spec 12251 127 25621
subst 25608 25609 25600 25615 25622
refl 25604
law 25624
subst 25607 25603 25600 25623 25625
+ 25331 1
+ 17 3532
= 25627 25628
spec 6403 394 6404
spec 25629 12294 25630
subst 25599 25604 25601 25626 25631
subst 25599 25601 25592 25602 25632
+ 25329 128
+ 25331 6536
= 25635 25627
refl 25634
law 25637
subst 25636 128 12294 24765 25638
+ 1 6536
= 25594 25640
refl 25593
law 25642
subst 25641 505 25329 25431 25643
subst 25596 25634 25597 25639 25644
subst 25596 25597 25592 25633 25645
subst 25595 25593 25592 25646 25643
+ 6498 13
+ 142 542
+ 25649 12704
= 25650 1
+ 1 25329
+ 127 25652
+ 5 25331
+ 142 25654
= 25655 1
+ 127 25329
+ 1 25657
+ 142 25331
+ 5 25659
= 25660 8
+ 142 25
= 25662 6400
spec 6452 5 6453
spec 25663 394 25664
refl 25658
law 25666
subst 25661 25657 25591 25665 25667
spec 6577 25329 20525
subst 25656 25658 25592 25668 25669
+ 394 13
+ 127 25671
+ 542 12704
+ 142 25673
= 25674 143
= 25673 1
+ 1 505
+ 5 19946
= 25678 8
refl 25677
law 25680
subst 25679 505 25329 25431 25681
spec 12251 5 25621
subst 25676 25677 25652 25682 25683
refl 25672
law 25685
subst 25675 25671 25652 25684 25686
+ 25649 1
+ 142 3532
= 25688 25689
= 12776 6449
all 25691
spec 23 127 2691
spec 25692 394 25693
spec 25690 13 25694
subst 25651 25672 25653 25687 25695
subst 25651 25653 25592 25670 25696
+ 6498 8
+ 25649 18
= 25699 25688
refl 25698
law 25701
subst 25700 8 13 12726 25702
+ 1 18
= 25586 25704
refl 25583
law 25706
subst 25705 6350 6498 25612 25707
subst 25590 25698 25648 25703 25708
subst 25590 25648 25592 25697 25709
subst 25590 25592 25593 25647 25710
subst 25589 128 17 25320 25711
subst 25587 505 142 25310 25712
mp 25584 25585 25713
intro 25714
mp 25582 2691 25715
intro 25716
gen 25717
mp 131 2691 25718
intro 25719
dne 25720
mp 25577 2691 25721
intro 25722
gen 25723
mp 146 2691 25724
intro 25725
dne 25726
intro 25727
intro 25728
gen 25729
gen 25730
gen 25731
gen 25732
mp 160 25572 25733
intro 25734
= 6575 17
spec 14030 8 2691
+ 394 18
= 25738 1
= 25738 13
= 1 17932
subst 25741 6536 127 2691 18054
subst 4290 127 6536 25742 17176
+ 1 24688
+ 17932 5
= 1 25745
= 25745 1
+ 18216 5
= 25748 1
+ 5 6392
spec 32 142 20382
+ 17 505
= 25752 25
spec 6586 1 6587
refl 6576
law 25755
subst 25753 143 6392 25754 25756
+ 18216 1
+ 17 3494
= 25758 25759
spec 6403 142 6404
spec 25760 1 25761
subst 25749 6576 25750 25757 25762
subst 25749 25750 25744 25751 25763
= 25745 13
spec 6586 5 6587
refl 6595
law 25767
subst 25765 6536 24688 25766 25768
subst 25747 25264 25744 25764 25769
subst 25746 6595 25744 25770 25768
+ 142 13
+ 394 12704
= 25773 1
+ 5 17932
= 25775 8
refl 25640
law 25777
subst 25776 6536 24688 25766 25778
spec 12252 1 12253
spec 6451 5 25780
subst 25774 25640 25744 25779 25781
= 25738 3494
refl 6575
law 25784
subst 25783 8 13 12726 25785
subst 25739 25772 25744 25782 25786
subst 25739 25744 6595 25771 25787
subst 25740 6536 127 25743 25788
subst 25739 128 17 25320 25789
mp 25736 25737 25790
intro 25791
mp 14032 2691 25792
intro 25793
gen 25794
mp 131 2691 25795
intro 25796
dne 25797
mp 19662 2691 25798
intro 25799
gen 25800
mp 131 2691 25801
intro 25802
dne 25803
intro 25804
intro 25805
gen 25806
gen 25807
gen 25808
mp 141 25735 25809
intro 25810
= 6464 1
spec 121 0 2691
= 6189 1
subst 25814 5 1 2691 6469
mp 25812 25813 25815
intro 25816
intro 25817
gen 25818
gen 25819
mp 126 25811 25820
intro 25821
= 5524 208
spec 115 51 2691
= 1 6
subst 25825 208 246 14611 25073
subst 5543 246 208 25826 14589
mp 25823 25824 25827
intro 25828
gen 25829
mp 118 25822 25830
intro 25831
spec 110 1 2691
mp 3 25833 11128
intro 25834
gen 25835
mp 113 25832 25836
intro 25837
= 7695 1
spec 105 0 2691
mp 25839 25840 14594
intro 25841
gen 25842
mp 108 25838 25843
intro 25844
* 1 0
= 25846 0
spec 100 0 2691
mul0 1
law 25849
mp 25847 25848 25850
intro 25851
gen 25852
mp 103 25845 25853
intro 25854
spec 95 1 2691
mp 56 25856 6550
intro 25857
gen 25858
mp 98 25855 25859
intro 25860
spec 90 51 2691
mp 53 25862 6654
intro 25863
gen 25864
mp 93 25861 25865
intro 25866
* 69 208
* 17 236
= 25868 25869
imp 84 25870
all 25871
* 59 0
* 5 25846
= 25873 25874
ind 84
* 69 0
= 25877 1
= 10919 70
= 1 11411
refl 25846
law 25881
subst 25880 25846 0 25850 25882
refl 11411
law 25884
subst 25879 0 25846 25883 25885
= 1 10919
mul0 5
law 25888
subst 25887 11411 0 25889 25885
subst 2948 11411 25874 25886 25890
mul0 59
law 25892
subst 25878 0 25874 25891 25893
mp 25875 25876 25894
* 378 6
= 25896 1
+ 82 69
* 378 5
+ 25899 378
= 25900 1
+ 83 69
+ 23119 378
= 25903 1
+ 59 5
* 17 25905
+ 69 17
* 127 25907
= 25908 268
= 1 24663
mulS 5 1
law 25911
refl 236
law 25913
subst 25910 236 25905 25912 25914
refl 25906
law 25916
subst 25909 25905 236 25915 25917
= 1 25908
* 127 818
+ 23119 268
= 25920 25921
spec 20923 59 20924
spec 25922 5 25923
subst 25919 25906 25902 25924 25917
subst 25904 25906 25869 25918 25925
= 25900 22301
refl 25898
law 25928
subst 25927 82 83 2691 25929
subst 25901 25902 25869 25926 25930
mulS 69 1
law 25932
subst 25897 25898 25869 25931 25933
intro 25934
gen 25935
mp 25872 25895 25936
gen 25937
gen 25938
mp 87 25867 25939
intro 25940
* 12736 5
= 25942 1
* 1 18
* 5 12736
= 25945 1
+ 2591 64
+ 3749 1069
= 25948 1
+ 70 64
+ 163 1069
= 25951 800
spec 66 1 2691
spec 65 5 25953
refl 25950
law 25955
subst 25952 64 59 25954 25956
= 25948 24741
spec 65 17 25953
refl 25947
law 25960
subst 25958 2591 70 25959 25961
subst 25949 25950 77 25957 25962
spec 6645 5 6647
subst 25946 25947 77 25963 25964
* 12736 1
* 1 12736
= 25966 25967
spec 66 18 2691
spec 25968 1 25969
subst 25943 25944 77 25965 25970
gen 25971
gen 25972
gen 25973
mp 81 25941 25974
intro 25975
* 17 24866
+ 69 235
= 25977 25978
imp 72 25979
all 25980
* 5 7695
+ 59 11411
= 25982 25983
ind 72
* 17 6464
= 25986 1
+ 59 0
+ 69 0
= 25989 818
refl 25988
law 25991
subst 25990 0 11411 25890 25992
= 1 25989
add0 59
law 25995
subst 25994 25988 59 25996 25992
subst 3169 25988 25983 25993 25997
= 25986 70
refl 25982
law 26000
subst 25999 7695 1 14594 26001
subst 25987 59 25983 25998 26002
mp 25984 25985 26003
* 127 24881
= 26005 1
* 17 9
* 127 24879
= 26008 1
+ 68 17
* 127 18
+ 26011 127
= 26012 1
+ 71 17
+ 378 163
+ 26015 127
= 26016 1
+ 70 17
+ 69 26018
+ 163 127
+ 378 26020
= 26021 787
mulS 17 1
law 26023
subst 24584 235 26018 26024 24586
refl 26019
law 26026
subst 26022 26018 235 26025 26027
+ 26015 1
+ 378 800
= 26029 26030
+ 11181 1
+ 751 8
= 26032 26033
all 26034
spec 23 69 2691
spec 26035 70 26036
spec 26031 17 26037
subst 26017 26019 25978 26028 26038
= 26012 12294
refl 26010
law 26041
subst 26040 68 71 2691 26042
subst 26013 26014 25978 26039 26043
mulS 17 8
law 26045
subst 26009 26010 25978 26044 26046
= 26005 268
refl 25977
law 26049
subst 26048 24866 9 24884 26050
subst 26006 26007 25978 26047 26051
intro 26052
gen 26053
mp 25981 26004 26054
gen 26055
gen 26056
mp 75 25976 26057
intro 26058
= 236 23879
imp 65 26060
all 26061
= 25846 48
ind 65
= 11411 1
subst 26065 0 48 17560 25850
mp 26063 26064 26066
= 24663 1
= 25907 1
+ 64 5
= 1 8429
spec 62 1 2691
spec 61 5 26072
refl 23879
law 26074
subst 26071 23879 26070 26073 26075
= 25907 42
refl 25905
law 26078
subst 26077 59 64 2691 26079
subst 26069 26070 23879 26076 26080
subst 26068 25905 23879 26081 25912
intro 26082
gen 26083
mp 26062 26067 26084
gen 26085
mp 67 26059 26086
intro 26087
* 6 208
+ 236 208
= 26089 26090
imp 61 26091
all 26092
+ 25846 0
= 23997 26094
ind 61
= 24001 1
+ 11411 0
= 1 26098
add0 25846
law 26100
refl 26094
law 26102
subst 26099 26094 25846 26101 26103
subst 2948 25846 26094 26104 25883
subst 26097 0 26094 26105 24005
mp 26095 26096 26106
* 183 6
= 26108 1
+ 2007 183
= 26110 1
+ 60 6
+ 69 5
+ 26113 183
= 26114 1
+ 60 5
s 26116
+ 26113 17
s 26118
= 26119 1
+ 25905 1
s 26121
+ 25907 5
s 26123
= 26124 1
+ 25905 208
+ 25907 6
= 26127 25098
refl 26126
law 26129
subst 26128 25905 236 25915 26130
= 1 26127
addS 25905 1
law 26133
subst 26132 26126 26122 26134 26130
subst 26125 26126 26090 26131 26135
= 26119 208
+ 26113 1
+ 818 5
= 26138 26139
+ 475 1
+ 787 5
= 26141 26142
all 26143
spec 29 59 2691
spec 26144 1 26145
spec 26140 5 26146
refl 26117
law 26148
subst 26137 26116 26121 26147 26149
subst 26120 26122 26090 26136 26150
addS 60 5
law 26152
subst 26115 26117 26090 26151 26153
= 26110 25102
subst 26155 58 60 2691 24121
subst 26111 26112 26090 26154 26156
mulS 6 1
law 26158
subst 26109 24119 26090 26157 26159
intro 26160
gen 26161
mp 26093 26107 26162
gen 26163
mp 63 26088 26164
intro 26165
* 51 208
= 26167 208
imp 56 26168
all 26169
* 51 0
= 26171 0
ind 56
mul0 51
law 26174
mp 26172 26173 26175
* 51 6
= 26177 1
+ 55 51
+ 1988 51
= 26180 1
+ 55 0
s 26182
+ 1988 0
s 26184
= 26185 1
subst 14604 55 1 2691 14606
= 26185 208
add0 55
law 26189
refl 26183
law 26191
subst 26188 26182 55 26190 26192
subst 26186 14578 208 26187 26193
addS 55 0
law 26195
subst 26181 26183 208 26194 26196
mulS 51 1
law 26198
subst 26178 26179 208 26197 26199
intro 26200
gen 26201
mp 26170 26176 26202
mp 57 26166 26203
intro 26204
= 6636 1
+ 25846 1
+ 11411 5
= 26208 1
= 26208 13
refl 26207
law 26211
subst 26210 25846 0 25850 26212
subst 26209 2 1 11128 26213
mulS 1 0
law 26215
subst 26206 26207 1 26214 26216
gen 26217
mp 54 26205 26218
intro 26219
* 0 208
= 26221 0
imp 49 26222
all 26223
= 1227 0
ind 49
mp 26225 26226 15331
* 0 6
= 26228 1
+ 48 0
+ 11131 0
= 26231 1
add0 48
law 26233
subst 26232 48 0 2691 26234
mulS 0 1
law 26236
subst 26229 26230 0 26235 26237
intro 26238
gen 26239
mp 26224 26227 26240
mp 50 26220 26241
intro 26242
= 128 25
imp 26244 6924
= 143 8
imp 26246 11196
all 26247
spec 40 17 2691
spec 26248 5 26249
spec 26245 1 26250
= 150 1
= 6367 1
spec 14 5 14588
subst 26253 13 8 26254 2691
subst 26252 42 8 26255 12297
mp 36 26251 26256
intro 26257
gen 26258
gen 26259
gen 26260
mp 47 26243 26261
intro 26262
+ 17 208
= 26264 24866
imp 26265 37
imp 38 26266
all 26267
= 6464 7695
imp 26269 119
ind 38
subst 25814 7695 1 14594 2691
subst 768 6464 1 26272 25114
intro 26273
mp 26270 26271 26274
= 25147 9
inj 25 8
law 26277
= 6363 1
subst 26279 24866 9 24884 2691
= 1 6363
addS 17 1
law 26282
refl 26264
law 26284
subst 26281 26264 25147 26283 26285
subst 25149 26264 9 26280 26286
mp 26276 26278 26287
mp 36 2691 26288
intro 26289
intro 26290
gen 26291
mp 26268 26275 26292
gen 26293
gen 26294
mp 41 26263 26295
intro 26296
+ 127 18
= 26298 1
+ 12736 5
= 26300 1
+ 12704 1
+ 12830 1
= 26303 20776
spec 6403 17 6404
spec 26304 1 26305
= 26300 13
spec 12295 5 12296
refl 19
law 26309
subst 26307 18 12704 26308 26310
subst 26301 26302 31 26306 26311
= 1 26300
+ 12736 1
= 26314 20775
spec 6597 5 6598
spec 26315 1 26316
subst 26313 19 20 26317 26310
subst 26299 19 31 26312 26318
gen 26319
gen 26320
gen 26321
mp 35 26297 26322
intro 26323
+ 17 13
+ 150 17
= 1 26326
spec 6597 1 6598
spec 6402 5 26328
refl 26
law 26330
subst 26327 26 26325 26329 26331
= 26298 128
refl 20
law 26334
subst 26333 8 13 12726 26335
subst 26299 26325 26 26332 26336
subst 26301 20 26 26337 26317
gen 26338
gen 26339
gen 26340
mp 30 26324 26341
intro 26342
+ 18 208
+ 17 24866
= 26344 26345
imp 21 26346
all 26347
+ 8 0
+ 5 7695
= 26349 26350
ind 21
+ 18 0
= 26353 1
= 18 25
= 1 6464
refl 7695
law 26357
subst 26356 7695 1 14594 26358
refl 8
law 26360
subst 26355 1 7695 26359 26361
add0 8
law 26363
subst 26354 8 26350 26362 26364
mp 26351 26352 26365
+ 12736 6
= 26367 1
s 19
s 26300
= 26370 1
s 20
s 26298
= 26373 1
+ 17 9
+ 127 24879
= 26376 128
refl 26375
law 26378
subst 26377 9 24866 24887 26379
= 1 26376
addS 17 8
law 26382
subst 26381 26375 26372 26383 26379
subst 26374 26375 26345 26380 26384
= 26370 208
refl 26369
law 26387
subst 26386 19 20 2691 26388
subst 26371 26372 26345 26385 26389
addS 18 1
law 26391
subst 26368 26369 26345 26390 26392
intro 26393
gen 26394
mp 26348 26366 26395
gen 26396
gen 26397
mp 24 26343 26398
intro 26399
= 24866 22480
imp 14 26401
all 26402
= 7695 2
ind 14
= 1 12766
refl 2
law 26407
subst 26406 2 1 11128 26408
subst 25812 1 2 26409 14594
mp 26404 26405 26410
s 13
= 1 22483
spec 11 1 2691
spec 10 5 26414
subst 26413 22480 26412 26415 22508
= 24879 208
refl 9
law 26418
subst 26417 8 13 2691 26419
subst 24880 26412 22480 26416 26420
subst 25110 9 22480 26421 24884
intro 26422
gen 26423
mp 26403 26411 26424
gen 26425
mp 16 26400 26426
intro 26427
+ 6 208
s 24866
= 26429 26430
imp 10 26431
all 26432
+ 208 0
= 26434 14591
ind 10
+ 6 0
= 26437 1
subst 25051 1 7695 26359 25073
add0 208
law 26440
subst 26438 208 14591 26439 26441
mp 26435 26436 26442
+ 183 6
= 26444 1
s 7
s 22486
= 26447 1
s 9
s 24879
= 26450 208
refl 26449
law 26452
subst 26451 9 24866 24887 26453
= 26447 208
refl 26446
law 26456
subst 26455 7 9 2691 26457
subst 26448 26449 26430 26454 26458
addS 6 1
law 26460
subst 26445 26446 26430 26459 26461
intro 26462
gen 26463
mp 26433 26443 26464
gen 26465
mp 12 26428 26466
intro 26467
+ 0 208
= 26469 208
imp 3 26470
all 26471
= 15326 0
ind 3
mp 26473 26474 15328
+ 0 6
= 26476 1
s 2
s 12766
= 26479 208
refl 26478
law 26481
subst 26480 2 1 2691 26482
addS 0 1
law 26484
subst 26477 26478 208 26483 26485
intro 26486
gen 26487
mp 26472 26475 26488
mp 4 26468 26489"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n5 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8)))) → False)) → False))))) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((((n1 = 0) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False)))) → False)) → False) → ((((n1 = 0) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False))))) → False)) → False)) → ((((((n1 = 0) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False))))) → False)) → False) → ((((n1 = 0) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False)))) → False)) → False)) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((((n1 = 0) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False)))) → False)) → False) → (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False))))) → (((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False)))) → ((((n1 = 0) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False)))) → False)) → False)) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((n1 = 0) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False)))) → False)) → False) → ((n1 = 0) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((((n2 = 0) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False)))) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False)))) → False)) → False) → (((((n2 = 0) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False)))) → False)) → False) → (((((n1 * n2) = 0) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = (n1 * n2)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False)))) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((((n1 = 0) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False)))) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (((((n2 = 0) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False)))) → False)) → False) → ((((n2 = 0) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False)))) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((((n1 = 0) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False)))) → False)) → False) → False) → (((n1 = 0) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 = 0) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n1 = 0) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4)))) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False)))) → False)) → False) → (((((n3 * n1) = 0) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4)))) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = (n3 * n1)) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ n0)) → False)) → False)))) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((((n1 = 0) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False)))) → False)) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n8 * n9))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n8) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n5) → False)) → False) → False)) → False))))) → ((((n6 = 0) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n7) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n7)))) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n5) → False)) → False)))) → False)) → False)))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∃ n7 : Nat, ((n5 * n7) = n6)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((n1 = 0) → False) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))) → (((n1 = 0) → False) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n1)) → (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))))) ∧ ((((n1 = 0) → False) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n1)) → (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0))))))) → (((n1 = 0) → False) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((n1 = 0) → False) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))) → (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))) ∧ ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0))))) → (((n1 = 0) → False) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((n1 = 0) → False) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))) → ((n1 = 0) → False)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → False) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = 0) → False) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n0))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → False) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)))))) → ((((n2 = 0) → False) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)))))) → ((((n1 * n2) = 0) → False) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, ((n3 * n4) = (n1 * n2))) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n0))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (((n1 = 0) → False) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 + n3) = n1)) → ((((n2 = 0) → False) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)))))) → (((n2 = 0) → False) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n1))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((n1 = 0) → False) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))) → False) → (((n1 = 0) → False) → (∃ n2 : Nat, ((n0 + n2) = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 = 0) → False) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → ((((n1 = 0) → False) ∧ (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n4)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4))))) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)))))) → ((((n3 * n1) = 0) → False) ∧ (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n4)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4))))) → ((∃ n5 : Nat, ((n4 * n5) = (n3 * n1))) → (∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ n0)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → ((((n1 = 0) → False) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n8 * n9))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n8)) ∧ (∃ n9 : Nat, (((Nat.succ n8) + n9) = n5))))))) → (((n6 = 0) → False) ∧ (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n7)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n7)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n7))))) → ((∃ n8 : Nat, ((n7 * n8) = n6)) → (∃ n8 : Nat, (((Nat.succ n7) + n8) = n5)))))))))))))))))))))))))))) :=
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
