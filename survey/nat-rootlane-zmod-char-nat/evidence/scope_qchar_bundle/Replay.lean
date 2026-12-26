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
  peanis_table% "v n1
s 0
v n0
+ 1 2
z
s 4
s 5
s 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
= 2 4
imp 14 10
= 2 5
imp 16 10
= 2 6
imp 18 10
= 2 7
imp 19 20
imp 17 21
imp 15 22
imp 13 23
all 24
s 8
s 26
s 27
s 28
= 3 29
imp 30 10
all 31
imp 32 10
imp 20 10
= 2 8
imp 35 10
= 2 26
imp 37 10
= 2 27
imp 39 10
= 2 28
imp 40 41
imp 38 42
imp 36 43
imp 34 44
imp 19 45
imp 17 46
imp 15 47
imp 33 48
all 49
v n3
s 51
+ 52 2
v n4
= 53 54
imp 55 10
all 56
imp 57 10
v n2
s 59
+ 60 2
= 61 54
imp 62 10
all 63
imp 64 10
* 51 2
+ 66 0
= 67 59
= 0 59
imp 68 69
imp 65 70
imp 58 71
all 72
all 73
all 74
all 75
v n7
* 6 54
= 77 78
v n8
v n6
* 77 81
v n5
+ 82 83
= 80 84
* 6 51
+ 86 59
= 80 87
* 6 0
+ 89 2
= 83 90
= 53 6
imp 92 10
all 93
imp 94 10
= 3 6
imp 96 10
all 97
imp 98 10
= 59 2
imp 99 100
imp 95 101
imp 91 102
imp 88 103
imp 85 104
imp 79 105
all 106
all 107
all 108
all 109
all 110
all 111
all 112
all 113
all 114
imp 115 10
imp 76 116
imp 117 10
imp 118 10
imp 50 119
imp 120 10
imp 121 10
imp 25 122
imp 123 10"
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
imp 172 107
all 215
all 216
s 51
s 218
s 219
= 7 220
imp 221 83
all 222
imp 223 83
= 1 51
imp 225 83
= 1 218
imp 227 83
= 1 219
imp 228 229
imp 226 230
imp 191 231
imp 224 232
all 233
s 220
s 235
s 236
s 237
= 7 238
imp 239 83
all 240
imp 241 83
imp 229 83
= 1 220
imp 244 83
= 1 235
imp 246 83
= 1 236
imp 248 83
= 1 237
imp 249 250
imp 247 251
imp 245 252
imp 243 253
imp 228 254
imp 226 255
imp 191 256
imp 242 257
all 258
+ 51 1
= 260 5
imp 261 83
all 262
imp 263 83
= 25 69
imp 265 83
all 266
imp 267 83
imp 264 268
all 269
all 270
= 70 5
imp 272 83
all 273
imp 274 83
imp 191 107
imp 275 276
all 277
all 278
= 8 0
imp 280 83
all 281
imp 282 83
imp 283 190
all 284
* 111 1
= 286 17
imp 287 83
all 288
imp 289 83
= 286 18
imp 291 83
all 292
imp 293 83
= 286 5
imp 295 83
all 296
imp 297 83
imp 294 298
imp 290 299
all 300
all 301
all 302
imp 294 290
imp 298 304
all 305
all 306
all 307
+ 17 147
+ 0 286
= 309 310
imp 311 83
all 312
imp 313 83
imp 314 83
all 315
imp 316 83
imp 317 275
all 318
all 319
+ 17 126
v n5
* 322 5
+ 321 323
+ 17 111
* 322 1
+ 325 326
= 324 327
imp 328 83
all 329
imp 330 83
imp 331 83
all 332
imp 333 83
+ 126 323
+ 111 326
= 335 336
imp 337 83
all 338
imp 339 83
imp 340 83
all 341
imp 342 83
imp 334 343
all 344
all 345
all 346
all 347
* 126 5
+ 111 349
* 126 1
+ 17 351
= 350 352
imp 353 83
all 354
imp 355 83
imp 356 83
all 357
imp 358 83
+ 17 349
+ 111 351
= 360 361
imp 362 83
all 363
imp 364 83
imp 365 83
all 366
imp 367 83
imp 359 368
all 369
all 370
all 371
imp 343 334
all 373
all 374
all 375
all 376
imp 275 317
all 378
all 379
+ 111 17
+ 381 351
= 350 382
imp 383 83
all 384
imp 385 83
imp 386 83
all 387
imp 388 83
imp 389 298
imp 298 389
imp 391 83
imp 390 392
imp 393 83
all 394
all 395
all 396
+ 325 1
= 398 5
imp 399 83
all 400
imp 401 83
imp 185 402
imp 359 403
all 404
all 405
all 406
= 7 17
imp 408 83
all 409
imp 410 83
imp 199 411
all 412
all 413
+ 5 111
= 168 415
imp 416 83
all 417
imp 418 83
imp 419 107
imp 359 420
all 421
all 422
all 423
= 168 111
imp 425 83
all 426
imp 427 83
= 7 111
imp 429 83
all 430
imp 431 83
imp 432 103
imp 428 433
imp 359 434
all 435
all 436
all 437
s 111
+ 439 1
= 440 126
imp 441 83
all 442
imp 443 83
= 168 126
imp 445 83
all 446
imp 447 83
+ 286 5
= 449 17
= 5 17
imp 450 451
imp 448 452
imp 444 453
all 454
all 455
all 456
all 457
v n7
* 218 126
= 459 460
v n8
v n6
* 459 463
+ 464 322
= 462 465
* 218 111
+ 467 17
= 462 468
* 218 5
+ 470 1
= 322 471
= 440 218
imp 473 83
all 474
imp 475 83
= 7 218
imp 477 83
all 478
imp 479 83
= 17 1
imp 480 481
imp 476 482
imp 472 483
imp 469 484
imp 466 485
imp 461 486
all 487
all 488
all 489
all 490
all 491
all 492
all 493
all 494
all 495
imp 496 83
imp 458 497
imp 498 83
imp 499 83
imp 259 500
imp 501 83
hyp
mp 234 503 503
mp 259 503 503
mp 458 503 503
mp 496 506 503
intro 507
mp 499 505 508
intro 509
mp 502 504 510
intro 511
intro 512
+ 126 470
* 218 1
+ 17 515
= 514 516
imp 517 83
all 518
imp 519 83
imp 520 83
all 521
imp 522 83
+ 322 470
= 524 516
imp 525 83
all 526
imp 527 83
imp 528 83
all 529
imp 530 83
s 126
+ 532 1
= 533 218
imp 534 83
all 535
imp 536 83
= 111 1
imp 480 538
imp 537 539
imp 531 540
+ 111 470
= 542 516
imp 543 83
all 544
imp 545 83
imp 546 83
all 547
imp 548 83
= 168 218
imp 550 83
all 551
imp 552 83
imp 480 103
imp 553 554
imp 549 555
all 556
spec 437 218 503
spec 557 17 558
spec 541 1 559
+ 111 460
+ 5 515
= 561 562
imp 563 83
all 564
imp 565 83
spec 521 111 503
+ 17 467
* 126 463
+ 569 5
* 218 570
+ 1 571
= 568 572
spec 564 570 503
= 561 1
+ 460 111
= 576 1
v n9
= 578 1
* 462 459
+ 580 463
= 581 1
+ 464 471
* 218 17
+ 584 5
+ 580 585
= 586 1
* 460 463
+ 588 471
* 218 322
* 590 459
+ 591 585
= 592 1
+ 569 569
+ 5 594
+ 5 595
+ 1 596
* 322 459
+ 598 17
* 218 599
+ 5 600
= 1 601
= 601 8
= 600 1
+ 51 51
+ 5 569
* 605 606
+ 17 598
* 605 608
= 609 1
+ 606 606
+ 608 608
= 612 1
+ 569 606
+ 5 614
+ 598 608
+ 17 616
= 617 25
+ 598 25
+ 598 1
+ 17 620
= 619 621
* 463 462
+ 623 8
+ 623 1
+ 5 625
= 624 626
all 627
spec 34 569 503
spec 628 5 629
spec 622 569 630
refl 615
law 632
subst 618 614 595 631 633
+ 608 1
= 635 621
+ 111 8
= 158 637
all 638
spec 23 5 503
spec 639 569 640
spec 636 606 641
subst 613 615 596 634 642
* 51 606
+ 644 644
* 51 608
+ 646 646
= 647 1
+ 606 644
+ 608 646
= 650 635
= 646 1
* 51 5
* 51 569
+ 653 654
* 51 17
* 51 598
+ 656 657
= 658 1
+ 5 654
+ 17 657
= 661 25
spec 56 569 503
refl 660
law 664
subst 662 654 569 663 665
+ 1 657
= 658 667
spec 56 5 503
refl 655
law 670
subst 668 653 5 669 671
subst 659 660 606 666 672
* 51 25
+ 656 55
= 674 675
* 51 8
+ 653 55
= 677 678
all 679
spec 74 51 503
spec 680 5 681
spec 676 569 682
subst 652 655 606 673 683
refl 649
law 685
subst 651 644 606 684 686
+ 1 646
= 647 688
refl 645
law 690
subst 689 644 606 684 691
subst 648 649 611 687 692
* 605 1
+ 55 55
= 694 695
+ 51 5
* 697 1
+ 55 59
= 698 699
all 700
spec 80 51 503
spec 701 51 702
spec 696 606 703
subst 610 645 611 693 704
subst 610 611 596 643 705
* 605 570
* 605 599
= 708 694
+ 1 598
= 620 710
spec 15 569 503
spec 711 5 712
refl 707
law 714
subst 709 570 606 713 715
* 1 599
= 600 717
= 1 605
= 605 1
+ 51 0
s 721
= 722 192
add0 51
law 724
refl 722
law 726
subst 723 721 51 725 727
addS 51 0
law 729
subst 720 722 218 728 730
refl 605
law 732
subst 719 605 218 731 733
refl 571
law 735
subst 718 218 605 734 736
subst 604 707 607 716 737
subst 604 607 596 706 738
refl 572
law 740
subst 603 571 596 739 741
subst 602 572 597 742 741
+ 5 5
+ 1 744
+ 594 745
+ 598 598
+ 17 17
+ 5 748
+ 747 749
= 750 1
+ 5 606
+ 1 752
+ 569 753
+ 17 608
+ 5 755
+ 598 756
= 757 1
+ 569 752
+ 1 759
+ 598 755
+ 5 761
= 762 8
= 761 1
spec 622 606 630
subst 764 615 596 634 765
refl 760
law 767
subst 763 759 596 766 768
+ 598 8
+ 5 620
= 770 771
spec 628 1 629
spec 772 752 773
subst 758 760 597 769 774
+ 569 745
+ 569 776
+ 598 749
+ 598 778
= 779 620
= 778 1
+ 569 744
+ 1 782
+ 598 748
+ 5 784
= 785 8
= 784 1
+ 5 570
+ 17 599
= 789 25
refl 788
law 791
subst 790 570 606 713 792
spec 622 5 630
subst 787 788 752 793 794
refl 783
law 796
subst 786 782 752 795 797
spec 772 744 773
subst 781 783 753 798 799
refl 777
law 801
subst 780 776 753 800 802
+ 747 1
+ 598 620
= 804 805
+ 623 5
+ 807 1
= 808 624
all 809
spec 23 569 503
spec 810 569 811
spec 806 745 812
subst 751 777 754 803 813
subst 751 754 597 775 814
+ 594 471
+ 747 585
= 817 804
= 585 1
+ 744 1
+ 748 5
= 821 1
+ 5 13
+ 5 112
= 637 824
all 825
spec 34 5 503
spec 826 1 827
spec 32 5 828
+ 5 8
+ 17 18
= 831 25
= 25 42
spec 15 5 503
spec 833 1 834
refl 830
law 836
subst 832 8 13 835 837
+ 748 1
+ 17 25
= 839 840
spec 639 5 640
spec 841 1 842
subst 822 830 823 838 843
subst 822 823 745 829 844
= 585 13
= 584 1
* 605 5
* 605 17
= 849 1
+ 653 653
+ 656 656
= 852 1
+ 5 653
+ 17 656
= 855 25
refl 854
law 857
subst 856 653 5 669 858
+ 1 656
= 852 860
refl 851
law 862
subst 861 653 5 669 863
subst 853 854 744 859 864
spec 696 5 703
subst 850 851 744 865 866
* 1 17
= 584 868
refl 470
law 870
subst 869 218 605 734 871
subst 847 848 744 867 872
refl 471
law 874
subst 846 470 744 873 875
subst 819 820 745 845 876
refl 816
law 878
subst 818 471 745 877 879
+ 1 585
= 592 881
= 591 1
+ 126 126
* 884 463
+ 322 322
* 886 1
+ 326 326
= 887 888
+ 463 5
* 890 1
* 463 1
+ 892 59
= 891 893
all 894
spec 80 126 503
spec 895 126 896
spec 889 463 897
* 1 459
= 591 899
= 590 1
* 605 126
* 605 322
= 903 1
* 51 126
+ 905 905
* 51 322
+ 907 907
= 908 1
+ 126 905
+ 322 907
+ 322 1
= 911 912
spec 56 126 503
refl 910
law 915
subst 913 905 126 914 916
+ 1 907
= 908 918
refl 906
law 920
subst 919 905 126 914 921
subst 909 910 884 917 922
spec 696 126 703
subst 904 906 884 923 924
* 1 322
= 590 926
refl 460
law 928
subst 927 218 605 734 929
subst 901 902 884 925 930
refl 588
law 932
subst 900 460 884 931 933
subst 883 885 594 898 934
refl 589
law 936
subst 882 588 594 935 937
subst 593 816 746 880 938
subst 593 746 597 815 939
subst 593 597 572 743 940
+ 899 585
= 586 942
refl 583
law 944
subst 943 459 460 503 945
subst 587 589 572 941 946
+ 580 1
= 581 948
refl 465
law 950
subst 949 322 471 503 951
subst 582 583 572 947 952
subst 579 465 572 953 503
= 1 578
refl 462
law 956
subst 955 462 468 503 957
subst 577 462 572 954 958
+ 111 111
+ 17 960
= 1 576
+ 960 17
+ 884 111
= 964 1
+ 111 325
+ 126 112
+ 111 127
= 967 968
+ 322 8
+ 5 912
= 970 971
all 972
spec 34 111 503
spec 973 17 974
spec 969 111 975
+ 111 381
+ 126 111
+ 126 978
= 979 127
+ 1 126
= 127 981
spec 15 111 503
spec 982 17 983
refl 977
law 985
subst 980 381 325 984 986
+ 884 1
+ 126 127
= 988 989
+ 322 5
+ 991 1
= 992 970
all 993
spec 23 111 503
spec 994 111 995
spec 990 17 996
subst 965 977 966 987 997
subst 965 966 961 976 998
+ 1 111
= 576 1000
= 460 1
* 605 111
= 902 1
* 51 111
+ 1005 1005
= 906 1
+ 111 1005
= 910 127
spec 56 111 503
refl 1008
law 1011
subst 1009 1005 111 1010 1012
+ 1 905
= 906 1014
refl 1006
law 1016
subst 1015 1005 111 1010 1017
subst 1007 1008 960 1013 1018
spec 696 111 703
subst 1004 1006 960 1019 1020
* 1 126
= 460 1022
refl 467
law 1024
subst 1023 218 605 734 1025
subst 1002 1003 960 1021 1026
refl 468
law 1028
subst 1001 467 960 1027 1029
subst 577 963 961 999 1030
subst 962 468 961 1031 1029
= 561 112
refl 568
law 1034
subst 1033 467 960 1027 1035
subst 575 961 468 1032 1036
subst 575 468 572 959 1037
mp 573 574 1038
intro 1039
mp 566 567 1040
intro 1041
mp 523 560 1042
mp 476 1043 503
mp 480 1044 503
intro 1045
intro 1046
intro 1047
intro 1048
intro 1049
intro 1050
gen 1051
gen 1052
gen 1053
gen 1054
gen 1055
gen 1056
gen 1057
gen 1058
gen 1059
mp 496 513 1060
intro 1061
+ 111 323
+ 126 326
= 1063 1064
imp 1065 83
all 1066
imp 1067 83
imp 1068 83
all 1069
imp 1070 83
* 463 5
+ 126 1072
+ 17 892
= 1073 1074
imp 1075 83
all 1076
imp 1077 83
imp 1078 83
all 1079
imp 1080 83
= 440 322
imp 1082 83
all 1083
imp 1084 83
= 7 322
imp 1086 83
all 1087
imp 1088 83
imp 1089 481
imp 1085 1090
imp 1081 1091
* 459 5
+ 111 1093
* 459 1
+ 17 1095
= 1094 1096
imp 1097 83
all 1098
imp 1099 83
imp 1100 83
all 1101
imp 1102 83
= 168 463
imp 1104 83
all 1105
imp 1106 83
= 7 463
imp 1108 83
all 1109
imp 1110 83
imp 1111 103
imp 1107 1112
imp 1103 1113
all 1114
spec 437 111 503
spec 1115 5 1116
spec 1092 17 1117
spec 1069 1 503
+ 5 286
* 111 0
+ 17 1121
= 1120 1122
spec 363 0 503
= 360 1
+ 349 17
= 1126 1
* 126 0
+ 111 1128
= 1 1129
= 1129 1
+ 17 0
add0 17
law 1133
= 1129 112
mul0 111
law 1136
refl 1122
law 1138
subst 1135 1121 0 1137 1139
subst 1131 1132 17 1134 1140
subst 1130 1122 17 1141 1139
subst 1127 17 1122 1142 503
* 1 111
+ 1144 5
= 1 1126
= 1126 42
= 351 1022
spec 66 111 503
spec 1148 1 1149
refl 449
law 1151
subst 1147 286 1144 1150 1152
subst 1146 449 1145 1153 1152
+ 5 1144
spec 833 1144 834
= 360 25
refl 1120
law 1158
subst 1157 286 1144 1150 1159
subst 1125 1155 1145 1156 1160
subst 1125 1145 449 1154 1161
subst 1125 449 1122 1143 1162
mp 1123 1124 1163
intro 1164
mp 365 1119 1165
intro 1166
mp 1071 1118 1167
mp 448 1168 503
mp 444 1169 503
intro 1170
intro 1171
intro 1172
gen 1173
gen 1174
gen 1175
gen 1176
mp 458 1062 1177
intro 1178
= 8 111
imp 1180 83
all 1181
imp 1182 83
imp 1183 481
imp 120 1184
spec 213 5 503
spec 1185 1 1186
+ 17 326
= 335 1188
imp 1189 83
all 1190
imp 1191 83
imp 1192 83
all 1193
imp 1194 83
+ 5 126
= 440 1196
imp 1197 83
all 1198
imp 1199 83
imp 1200 120
imp 1195 1201
+ 111 1072
= 1203 1074
imp 1204 83
all 1205
imp 1206 83
imp 1207 83
all 1208
imp 1209 83
+ 5 322
= 168 1211
imp 1212 83
all 1213
imp 1214 83
imp 1215 107
imp 1210 1216
all 1217
spec 423 17 503
spec 1218 5 1219
spec 1202 1 1220
mp 359 1221 503
= 112 415
imp 1223 83
all 1224
imp 1225 83
= 127 5
imp 1227 83
all 1228
imp 1229 83
= 440 5
imp 1231 83
all 1232
imp 1233 83
imp 1230 1234
imp 444 1235
= 533 17
imp 1237 83
all 1238
imp 1239 83
= 533 5
imp 1241 83
all 1242
imp 1243 83
imp 107 1244
imp 1240 1245
all 1246
spec 124 6 503
spec 1247 17 1248
spec 1236 42 1249
mp 428 1250 503
spec 1224 1 503
= 112 1000
spec 15 17 503
spec 1253 1 1254
mp 833 1252 1255
intro 1256
mp 1226 1251 1257
mp 419 1222 1258
mp 107 1187 1259
= 7 325
imp 1261 83
all 1262
imp 1263 83
= 1063 1188
imp 1265 83
all 1266
imp 1267 83
imp 1268 83
all 1269
imp 1270 83
= 168 1196
imp 1272 83
all 1273
imp 1274 83
imp 1275 107
imp 1271 1276
spec 1218 1 1219
spec 1277 5 1278
+ 17 323
= 1280 1064
imp 1281 83
all 1282
imp 1283 83
imp 1284 83
all 1285
imp 1286 83
imp 1195 1287
+ 17 1072
+ 111 892
= 1289 1290
imp 1291 83
all 1292
imp 1293 83
imp 1294 83
all 1295
imp 1296 83
imp 1210 1297
all 1298
spec 371 17 503
spec 1299 5 1300
spec 1288 1 1301
mp 359 1302 503
mp 368 1279 1303
= 112 325
imp 1305 83
all 1306
imp 1307 83
imp 1230 185
imp 448 1309
+ 5 17
= 440 17
imp 1312 83
all 1313
imp 1314 83
imp 107 1234
imp 1315 1316
all 1317
spec 124 192 503
spec 1318 17 1319
spec 1310 1311 1320
mp 432 1321 503
= 18 1311
spec 1306 5 503
spec 1253 5 1254
mp 1323 1324 1325
intro 1326
mp 1308 1322 1327
mp 1264 1304 1328
mp 203 1260 1329
intro 1330
intro 1331
intro 1332
gen 1333
gen 1334
gen 1335
mp 438 1179 1336
intro 1337
= 168 17
imp 1339 83
all 1340
imp 1341 83
spec 180 5 503
+ 415 1
= 1344 17
imp 1345 83
all 1346
imp 1347 83
= 440 321
imp 1349 83
all 1350
imp 1351 83
+ 321 1
= 1353 5
imp 1354 83
all 1355
imp 1356 83
imp 1357 1234
imp 1352 1358
spec 1247 42 1248
spec 1359 5 1360
mp 419 1361 503
imp 185 1357
imp 1271 1363
+ 17 322
+ 1365 1
= 1366 5
imp 1367 83
all 1368
imp 1369 83
imp 185 1370
imp 1210 1371
all 1372
spec 406 17 503
spec 1373 1 1374
spec 1364 5 1375
mp 368 1376 1303
imp 120 83
imp 1378 432
spec 413 5 503
spec 1379 1 1380
mp 199 1381 503
mp 411 1377 1382
mp 1348 1362 1383
mp 1342 1343 1384
intro 1385
dne 1386
intro 1387
intro 1388
gen 1389
gen 1390
gen 1391
mp 424 1338 1392
intro 1393
= 1 5
imp 1395 83
spec 209 1 503
spec 208 5 1397
imp 1378 1183
spec 205 5 503
spec 1399 1 1400
mp 199 1401 503
mp 203 1398 1402
imp 481 120
spec 109 5 503
spec 1404 1 1405
refl 1
law 1407
subst 1395 1 5 503 1408
mp 103 1406 1409
mp 107 503 1410
intro 1411
mp 1396 1403 1412
intro 1413
gen 1414
gen 1415
mp 414 1394 1416
intro 1417
= 25 167
imp 1419 83
all 1420
imp 1421 83
= 112 439
imp 1423 83
all 1424
imp 1425 83
imp 1234 120
imp 1426 1427
= 127 17
imp 1429 83
all 1430
imp 1431 83
imp 107 1230
imp 1432 1433
all 1434
spec 124 5 503
spec 1435 6 1436
spec 1428 1 1437
spec 101 5 503
mp 1422 1438 1439
mp 185 1440 503
+ 111 126
+ 1442 1
= 1443 17
imp 1444 83
all 1445
imp 1446 83
= 158 17
imp 1448 83
all 1449
imp 1450 83
= 1443 134
imp 1452 83
all 1453
imp 1454 83
+ 126 322
+ 1456 1
= 1457 132
imp 1458 83
all 1459
imp 1460 83
= 133 5
imp 1462 83
all 1463
imp 1464 83
= 1457 5
imp 1466 83
all 1467
imp 1468 83
imp 1465 1469
imp 1461 1470
+ 322 463
+ 1472 1
= 1473 17
imp 1474 83
all 1475
imp 1476 83
= 1473 5
imp 1478 83
all 1479
imp 1480 83
imp 107 1481
imp 1477 1482
all 1483
spec 124 325 503
spec 1484 25 1485
spec 1471 5 1486
= 112 111
imp 1488 83
all 1489
imp 1490 83
= 127 126
imp 1492 83
all 1493
imp 1494 83
= 912 5
imp 1496 83
all 1497
imp 1498 83
+ 126 5
= 1457 1500
imp 1501 83
all 1502
imp 1503 83
imp 1499 1504
imp 1495 1505
= 912 322
imp 1507 83
all 1508
imp 1509 83
+ 322 17
+ 1511 1
= 1512 991
imp 1513 83
all 1514
imp 1515 83
imp 107 1516
imp 1510 1517
all 1518
+ 463 1
= 1520 111
imp 1521 83
all 1522
imp 1523 83
+ 463 17
+ 1525 1
= 1526 134
imp 1527 83
all 1528
imp 1529 83
imp 107 1530
imp 1524 1531
all 1532
all 1533
spec 143 17 503
spec 1534 17 1535
spec 1519 111 1536
spec 1506 1 1537
spec 91 17 503
mp 1491 1538 1539
= 351 5
imp 1541 83
all 1542
imp 1543 83
= 326 5
imp 1545 83
all 1546
imp 1547 83
imp 191 1499
imp 1548 1549
spec 278 111 503
spec 1550 1 1551
+ 132 326
= 335 1553
imp 1554 83
all 1555
imp 1556 83
imp 1557 83
all 1558
imp 1559 83
imp 1560 1544
imp 1544 1560
imp 1562 83
imp 1561 1563
+ 322 1072
+ 1511 892
= 1565 1566
imp 1567 83
all 1568
imp 1569 83
imp 1570 83
all 1571
imp 1572 83
imp 1573 1548
imp 1548 1573
imp 1575 83
imp 1574 1576
imp 1577 83
+ 381 1095
= 1094 1579
imp 1580 83
all 1581
imp 1582 83
imp 1583 83
all 1584
imp 1585 83
= 892 5
imp 1587 83
all 1588
imp 1589 83
imp 1586 1590
imp 1590 1586
imp 1592 83
imp 1591 1593
imp 1594 83
all 1595
spec 396 111 503
spec 1596 17 1597
spec 1578 1 1598
mp 1561 503 503
intro 1600
intro 1601
mp 1564 1599 1602
intro 1603
dne 1604
= 1565 1074
imp 1606 83
all 1607
imp 1608 83
imp 1609 83
all 1610
imp 1611 83
= 1 134
refl 25
law 1614
subst 1613 25 5 503 1615
subst 1612 5 25 1616 503
mp 1560 1605 1617
mp 1544 1552 1618
mp 191 1619 503
mp 1230 1540 1620
mp 1455 1487 1621
= 134 1
imp 1623 1465
spec 109 25 503
spec 1624 5 1625
mp 104 1626 503
mp 1451 1622 1627
intro 1628
imp 538 83
imp 1244 1630
spec 188 17 503
spec 1631 5 1632
mp 1315 1633 503
+ 111 0
= 1635 1
= 1635 112
subst 1395 1 0 503 1408
refl 1132
law 1639
subst 1637 0 1 1638 1640
subst 1636 25 5 503 1641
= 1 1635
subst 1643 1132 17 1134 1640
subst 538 1132 5 1642 1644
mp 37 1634 1645
intro 1646
mp 191 1629 1647
mp 1447 503 1648
intro 1649
gen 1650
mp 106 1441 1651
intro 1652
dne 1653
intro 1654
intro 1655
gen 1656
gen 1657
gen 1658
mp 407 1418 1659
intro 1660
+ 0 351
= 360 1662
imp 1663 83
all 1664
imp 1665 83
imp 1666 83
all 1667
imp 1668 83
+ 0 326
= 1280 1670
imp 1671 83
all 1672
imp 1673 83
imp 1674 83
all 1675
imp 1676 83
imp 1677 1544
spec 319 17 503
spec 1678 1 1679
+ 381 349
+ 1635 351
= 1681 1682
imp 1683 83
all 1684
imp 1685 83
imp 1686 83
all 1687
imp 1688 83
+ 325 323
+ 1132 326
= 1690 1691
imp 1692 83
all 1693
imp 1694 83
imp 1695 83
all 1696
imp 1697 83
= 1063 1670
imp 1699 83
all 1700
imp 1701 83
imp 1702 83
all 1703
imp 1704 83
imp 1698 1705
+ 321 1072
+ 325 892
= 1707 1708
imp 1709 83
all 1710
imp 1711 83
imp 1712 83
all 1713
imp 1714 83
= 1073 1290
imp 1716 83
all 1717
imp 1718 83
imp 1719 83
all 1720
imp 1721 83
imp 1715 1722
all 1723
+ 321 1093
+ 325 1095
= 1725 1726
imp 1727 83
all 1728
imp 1729 83
imp 1730 83
all 1731
imp 1732 83
+ 126 1093
+ 111 1095
= 1734 1735
imp 1736 83
all 1737
imp 1738 83
imp 1739 83
all 1740
imp 1741 83
imp 1733 1742
all 1743
all 1744
spec 347 17 503
spec 1745 1 1746
spec 1724 0 1747
spec 1706 5 1748
+ 978 323
= 1750 1188
imp 1751 83
all 1752
imp 1753 83
imp 1754 83
all 1755
imp 1756 83
+ 5 0
= 1 1132
add0 5
law 1760
refl 1758
law 1762
subst 1759 1758 5 1761 1763
refl 8
law 1765
spec 1288 8 1301
mp 389 1767 503
subst 1287 8 8 1766 1768
subst 1757 5 1758 1764 1769
mp 1689 1749 1770
mp 1669 1680 1771
intro 1772
mp 390 503 1773
= 1681 361
imp 1775 83
all 1776
imp 1777 83
imp 1778 83
all 1779
imp 1780 83
+ 978 326
= 1280 1782
imp 1783 83
all 1784
imp 1785 83
imp 1786 83
all 1787
imp 1788 83
imp 1757 1789
spec 1299 8 1300
spec 1790 5 1791
+ 126 0
+ 1793 326
= 1280 1794
imp 1795 83
all 1796
imp 1797 83
imp 1798 83
all 1799
imp 1800 83
imp 1705 1698
imp 1722 1715
all 1803
imp 1742 1733
all 1805
all 1806
spec 376 17 503
spec 1807 1 1808
spec 1804 0 1809
spec 1802 5 1810
imp 1544 1677
spec 379 17 503
spec 1812 1 1813
mp 298 1814 503
mp 1669 1811 1815
subst 1801 8 8 1766 1816
subst 1757 1758 5 1761 1817
mp 1781 1792 1818
intro 1819
mp 391 1774 1820
intro 1821
gen 1822
gen 1823
gen 1824
mp 397 1661 1825
intro 1826
= 350 1662
imp 1828 83
all 1829
imp 1830 83
imp 1831 83
all 1832
imp 1833 83
= 1122 310
imp 1835 83
all 1836
imp 1837 83
spec 1832 0 503
* 17 0
+ 5 1840
+ 0 70
= 1841 1842
spec 1836 1 503
= 1122 1
= 147 1
+ 0 147
= 1 1847
= 1847 1
+ 0 868
spec 3 868 503
= 1847 2
= 286 1144
spec 66 17 503
spec 1853 1 1854
refl 1842
law 1856
subst 1852 70 868 1855 1857
subst 1849 1850 868 1851 1858
subst 1848 1842 868 1859 1857
subst 1846 868 1842 1860 1855
= 1 147
refl 70
law 1863
subst 1862 70 5 503 1864
subst 481 70 1842 1861 1865
= 1122 25
mul0 17
law 1868
refl 1841
law 1870
subst 1867 1840 0 1869 1871
subst 1845 1758 5 1761 1872
subst 1845 5 1842 1866 1873
mp 1843 1844 1874
intro 1875
mp 1838 1839 1876
intro 1877
mp 1834 503 1878
intro 1879
gen 1880
mp 274 503 1881
intro 1882
dne 1883
intro 1884
gen 1885
gen 1886
mp 380 1827 1887
intro 1888
+ 111 322
+ 1890 1072
+ 1442 892
= 1891 1892
imp 1893 83
all 1894
imp 1895 83
imp 1896 83
all 1897
imp 1898 83
+ 126 463
+ 1900 1093
+ 1456 1095
= 1901 1902
imp 1903 83
all 1904
imp 1905 83
imp 1906 83
all 1907
imp 1908 83
* 463 17
+ 1890 1910
= 1911 1892
imp 1912 83
all 1913
imp 1914 83
spec 1907 5 503
spec 1913 1 503
= 1911 1
+ 17 335
+ 322 1910
+ 111 1920
= 1921 1
+ 17 336
+ 111 1073
= 1924 1
+ 926 325
+ 1442 1072
= 1 1927
= 1927 1
+ 325 926
* 5 463
+ 1442 1931
= 1932 1
+ 926 111
+ 17 1934
+ 1931 1
+ 111 1936
+ 1931 112
= 1937 1938
+ 126 8
+ 5 127
= 1940 1941
all 1942
spec 34 17 503
spec 1943 926 1944
spec 1939 111 1945
+ 111 926
+ 17 1947
+ 126 1931
+ 111 1949
= 1950 112
spec 982 926 983
refl 1948
law 1953
subst 1951 1947 1934 1952 1954
= 1443 968
+ 1500 1
= 1957 1940
all 1958
spec 23 17 503
spec 1959 111 1960
spec 1956 926 1961
subst 1933 1948 1935 1955 1962
subst 1933 1935 1926 1946 1963
= 1927 1443
* 1 463
= 892 1966
spec 66 322 503
spec 1967 1 1968
refl 327
law 1970
subst 1965 326 926 1969 1971
subst 1929 1930 1926 1964 1972
subst 1928 327 1926 1973 1971
= 1924 112
= 1073 1
= 1073 127
refl 336
law 1978
subst 1977 326 926 1969 1979
subst 1976 1947 1934 1952 1980
refl 1923
law 1982
subst 1975 336 1934 1981 1983
subst 1925 1935 1926 1946 1984
subst 1925 1926 327 1974 1985
= 1921 112
refl 1919
law 1988
subst 1987 335 336 503 1989
subst 1922 1923 327 1986 1990
* 5 322
+ 1992 321
= 1 1921
+ 1992 126
+ 17 1995
* 17 463
+ 1997 1
+ 111 1998
+ 1997 112
= 1999 2000
spec 1943 1992 1944
spec 2001 126 2002
= 1920 1
+ 126 1992
+ 1 322
= 912 2006
spec 15 126 503
spec 2007 1992 2008
= 1920 912
spec 1967 5 1968
refl 335
law 2012
subst 2010 323 1992 2011 2013
subst 2004 2005 1995 2009 2014
subst 1987 335 1995 2015 1989
subst 1922 1996 1993 2003 2016
subst 1994 1919 1993 2017 1989
+ 321 1992
+ 1890 1997
= 2020 1
+ 17 2005
+ 322 1997
+ 111 2023
= 2024 112
refl 2022
law 2026
subst 2025 2005 1995 2009 2027
+ 1890 1
+ 111 912
= 2029 2030
spec 1959 126 1960
spec 2031 1992 2032
subst 2021 2022 1996 2028 2033
subst 2021 1996 1993 2003 2034
= 1911 2029
refl 324
law 2037
subst 2036 323 1992 2011 2038
subst 1918 2019 1993 2035 2039
subst 1918 1993 1919 2018 2040
subst 1918 1919 327 1991 2041
mp 328 1917 2042
intro 2043
mp 1915 1916 2044
intro 2045
mp 1909 503 2046
intro 2047
gen 2048
mp 339 503 2049
intro 2050
dne 2051
mp 1899 503 2052
intro 2053
gen 2054
mp 342 503 2055
intro 2056
dne 2057
intro 2058
gen 2059
gen 2060
gen 2061
gen 2062
mp 377 1889 2063
intro 2064
+ 322 892
= 1073 2066
imp 2067 83
all 2068
imp 2069 83
imp 2070 83
all 2071
imp 2072 83
spec 2071 1 503
= 352 350
spec 1066 5 503
* 322 17
+ 126 2077
= 1 2078
refl 350
law 2080
subst 2079 350 352 503 2081
mp 2075 2076 2082
intro 2083
mp 1068 2074 2084
intro 2085
mp 2073 503 2086
intro 2087
gen 2088
mp 355 503 2089
intro 2090
dne 2091
mp 1071 503 2092
intro 2093
gen 2094
mp 358 503 2095
intro 2096
dne 2097
intro 2098
gen 2099
gen 2100
gen 2101
mp 372 2065 2102
intro 2103
+ 126 892
= 1565 2105
imp 2106 83
all 2107
imp 2108 83
imp 2109 83
all 2110
imp 2111 83
+ 463 1093
+ 322 1095
= 2113 2114
imp 2115 83
all 2116
imp 2117 83
imp 2118 83
all 2119
imp 2120 83
= 1920 2105
imp 2122 83
all 2123
imp 2124 83
spec 2119 5 503
spec 2123 1 503
= 1919 1923
+ 1 1920
+ 1 1073
= 2129 2130
= 1920 1073
imp 2131 2132
* 459 111
+ 463 2134
+ 1 2135
= 2136 13
= 2135 5
imp 2137 2138
all 2139
spec 46 335 503
spec 2140 336 2141
spec 2133 17 2142
= 1 1924
subst 2144 1923 1926 1985 1983
subst 1929 1926 1923 2145 1973
subst 1918 327 1923 2146 503
= 1 1911
subst 2148 324 1993 2040 2038
subst 1922 1993 324 2149 2017
subst 1922 324 1923 2147 2150
mp 2128 2143 2151
mp 337 2127 2152
intro 2153
mp 2125 2126 2154
intro 2155
mp 2121 503 2156
intro 2157
gen 2158
mp 330 503 2159
intro 2160
dne 2161
mp 2112 503 2162
intro 2163
gen 2164
mp 333 503 2165
intro 2166
dne 2167
intro 2168
gen 2169
gen 2170
gen 2171
gen 2172
mp 348 2104 2173
intro 2174
= 351 111
imp 2176 83
all 2177
imp 2178 83
+ 111 145
= 351 2180
imp 2181 83
all 2182
imp 2183 83
= 351 145
imp 2185 83
all 2186
imp 2187 83
= 326 1500
imp 2189 83
all 2190
imp 2191 83
= 326 126
imp 2193 83
all 2194
imp 2195 83
imp 2192 2196
imp 1548 2197
= 892 18
imp 2199 83
all 2200
imp 2201 83
= 892 17
imp 2203 83
all 2204
imp 2205 83
imp 2202 2206
imp 1590 2207
all 2208
spec 307 111 503
spec 2209 17 2210
spec 2198 147 2211
= 147 147
spec 2186 5 503
refl 147
law 2215
mp 2213 2214 2216
intro 2217
mp 2188 2212 2218
= 286 309
spec 2182 1 503
= 349 1
= 1 2180
refl 309
law 2224
subst 2223 309 310 503 2225
+ 0 349
= 1 2227
= 2227 1
+ 0 1144
spec 3 1144 503
= 2227 2
refl 310
law 2233
subst 2232 286 1144 1150 2234
subst 2229 2230 1144 2231 2235
subst 2228 310 1144 2236 2234
subst 2222 1144 310 2237 1150
subst 2222 310 309 2226 2238
mp 2220 2221 2239
intro 2240
mp 2184 2219 2241
mp 2179 503 2242
intro 2243
gen 2244
mp 313 503 2245
intro 2246
dne 2247
mp 290 503 2248
intro 2249
gen 2250
mp 316 503 2251
intro 2252
dne 2253
intro 2254
gen 2255
gen 2256
mp 320 2175 2257
intro 2258
= 286 1311
imp 2260 83
all 2261
imp 2262 83
= 351 17
imp 2264 83
all 2265
imp 2266 83
= 351 18
imp 2268 83
all 2269
imp 2270 83
imp 2271 1544
imp 2267 2272
= 326 17
imp 2274 83
all 2275
imp 2276 83
= 326 18
imp 2278 83
all 2279
imp 2280 83
imp 2281 1548
imp 2277 2282
all 2283
spec 302 17 503
spec 2284 1 2285
spec 2273 5 2286
mp 298 2287 503
subst 1544 8 13 835 503
mp 2263 2288 2289
intro 2290
intro 2291
gen 2292
gen 2293
gen 2294
mp 308 2259 2295
intro 2296
= 351 381
imp 2298 83
all 2299
= 326 111
imp 2301 83
all 2302
imp 2303 83
+ 978 1
= 2305 126
imp 2306 83
all 2307
imp 2308 83
= 17 0
= 1 111
refl 17
law 2312
subst 2311 17 0 503 2313
spec 86 126 503
subst 1590 0 17 2314 2315
intro 2316
= 112 0
imp 2318 83
all 2319
imp 2320 83
spec 284 17 503
+ 0 126
= 1443 2323
imp 2324 83
all 2325
imp 2326 83
+ 0 5
= 1957 2328
imp 2329 83
all 2330
imp 2331 83
= 127 0
imp 2333 83
all 2334
imp 2335 83
imp 2332 2336
= 992 18
imp 2338 83
all 2339
imp 2340 83
= 912 17
imp 2342 83
all 2343
imp 2344 83
imp 2341 2345
all 2346
spec 165 17 503
spec 2347 0 2348
spec 2337 111 2349
= 2305 2323
imp 2351 83
all 2352
imp 2353 83
= 1443 978
imp 2355 83
all 2356
imp 2357 83
+ 322 126
= 1457 2359
imp 2360 83
all 2361
imp 2362 83
+ 2359 1
= 2364 5
imp 2365 83
all 2366
imp 2367 83
imp 2368 1469
imp 2363 2369
+ 0 111
spec 1484 381 1485
spec 2370 2371 2372
= 325 381
= 1442 1
imp 2375 1469
spec 109 325 503
spec 2376 381 2377
= 1 978
refl 381
law 2380
subst 2379 381 325 984 2381
mp 2374 2378 2382
mp 2358 2373 2383
= 127 2323
imp 2385 83
all 2386
imp 2387 83
= 2364 322
imp 2389 83
all 2390
imp 2391 83
imp 1499 2368
imp 2392 2393
+ 463 322
+ 2395 1
= 2396 17
imp 2397 83
all 2398
imp 2399 83
= 2396 5
imp 2401 83
all 2402
imp 2403 83
imp 107 2404
imp 2400 2405
all 2406
spec 124 381 503
spec 2407 111 2408
spec 2394 2371 2409
mp 2309 2410 503
= 111 2371
= 126 1
imp 2413 1499
spec 109 111 503
spec 2414 2371 2415
= 1 2323
spec 3 111 503
refl 2371
law 2419
subst 2417 2371 111 2418 2420
mp 2412 2416 2421
mp 2388 2411 2422
mp 2354 2384 2423
mp 2327 2350 2424
mp 2321 2322 2425
mp 2310 2317 2426
intro 2427
+ 323 1
= 2429 126
imp 2430 83
all 2431
imp 2432 83
= 2305 323
imp 2434 83
all 2435
imp 2436 83
= 2364 1910
imp 2438 83
all 2439
imp 2440 83
+ 1910 1
= 2442 5
imp 2443 83
all 2444
imp 2445 83
imp 2446 2368
imp 2441 2447
spec 2407 351 2408
spec 2448 111 2449
= 381 351
= 978 1
imp 2452 2368
spec 109 381 503
spec 2453 351 2454
= 1 323
refl 351
law 2457
subst 2456 351 381 503 2458
mp 2451 2455 2459
mp 2437 2450 2460
+ 2077 1
= 2462 126
imp 2463 83
all 2464
imp 2465 83
= 2429 2077
imp 2467 83
all 2468
imp 2469 83
* 463 111
= 2442 2471
imp 2472 83
all 2473
imp 2474 83
+ 2471 1
= 2476 5
imp 2477 83
all 2478
imp 2479 83
imp 2480 2446
imp 2475 2481
+ 2134 1
= 2483 17
imp 2484 83
all 2485
imp 2486 83
= 2483 5
imp 2488 83
all 2489
imp 2490 83
imp 107 2491
imp 2487 2492
all 2493
spec 124 351 503
spec 2494 349 2495
spec 2482 111 2496
= 1520 463
imp 2498 83
all 2499
imp 2500 83
= 2442 1072
imp 2502 83
all 2503
imp 2504 83
imp 107 2505
imp 2501 2506
+ 459 1
= 2508 459
imp 2509 83
all 2510
imp 2511 83
* 459 17
+ 2513 1
= 2514 1093
imp 2515 83
all 2516
imp 2517 83
imp 107 2518
imp 2512 2519
all 2520
+ 462 1
= 2522 111
imp 2523 83
all 2524
imp 2525 83
* 462 17
+ 2527 1
= 2528 147
imp 2529 83
all 2530
imp 2531 83
imp 107 2532
imp 2526 2533
all 2534
all 2535
spec 156 126 503
spec 2536 126 2537
spec 2521 1 2538
spec 2507 5 2539
spec 91 126 503
mp 1510 2540 2541
mp 203 2542 1402
mp 2470 2497 2543
= 349 111
= 2077 1
imp 2546 2480
spec 109 349 503
spec 2547 111 2548
mp 2545 2549 503
mp 2466 2544 2550
mp 2433 2461 2551
mp 2309 2428 2552
mp 2304 503 2553
intro 2554
= 892 126
imp 2556 83
all 2557
imp 2558 83
spec 2557 1 503
= 1064 978
+ 1 1072
= 2562 981
= 1072 126
imp 2563 2564
+ 1 2513
= 2566 13
= 2513 5
imp 2567 2568
all 2569
spec 46 326 503
spec 2570 111 2571
spec 2565 126 2572
= 1565 1
+ 2077 326
+ 2471 1072
= 2576 1
* 322 25
* 463 134
= 2579 1
= 2579 892
refl 2578
law 2582
subst 2581 25 5 503 2583
subst 2580 323 978 503 2584
= 1 2579
* 463 112
+ 2471 892
= 2587 2588
* 459 8
+ 1093 1095
= 2590 2591
all 2592
spec 74 322 503
spec 2593 17 2594
spec 2589 1 2595
subst 2586 2578 2575 2596 2583
subst 2577 2578 978 2585 2597
= 1565 2562
= 1 2471
refl 2077
law 2601
subst 2600 2077 126 503 2602
refl 1064
law 2604
subst 2599 126 2077 2603 2605
subst 2574 2575 978 2598 2606
mp 2561 2573 2607
mp 2301 2560 2608
intro 2609
mp 2559 503 2610
intro 2611
gen 2612
mp 106 503 2613
intro 2614
dne 2615
mp 2304 503 2616
intro 2617
mp 199 2555 2618
intro 2619
dne 2620
mp 2304 503 2621
intro 2622
gen 2623
mp 2300 503 2624
intro 2625
dne 2626
mp 2267 503 2627
intro 2628
gen 2629
mp 289 503 2630
intro 2631
dne 2632
intro 2633
intro 2634
gen 2635
gen 2636
gen 2637
mp 303 2297 2638
intro 2639
spec 213 1 503
spec 212 0 2641
mp 283 2642 503
spec 96 1 503
mp 96 2643 2644
intro 2645
gen 2646
mp 285 2640 2647
intro 2648
+ 147 1
= 2650 17
imp 2651 83
all 2652
imp 2653 83
= 112 147
imp 2655 83
all 2656
imp 2657 83
= 127 145
imp 2659 83
all 2660
imp 2661 83
= 146 5
imp 2663 83
all 2664
imp 2665 83
imp 2666 1230
imp 2662 2667
imp 107 1499
imp 2345 2669
all 2670
spec 124 17 503
spec 2671 70 2672
spec 2668 5 2673
= 127 349
imp 2675 83
all 2676
imp 2677 83
imp 264 2678
spec 270 17 503
spec 2679 1 2680
= 0 1
imp 2682 83
imp 2683 264
imp 96 2684
spec 209 0 503
spec 2685 1 2686
mp 96 2687 2644
refl 0
law 2689
subst 190 0 1 503 2690
mp 190 503 2691
intro 2692
mp 2683 2688 2693
mp 264 2681 2694
mp 2658 2674 2695
imp 1846 2666
spec 109 70 503
spec 2697 5 2698
mp 272 2699 503
mp 2654 2696 2700
intro 2701
= 5 0
= 147 286
subst 2704 1 0 503 1864
subst 1846 1840 0 1869 2705
subst 481 70 0 2706 1865
mp 2703 503 2707
intro 2708
mp 191 2702 2709
mp 116 503 2710
intro 2711
gen 2712
mp 274 503 2713
intro 2714
dne 2715
intro 2716
intro 2717
gen 2718
gen 2719
mp 279 2649 2720
intro 2721
* 17 51
+ 2723 1
= 2724 69
imp 2725 83
all 2726
imp 2727 83
= 25 2723
imp 2729 83
all 2730
imp 2731 83
* 111 51
= 112 2733
imp 2734 83
all 2735
imp 2736 83
+ 2733 1
= 2738 5
imp 2739 83
all 2740
imp 2741 83
imp 2742 120
imp 2737 2743
* 5 51
spec 1435 2745 1436
spec 2744 59 2746
= 5 2745
spec 1404 2745 1405
= 1 2723
spec 53 5 503
refl 2745
law 2752
subst 2750 2745 5 2751 2753
mp 2748 2749 2754
mp 2732 2747 2755
= 25 17
imp 2757 83
all 2758
imp 2759 83
= 2738 147
imp 2761 83
all 2762
imp 2763 83
imp 264 2764
imp 1491 2765
= 146 349
imp 2767 83
all 2768
imp 2769 83
imp 107 2770
imp 1495 2771
all 2772
= 912 111
imp 2774 83
all 2775
imp 2776 83
= 2462 147
imp 2778 83
all 2779
imp 2780 83
imp 107 2781
imp 2777 2782
all 2783
all 2784
spec 156 5 503
spec 2785 5 2786
spec 2773 51 2787
spec 2766 1 2788
spec 91 5 503
mp 2760 2789 2790
mp 264 2791 503
mp 2728 2756 2792
intro 2793
gen 2794
gen 2795
mp 271 2722 2796
intro 2797
+ 237 1
= 2799 5
imp 2800 83
all 2801
imp 2802 83
= 8 237
imp 2804 83
all 2805
imp 2806 83
spec 212 237 2641
spec 216 1 503
spec 215 237 2809
mp 242 2810 503
mp 2807 2808 2811
= 236 1
imp 2813 83
+ 236 1
= 2815 5
imp 2816 83
all 2817
imp 2818 83
imp 2814 2803
imp 2819 2820
spec 209 236 503
spec 2821 1 2822
= 235 1
imp 2824 83
+ 235 1
= 2826 5
imp 2827 83
all 2828
imp 2829 83
imp 2825 2819
imp 2830 2831
spec 209 235 503
spec 2832 1 2833
= 220 1
imp 2835 83
+ 220 1
= 2837 5
imp 2838 83
all 2839
imp 2840 83
imp 2836 2830
imp 2841 2842
spec 209 220 503
spec 2843 1 2844
= 219 1
imp 2846 83
+ 219 1
= 2848 5
imp 2849 83
all 2850
imp 2851 83
imp 2847 2841
imp 2852 2853
spec 209 219 503
spec 2854 1 2855
= 218 1
imp 2857 83
+ 218 1
= 2859 5
imp 2860 83
all 2861
imp 2862 83
imp 2858 2852
imp 2863 2864
spec 209 218 503
spec 2865 1 2866
= 51 1
imp 2868 83
imp 2869 2863
imp 264 2870
spec 209 51 503
spec 2871 1 2872
mp 264 2873 2694
refl 51
law 2875
subst 225 51 1 503 2876
mp 225 503 2877
intro 2878
mp 2869 2874 2879
mp 2863 2867 2880
refl 218
law 2882
subst 227 218 1 503 2883
mp 227 503 2884
intro 2885
mp 2858 2881 2886
mp 2852 2856 2887
refl 219
law 2889
subst 229 219 1 503 2890
mp 229 503 2891
intro 2892
mp 2847 2888 2893
mp 2841 2845 2894
refl 220
law 2896
subst 244 220 1 503 2897
mp 244 503 2898
intro 2899
mp 2836 2895 2900
mp 2830 2834 2901
refl 235
law 2903
subst 246 235 1 503 2904
mp 246 503 2905
intro 2906
mp 2825 2902 2907
mp 2819 2823 2908
refl 236
law 2910
subst 248 236 1 503 2911
mp 248 503 2912
intro 2913
mp 2814 2909 2914
mp 2803 2812 2915
intro 2916
intro 2917
intro 2918
intro 2919
intro 2920
intro 2921
intro 2922
intro 2923
gen 2924
mp 259 2798 2925
intro 2926
= 8 219
imp 2928 83
all 2929
imp 2930 83
spec 212 219 2641
spec 215 219 2809
mp 224 2933 503
mp 2931 2932 2934
mp 2852 2935 2887
intro 2936
intro 2937
intro 2938
intro 2939
gen 2940
mp 234 2927 2941
intro 2942
+ 17 51
+ 2944 1
+ 5 51
= 2945 2946
imp 2947 83
all 2948
imp 2949 83
= 1957 18
imp 2951 83
all 2952
imp 2953 83
imp 2954 1432
all 2955
spec 165 5 503
spec 2956 1 2957
spec 163 51 2958
= 168 2946
imp 2960 83
all 2961
imp 2962 83
= 2945 167
imp 2964 83
all 2965
imp 2966 83
+ 111 51
+ 2968 1
= 2969 439
imp 2970 83
all 2971
imp 2972 83
= 2969 5
imp 2974 83
all 2975
imp 2976 83
imp 1234 2977
imp 2973 2978
+ 1 51
+ 126 51
+ 2981 1
= 2982 17
imp 2983 83
all 2984
imp 2985 83
= 2982 5
imp 2987 83
all 2988
imp 2989 83
imp 107 2990
imp 2986 2991
all 2992
spec 124 2946 503
spec 2993 6 2994
spec 2979 2980 2995
= 2946 6
= 2944 1
imp 2998 2977
spec 109 2946 503
spec 2999 6 3000
= 1 167
= 167 1
spec 833 51 834
= 1 2944
s 1758
s 1132
= 3007 192
refl 3006
law 3009
subst 3008 1758 5 1761 3010
addS 5 0
law 3012
subst 2998 3006 6 3011 3013
refl 2946
law 3015
subst 3005 2946 6 3014 3016
subst 3003 2946 697 3004 3017
refl 6
law 3019
subst 3002 6 697 3018 3020
subst 2998 697 6 3021 3004
mp 2997 3001 3022
mp 2967 2996 3023
= 7 2946
imp 3025 83
all 3026
imp 3027 83
= 440 167
imp 3029 83
all 3030
imp 3031 83
imp 185 1234
imp 3032 3033
spec 1247 192 1248
spec 3034 2980 3035
mp 172 3036 503
= 192 2980
= 6 1
imp 3039 185
spec 109 192 503
spec 3040 2980 3041
= 1 2946
spec 15 1 503
spec 14 51 3044
refl 2980
law 3046
subst 3043 2980 260 3045 3047
= 2946 1
+ 1 0
s 3050
= 3006 192
add0 1
law 3053
refl 3051
law 3055
subst 3052 3050 1 3054 3056
addS 1 0
law 3058
subst 3049 3051 192 3057 3059
subst 3043 2980 192 3060 3047
subst 3039 2980 260 3045 3061
subst 3039 260 2980 3048 3062
mp 3038 3042 3063
mp 3028 3037 3064
mp 2963 3024 3065
mp 2950 2959 3066
intro 3067
gen 3068
gen 3069
mp 217 2943 3070
intro 3071
spec 1247 1 1248
spec 1317 5 3073
imp 481 83
imp 3075 1234
imp 120 3076
spec 209 5 503
spec 3077 1 3078
mp 107 3079 503
mp 186 3080 503
mp 185 3074 3081
mp 203 3082 503
mp 1342 1343 3083
intro 3084
dne 3085
intro 3086
intro 3087
gen 3088
gen 3089
mp 214 3072 3090
intro 3091
spec 197 1 503
mp 191 3093 503
= 533 111
imp 3095 83
all 3096
imp 3097 83
spec 3096 1 503
+ 532 5
= 3100 1
= 1 132
refl 134
law 3103
subst 3102 134 17 503 3104
subst 2311 17 134 3105 2313
= 3100 127
= 1 17
refl 5
law 3109
subst 3108 5 192 503 3110
+ 51 1000
+ 111 192
+ 126 6
= 1 3114
= 3114 1
+ 111 260
+ 126 697
= 3118 1
+ 51 112
+ 51 1500
= 3121 260
spec 982 1 983
refl 3120
law 3124
subst 3122 112 1000 3123 3125
+ 126 260
+ 51 127
= 3127 3128
spec 973 51 974
spec 3129 1 3130
subst 3119 3120 3112 3126 3131
= 3114 127
refl 3113
law 3134
subst 3133 192 260 3062 3135
subst 3116 3117 3112 3132 3136
subst 3115 3113 3112 3137 3135
+ 51 111
+ 3139 1
+ 51 126
+ 3141 5
= 3142 1
+ 3141 1
= 3144 3128
+ 697 1
+ 51 8
= 3146 3147
all 3148
spec 23 51 503
spec 3149 111 3150
spec 3145 1 3151
subst 3143 3120 3112 3126 3152
= 3100 13
= 532 1
spec 982 51 983
= 1 2981
= 2981 1
s 1635
s 1793
= 3160 192
add0 111
law 3162
refl 3159
law 3164
subst 3161 1635 111 3163 3165
addS 111 0
law 3167
subst 3158 3159 439 3166 3168
refl 2968
law 3170
subst 3157 2968 439 3169 3171
subst 3155 2968 3139 3156 3172
refl 440
law 3174
subst 3154 439 3139 3173 3175
subst 3101 3140 3112 3153 3176
subst 3101 3112 3113 3138 3177
subst 3107 192 5 3111 3178
subst 3101 134 17 3106 3179
mp 1312 3099 3180
intro 3181
mp 3098 503 3182
intro 3183
gen 3184
mp 195 3094 3185
intro 3186
dne 3187
mp 1315 503 3188
intro 3189
= 111 112
subst 3191 0 1 1638 1644
subst 538 25 5 503 3192
mp 37 503 3193
intro 3194
dne 3195
mp 1315 503 3196
intro 3197
mp 191 3190 3198
intro 3199
dne 3200
mp 1315 503 3201
intro 3202
gen 3203
mp 106 503 3204
intro 3205
dne 3206
intro 3207
intro 3208
gen 3209
gen 3210
mp 210 3092 3211
intro 3212
imp 185 83
= 8 167
imp 3215 83
all 3216
imp 3217 83
imp 3214 3218
all 3219
imp 205 3220
all 3221
imp 96 83
imp 3223 283
all 3224
ind 205
mp 96 503 2644
intro 3227
dne 3228
intro 3229
gen 3230
mp 3225 3226 3231
= 25 439
imp 3233 83
all 3234
imp 3235 83
= 8 532
imp 3237 83
all 3238
imp 3239 83
spec 174 1 503
spec 173 17 3241
imp 1230 83
= 8 126
imp 3244 83
all 3245
imp 3246 83
imp 3243 3247
spec 3248 1 503
= 533 6
imp 3250 83
all 3251
imp 3252 83
imp 1230 3253
spec 174 17 503
spec 3254 1 3255
mp 120 3256 503
subst 1244 192 5 3111 3257
mp 1315 503 3258
intro 3259
mp 1378 3249 3260
mp 1183 3242 3261
subst 3240 192 5 3111 3262
mp 3236 503 3263
intro 3264
gen 3265
mp 195 3094 3266
intro 3267
dne 3268
mp 3218 503 3269
intro 3270
= 8 439
imp 3272 83
all 3273
imp 3274 83
spec 96 6 503
subst 3275 0 1 1638 3276
mp 3218 503 3277
intro 3278
mp 191 3271 3279
intro 3280
dne 3281
intro 3282
gen 3283
intro 3284
gen 3285
mp 3222 3232 3286
mp 206 3213 3287
intro 3288
= 192 0
imp 3290 83
= 6 192
imp 3292 83
all 3293
imp 3294 83
imp 3291 3295
imp 197 3296
all 3297
= 0 0
imp 3299 83
= 0 192
imp 3301 83
all 3302
imp 3303 83
imp 3300 3304
ind 197
mp 3299 503 2690
intro 3307
dne 3308
intro 3309
mp 3305 3306 3310
= 192 192
spec 3293 1 503
refl 192
law 3314
mp 3312 3313 3315
intro 3316
intro 3317
intro 3318
gen 3319
mp 3298 3311 3320
mp 198 3289 3321
intro 3322
mp 185 3074 503
spec 109 1 503
spec 108 5 3325
subst 3108 5 1 503 3110
mp 1395 3326 3327
mp 203 3324 3328
mp 1342 1343 3329
intro 3330
intro 3331
gen 3332
gen 3333
mp 189 3323 3334
intro 3335
nz 1
law 3337
+ 5 192
= 3339 1758
+ 1 6
= 3341 3050
= 6 0
imp 3342 3343
+ 1 167
= 3345 13
= 167 5
imp 3346 3347
all 3348
spec 46 192 503
spec 3349 0 3350
spec 3344 5 3351
+ 17 6
= 3353 1
+ 167 5
= 3355 1
subst 3356 5 1758 1764 503
+ 51 13
= 1 3355
+ 51 17
+ 3360 5
= 3361 1
+ 51 18
= 3363 260
refl 3147
law 3365
subst 3364 8 13 835 3366
+ 3360 1
+ 51 25
= 3368 3369
spec 3149 5 3150
spec 3370 1 3371
subst 3362 3147 3358 3367 3372
= 3355 13
refl 7
law 3375
subst 3374 6 697 3018 3376
subst 3356 3146 3358 3373 3377
subst 3359 7 3358 3378 3376
+ 5 260
+ 17 697
= 3381 1
+ 17 260
= 3383 3369
spec 826 51 827
spec 3384 1 3385
subst 3382 3147 3358 3367 3386
= 3353 25
refl 3339
law 3389
subst 3388 192 260 3062 3390
subst 3354 3380 3358 3387 3391
subst 3354 3358 7 3379 3392
subst 3354 7 1758 3357 3393
mp 3340 3352 3394
mp 3290 3338 3395
mp 83 503 3396
intro 3397
gen 3398
mp 178 503 3399
intro 3400
dne 3401
intro 3402
gen 3403
mp 181 3336 3404
intro 3405
spec 3030 1 503
+ 439 5
= 3408 192
subst 3108 5 25 1616 3110
= 3408 1
+ 51 42
s 25
s 134
= 1 3414
= 3414 1
+ 42 51
+ 415 51
= 3418 1
+ 1 3360
= 3380 3147
spec 34 1 503
spec 33 51 3422
spec 3421 17 3423
+ 1 2944
+ 5 2968
= 3426 8
spec 1253 51 1254
refl 3425
law 3429
subst 3427 2944 3360 3428 3430
= 1344 824
spec 23 1 503
spec 22 17 3433
spec 3432 51 3434
subst 3419 3425 3420 3431 3435
subst 3419 3420 3412 3424 3436
s 42
= 1 3418
+ 42 0
s 3440
+ 415 0
s 3442
= 3443 192
add0 42
law 3445
refl 3441
law 3447
subst 3444 3440 42 3446 3448
addS 42 0
law 3450
subst 3419 3441 3438 3449 3451
refl 3417
law 3453
subst 3439 3417 3438 3452 3454
= 3414 192
refl 3413
law 3457
subst 3456 25 42 1255 3458
subst 3416 3438 3417 3455 3459
subst 3416 3417 3412 3437 3460
subst 3415 3413 3412 3461 3458
+ 3139 5
= 3463 1
+ 51 134
= 3465 260
refl 3369
law 3467
subst 3466 25 42 1255 3468
= 3140 3120
spec 3149 17 3150
spec 3470 1 3471
subst 3464 3369 3412 3469 3472
= 3408 13
= 439 1
= 1 2968
= 2968 1
= 3159 192
refl 3007
law 3479
subst 3478 1132 17 1134 3480
addS 17 0
law 3482
subst 3477 3007 167 3481 3483
refl 2944
law 3485
subst 3476 2944 167 3484 3486
subst 3475 2944 3360 3428 3487
refl 168
law 3489
subst 3474 167 3360 3488 3490
subst 3411 3368 3412 3473 3491
subst 3411 3412 3413 3462 3492
subst 3409 25 5 3410 3493
mp 169 3407 3494
intro 3495
mp 3032 503 3496
intro 3497
gen 3498
mp 106 503 3499
intro 3500
dne 3501
intro 3502
gen 3503
gen 3504
mp 175 3406 3505
intro 3506
spec 129 1 503
+ 112 5
= 3509 18
= 1957 112
= 1500 111
imp 3511 3512
= 1512 8
= 1511 5
imp 3514 3515
all 3516
spec 40 112 503
spec 3517 17 3518
spec 3513 5 3519
+ 1500 17
= 3521 1
+ 1 415
+ 132 5
= 1 3524
= 3524 1
+ 321 5
= 3527 1
+ 5 1000
spec 32 111 828
+ 17 1500
= 3531 25
refl 824
law 3533
subst 3532 112 1000 3123 3534
+ 17 127
= 1353 3536
spec 639 111 640
spec 3537 1 3538
subst 3528 824 3529 3535 3539
subst 3528 3529 3523 3530 3540
= 3524 13
spec 982 5 983
refl 158
law 3544
subst 3542 134 415 3543 3545
subst 3526 1344 3523 3541 3546
subst 3525 158 3523 3547 3545
+ 1000 5
+ 1196 17
= 3550 1
+ 1 134
+ 5 132
= 3553 8
refl 3552
law 3555
subst 3554 134 415 3543 3556
+ 1196 1
= 3558 1941
spec 22 111 3433
spec 3559 5 3560
subst 3551 3552 3523 3557 3561
= 3521 42
refl 3509
law 3564
subst 3563 112 1000 3123 3565
subst 3522 3549 3523 3562 3566
subst 3522 3523 158 3548 3567
subst 3522 158 18 503 3568
mp 3510 3520 3569
mp 113 3508 3570
intro 3571
mp 131 503 3572
intro 3573
gen 3574
mp 161 503 3575
intro 3576
dne 3577
intro 3578
gen 3579
gen 3580
gen 3581
mp 166 3507 3582
intro 3583
* 322 111
+ 3585 1
= 3586 145
imp 3587 83
all 3588
imp 3589 83
* 463 126
+ 3591 1
= 3592 3585
imp 3593 83
all 3594
imp 3595 83
* 5 111
+ 3597 351
+ 3585 3598
= 3599 145
spec 3594 3598 503
* 17 126
+ 3602 64
+ 3591 3603
= 3604 1144
= 1 322
= 1 1525
refl 991
law 3608
subst 3607 991 126 503 3609
refl 126
law 3611
subst 3606 126 991 3610 3612
* 1525 5
+ 3602 3614
+ 3591 3615
* 1525 1
= 3616 3617
= 1 1500
refl 112
law 3620
subst 3619 112 17 503 3621
subst 2311 17 112 3622 2313
= 3616 1
* 111 322
+ 3597 3625
+ 926 3626
+ 64 3627
* 991 112
* 1525 1500
= 1 3630
= 3630 1
* 1211 1000
+ 17 463
* 3634 1196
= 3635 1
+ 64 3597
+ 926 3625
+ 3637 3638
* 5 17
+ 3640 3602
+ 1931 569
+ 3641 3642
= 3643 1
+ 3597 3638
+ 64 3645
+ 3602 3642
+ 3640 3647
+ 3640 1
= 3648 3649
+ 3602 1936
+ 3602 1
+ 1931 3652
= 3651 3653
+ 3625 8
+ 3625 1
+ 5 3656
= 3655 3657
all 3658
spec 34 3597 503
spec 3659 926 3660
spec 3654 3625 3661
refl 3646
law 3663
subst 3650 3645 3627 3662 3664
+ 3641 1
+ 3640 3652
= 3666 3667
* 17 111
+ 3669 5
+ 3670 1
+ 3669 8
= 3671 3672
all 3673
spec 23 64 503
spec 3674 3597 3675
spec 3668 3638 3676
subst 3644 3646 3628 3665 3677
* 5 1000
* 322 1000
+ 3679 3680
* 17 1196
* 463 1196
+ 3682 3683
= 3684 1
+ 3637 3680
+ 3641 3683
= 3687 3666
= 3683 1
+ 326 3585
+ 1072 3591
= 3691 1
+ 926 3585
+ 1931 3591
= 3694 1936
spec 1967 111 1968
refl 3693
law 3697
subst 3695 3585 3625 3696 3698
+ 1 3591
= 3691 3700
refl 3690
law 3702
subst 3701 326 926 1969 3703
subst 3692 3693 3638 3699 3704
* 463 8
+ 1072 892
= 3706 3707
spec 2593 1 2594
spec 3708 111 3709
subst 3689 3690 3638 3705 3710
refl 3686
law 3712
subst 3688 3680 3638 3711 3713
+ 1 3683
= 3684 3715
= 3682 1
+ 59 3597
+ 69 3602
+ 1 3602
= 3719 3720
= 70 868
spec 66 5 503
spec 3722 1 3723
refl 3718
law 3725
subst 3721 59 64 3724 3726
* 111 8
+ 147 286
= 3728 3729
all 3730
spec 74 5 503
spec 3731 1 3732
spec 72 111 3733
subst 3717 3718 3637 3727 3734
refl 3681
law 3736
subst 3716 3679 3637 3735 3737
subst 3685 3686 3639 3714 3738
* 3634 1
+ 70 892
= 3740 3741
* 134 1
+ 286 59
= 3743 3744
all 3745
spec 80 5 503
spec 3746 322 3747
spec 3742 1000 3748
subst 3636 3681 3639 3739 3749
subst 3636 3639 3628 3678 3750
* 1211 112
* 3634 1500
= 3753 3740
refl 3752
law 3755
subst 3754 112 1000 3123 3756
* 1 1500
= 3630 3758
+ 1 463
= 1520 3760
spec 15 322 503
spec 3761 5 3762
refl 3629
law 3764
subst 3759 991 1211 3763 3765
subst 3632 3752 3633 3757 3766
subst 3632 3633 3628 3751 3767
subst 3631 3629 3628 3768 3765
+ 926 3597
+ 64 3770
+ 3625 3771
+ 1931 3602
+ 3640 3773
+ 569 3774
= 3775 1
+ 3625 3770
+ 64 3777
+ 569 3773
+ 3640 3779
= 3780 3649
= 3779 1
+ 3625 3597
+ 926 3783
+ 569 3602
+ 1931 3785
= 3786 1936
+ 569 1
+ 1 569
= 3788 3789
spec 15 3625 503
spec 3790 3597 3791
refl 3784
law 3793
subst 3787 3783 3626 3792 3794
+ 569 1936
+ 1931 3788
= 3796 3797
all 772
spec 34 3625 503
spec 3799 926 3800
spec 3798 3597 3801
subst 3782 3784 3627 3795 3802
refl 3778
law 3804
subst 3781 3777 3627 3803 3805
+ 569 3649
+ 3640 3788
= 3807 3808
spec 3799 64 3800
spec 3809 3770 3810
subst 3776 3778 3628 3806 3811
* 991 1
+ 3597 3813
+ 3625 3814
+ 569 3615
= 3816 3788
= 3615 1
+ 64 926
+ 3597 3819
+ 3640 1931
+ 3602 3821
= 3822 1
+ 3597 926
+ 64 3824
+ 3602 1931
+ 3640 3826
= 3827 3649
= 3652 3720
spec 15 3597 503
spec 3829 926 3830
refl 3825
law 3832
subst 3828 3824 3770 3831 3833
+ 3602 3649
= 3835 3667
spec 3659 64 3660
spec 3836 926 3837
subst 3823 3825 3771 3834 3838
= 3615 3652
= 3614 1
* 1211 1
* 3634 5
= 3843 1
+ 59 326
+ 69 1072
= 3846 1
+ 64 326
+ 3640 1072
= 3849 3649
refl 3848
law 3851
subst 3850 326 926 1969 3852
= 3846 2562
refl 3845
law 3855
subst 3854 59 64 3724 3856
subst 3847 3848 3819 3853 3857
spec 3742 1 3748
subst 3844 3845 3819 3858 3859
= 3614 64
refl 3813
law 3862
subst 3861 991 1211 3763 3863
subst 3841 3842 3819 3860 3864
refl 3814
law 3866
subst 3840 3813 3819 3865 3867
subst 3818 3820 3771 3839 3868
refl 3815
law 3870
subst 3817 3814 3771 3869 3871
+ 1 3615
= 3616 3873
+ 3585 3814
refl 3875
law 3876
subst 3874 3585 3625 3696 3877
subst 3624 3815 3772 3872 3878
subst 3624 3772 3628 3812 3879
subst 3624 3628 3629 3769 3880
subst 3618 112 17 3623 3881
subst 3605 991 126 3613 3882
mp 3600 3601 3883
intro 3884
mp 3596 503 3885
intro 3886
gen 3887
mp 115 503 3888
intro 3889
dne 3890
mp 3590 503 3891
intro 3892
gen 3893
mp 130 503 3894
intro 3895
dne 3896
intro 3897
intro 3898
gen 3899
gen 3900
gen 3901
gen 3902
mp 157 3584 3903
intro 3904
+ 322 111
+ 3906 1
= 3907 132
imp 3908 83
all 3909
imp 3910 83
+ 463 126
+ 3912 1
= 3913 3906
imp 3914 83
all 3915
imp 3916 83
+ 3906 8
= 3918 132
spec 3915 8 503
+ 3912 18
= 3921 1000
= 3921 1526
= 3921 1
+ 5 1890
+ 1 3925
+ 991 112
+ 1525 1500
= 1 3928
= 3928 1
+ 1211 1000
+ 3634 1196
= 3932 1
+ 1 1890
+ 5 3934
spec 32 1890 828
+ 322 1000
+ 5 3937
+ 463 1196
+ 17 3939
= 3940 25
= 3939 1
+ 1 3906
+ 5 3912
= 3944 8
spec 3761 111 3762
refl 3943
law 3947
subst 3945 3906 1890 3946 3948
+ 463 8
+ 5 1520
= 3950 3951
+ 459 8
+ 5 2508
= 3953 3954
all 3955
spec 34 322 503
spec 3956 1 3957
spec 3952 111 3958
subst 3942 3943 3934 3949 3959
refl 3938
law 3961
subst 3941 3937 3934 3960 3962
+ 3634 1
+ 17 1520
= 3964 3965
spec 639 322 640
spec 3966 1000 3967
subst 3933 3938 3935 3963 3968
subst 3933 3935 3926 3936 3969
+ 1211 112
+ 3634 1500
= 3972 3964
refl 3971
law 3974
subst 3973 112 1000 3123 3975
+ 1 1500
= 3928 3977
refl 3927
law 3979
subst 3978 991 1211 3763 3980
subst 3930 3971 3931 3976 3981
subst 3930 3931 3926 3970 3982
subst 3929 3927 3926 3983 3980
+ 1890 13
+ 1900 1311
= 3986 1
+ 1 1211
+ 111 3988
+ 5 3634
+ 126 3990
= 3991 1
+ 111 1211
+ 1 3993
+ 126 3634
+ 5 3995
= 3996 8
+ 126 25
= 3998 3536
spec 973 5 974
spec 3999 322 4000
refl 3994
law 4002
subst 3997 3993 3925 4001 4003
spec 973 1 974
spec 1942 1211 4005
subst 3992 3994 3926 4004 4006
+ 322 13
+ 111 4008
+ 463 1311
+ 126 4010
= 4011 127
= 4010 1
+ 1 991
+ 5 1525
= 4015 8
refl 4014
law 4017
subst 4016 991 1211 3763 4018
spec 3952 5 3958
subst 4013 4014 3988 4019 4020
refl 4009
law 4022
subst 4012 4008 3988 4021 4023
+ 1900 1
+ 126 1520
= 4025 4026
spec 994 322 995
spec 4027 13 4028
subst 3987 4009 3989 4024 4029
subst 3987 3989 3926 4007 4030
+ 1890 8
+ 1900 18
= 4033 4025
refl 4032
law 4035
subst 4034 8 13 835 4036
+ 1 18
= 3921 4038
refl 3918
law 4040
subst 4039 3906 1890 3946 4041
subst 3924 4032 3985 4037 4042
subst 3924 3985 3926 4031 4043
subst 3924 3926 3927 3984 4044
subst 3923 112 17 3623 4045
subst 3922 991 126 3613 4046
mp 3919 3920 4047
intro 4048
mp 3917 503 4049
intro 4050
gen 4051
mp 115 503 4052
intro 4053
dne 4054
mp 3911 503 4055
intro 4056
gen 4057
mp 130 503 4058
intro 4059
dne 4060
intro 4061
intro 4062
gen 4063
gen 4064
gen 4065
gen 4066
mp 144 3905 4067
intro 4068
= 1940 17
spec 2775 8 503
+ 322 18
= 4072 1
= 4072 13
= 1 126
= 1 1511
refl 1500
law 4077
subst 4076 1500 111 503 4078
refl 111
law 4080
subst 4075 111 1500 4079 4081
+ 1 1196
+ 1511 5
= 1 4084
= 4084 1
+ 1365 5
= 4087 1
+ 5 981
spec 32 126 828
+ 17 991
= 4091 25
spec 2007 1 2008
refl 1941
law 4094
subst 4092 127 981 4093 4095
+ 17 912
= 1366 4097
spec 639 126 640
spec 4098 1 4099
subst 4088 1941 4089 4096 4100
subst 4088 4089 4083 4090 4101
= 4084 13
spec 2007 5 2008
refl 1957
law 4105
subst 4103 1500 1196 4104 4106
subst 4086 3558 4083 4102 4107
subst 4085 1957 4083 4108 4106
+ 126 13
+ 322 1311
= 4111 1
+ 5 1511
= 4113 8
refl 3977
law 4115
subst 4114 1500 1196 4104 4116
all 3952
spec 34 126 503
spec 4118 1 4119
spec 972 5 4120
subst 4112 3977 4083 4117 4121
= 4072 912
refl 1940
law 4124
subst 4123 8 13 835 4125
subst 4073 4110 4083 4122 4126
subst 4073 4083 1957 4109 4127
subst 4074 1500 111 4082 4128
subst 4073 112 17 3623 4129
mp 4070 4071 4130
intro 4131
mp 2777 503 4132
intro 4133
gen 4134
mp 115 503 4135
intro 4136
dne 4137
mp 1432 503 4138
intro 4139
gen 4140
mp 115 503 4141
intro 4142
dne 4143
intro 4144
intro 4145
gen 4146
gen 4147
gen 4148
mp 125 4069 4149
intro 4150
= 1758 1
spec 105 0 503
= 1132 1
subst 4154 5 1 503 1761
mp 4152 4153 4155
intro 4156
intro 4157
gen 4158
gen 4159
mp 110 4151 4160
intro 4161
= 2980 192
spec 99 51 503
= 1 6
subst 4165 192 260 3062 3315
subst 3049 260 192 4166 3045
mp 4163 4164 4167
intro 4168
gen 4169
mp 102 4162 4170
intro 4171
spec 94 1 503
spec 3 1 503
mp 3 4173 4174
intro 4175
gen 4176
mp 97 4172 4177
intro 4178
= 3050 1
spec 89 0 503
mp 4180 4181 3054
intro 4182
gen 4183
mp 92 4179 4184
intro 4185
* 1 0
= 4187 0
spec 84 0 503
mul0 1
law 4190
mp 4188 4189 4191
intro 4192
gen 4193
mp 87 4186 4194
intro 4195
* 381 5
= 4197 1
* 1 18
* 5 381
= 4200 1
+ 868 64
+ 3597 3640
= 4203 1
+ 70 64
+ 147 3640
= 4206 2650
spec 66 1 503
spec 65 5 4208
refl 4205
law 4210
subst 4207 64 59 4209 4211
+ 1 3640
= 4203 4213
spec 65 17 4208
refl 4202
law 4216
subst 4214 868 70 4215 4217
subst 4204 4205 77 4212 4218
* 5 112
+ 3597 59
= 4220 4221
spec 74 1 503
spec 73 17 4223
spec 4222 5 4224
subst 4201 4202 77 4219 4225
* 381 1
* 1 381
= 4227 4228
spec 66 18 503
spec 4229 1 4230
subst 4198 4199 77 4226 4231
gen 4232
gen 4233
gen 4234
mp 81 4196 4235
intro 4236
* 17 3339
* 17 192
+ 69 4239
= 4238 4240
imp 72 4241
all 4242
* 5 3050
* 5 0
+ 59 4245
= 4244 4246
ind 72
* 17 1758
= 4249 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 4253 4254
= 1 1840
mul0 5
law 4257
refl 4245
law 4259
subst 4256 4245 0 4258 4260
refl 4252
law 4262
subst 4255 0 4245 4261 4263
= 1 4253
add0 59
law 4266
subst 4265 4252 59 4267 4263
subst 4251 4252 4246 4264 4268
= 4249 70
refl 4244
law 4271
subst 4270 3050 1 3054 4272
subst 4250 59 4246 4269 4273
mp 4247 4248 4274
* 111 3353
= 4276 1
* 17 9
s 18
* 111 4279
= 4280 1
+ 68 17
* 111 18
+ 4283 111
= 4284 1
+ 71 17
* 111 17
+ 4287 147
+ 4288 111
= 4289 1
+ 70 17
+ 69 4291
+ 147 111
+ 4287 4293
+ 4287 1
= 4294 4295
* 111 6
= 1 4297
mulS 17 1
law 4299
refl 4239
law 4301
subst 4298 4239 4291 4300 4302
refl 4292
law 4304
subst 4296 4291 4239 4303 4305
+ 4288 1
+ 4287 2650
= 4307 4308
* 126 111
+ 4310 5
+ 4311 1
+ 4310 8
= 4312 4313
all 4314
spec 23 69 503
spec 4315 70 4316
spec 4309 17 4317
subst 4290 4292 4240 4306 4318
= 4284 1000
refl 4282
law 4321
subst 4320 68 71 503 4322
subst 4285 4286 4240 4319 4323
mulS 17 8
law 4325
subst 4281 4282 4240 4324 4326
= 4276 286
addS 5 1
law 4329
refl 4238
law 4331
subst 4328 3339 9 4330 4332
subst 4277 4278 4240 4327 4333
intro 4334
gen 4335
mp 4243 4275 4336
gen 4337
gen 4338
mp 75 4237 4339
intro 4340
* 5 192
* 192 5
= 4342 4343
imp 65 4344
all 4345
= 4187 48
ind 65
= 4245 1
* 0 5
= 1 4350
spec 49 1 503
refl 48
law 4353
subst 4351 48 0 4352 4354
subst 4349 0 48 4355 4191
mp 4347 4348 4356
* 17 6
= 4358 1
+ 59 5
+ 69 17
= 4361 1
+ 64 5
* 6 17
= 1 4364
spec 62 1 503
spec 61 5 4366
refl 4343
law 4368
subst 4365 4343 4363 4367 4369
= 4361 42
refl 4360
law 4372
subst 4371 59 64 503 4373
subst 4362 4363 4343 4370 4374
mulS 5 1
law 4376
subst 4359 4360 4343 4375 4377
intro 4378
gen 4379
mp 4346 4357 4380
gen 4381
mp 67 4341 4382
intro 4383
* 6 192
+ 4342 192
= 4385 4386
imp 61 4387
all 4388
* 192 0
+ 4187 0
= 4390 4391
ind 61
* 6 0
= 4394 1
+ 4245 0
= 1 4396
add0 4187
law 4398
refl 4391
law 4400
subst 4397 4391 4187 4399 4401
= 1 4245
refl 4187
law 4404
subst 4403 4187 0 4191 4405
subst 2682 4187 4391 4402 4406
mul0 192
law 4408
subst 4395 0 4391 4407 4409
mp 4392 4393 4410
* 167 6
= 4412 1
+ 58 6
* 167 5
+ 4415 167
= 4416 1
+ 60 6
+ 69 5
+ 4419 167
= 4420 1
+ 60 5
s 4422
+ 4419 17
s 4424
= 4425 1
+ 4360 1
s 4427
+ 4361 5
s 4429
= 4430 1
+ 4360 192
+ 4361 6
= 4433 3341
= 1 4358
refl 4342
law 4436
subst 4435 4342 4360 4377 4437
refl 4432
law 4439
subst 4434 4360 4342 4438 4440
= 1 4433
addS 4360 1
law 4443
subst 4442 4432 4428 4444 4440
subst 4431 4432 4386 4441 4445
= 4425 192
+ 4419 1
+ 4254 5
= 4448 4449
+ 4287 5
+ 4451 1
+ 4295 5
= 4452 4453
all 4454
spec 29 59 503
spec 4455 1 4456
spec 4450 5 4457
refl 4423
law 4459
subst 4447 4422 4427 4458 4460
subst 4426 4428 4386 4446 4461
addS 60 5
law 4463
subst 4421 4423 4386 4462 4464
= 4416 3345
refl 4414
law 4467
subst 4466 58 60 503 4468
subst 4417 4418 4386 4465 4469
mulS 6 1
law 4471
subst 4413 4414 4386 4470 4472
intro 4473
gen 4474
mp 4389 4411 4475
gen 4476
mp 63 4384 4477
intro 4478
* 51 192
= 4480 192
imp 56 4481
all 4482
* 51 0
= 4484 0
ind 56
mul0 51
law 4487
mp 4485 4486 4488
* 51 6
= 4490 1
+ 55 51
+ 653 51
= 4493 1
+ 55 0
s 4495
+ 653 0
s 4497
= 4498 1
s 55
s 653
= 4501 192
refl 4500
law 4503
subst 4502 55 1 503 4504
= 4498 192
add0 55
law 4507
refl 4496
law 4509
subst 4506 4495 55 4508 4510
subst 4499 4500 192 4505 4511
addS 55 0
law 4513
subst 4494 4496 192 4512 4514
mulS 51 1
law 4516
subst 4491 4492 192 4515 4517
intro 4518
gen 4519
mp 4483 4489 4520
mp 57 4479 4521
intro 4522
= 2745 1
+ 4187 1
+ 4245 5
= 4526 1
= 4526 13
refl 4525
law 4529
subst 4528 4187 0 4191 4530
subst 4527 2 1 4174 4531
mulS 1 0
law 4533
subst 4524 4525 1 4532 4534
gen 4535
mp 54 4523 4536
intro 4537
* 0 192
= 4539 0
imp 49 4540
all 4541
* 0 0
= 4543 0
ind 49
mul0 0
law 4546
mp 4544 4545 4547
* 0 6
= 4549 1
+ 48 0
+ 4350 0
= 4552 1
add0 48
law 4554
subst 4553 48 0 503 4555
mulS 0 1
law 4557
subst 4550 4551 0 4556 4558
intro 4559
gen 4560
mp 4542 4548 4561
mp 50 4538 4562
intro 4563
= 112 25
= 111 17
imp 4565 4566
= 127 8
= 126 5
imp 4568 4569
all 4570
spec 40 17 503
spec 4571 5 4572
spec 4567 1 4573
= 415 1
spec 14 5 3044
subst 4575 13 8 4576 503
subst 1623 42 8 4577 1255
mp 36 4574 4578
intro 4579
gen 4580
gen 4581
gen 4582
mp 47 4564 4583
intro 4584
+ 17 192
= 4586 3339
imp 4587 37
imp 38 4588
all 4589
= 1758 3050
imp 4591 103
ind 38
subst 4154 3050 1 3054 503
subst 481 1758 1 4594 1764
intro 4595
mp 4592 4593 4596
= 3413 9
inj 25 8
law 4599
+ 111 6
= 4601 1
subst 4602 3339 9 4330 503
= 1 4601
addS 17 1
law 4605
refl 4586
law 4607
subst 4604 4586 3413 4606 4608
subst 3416 4586 9 4603 4609
mp 4598 4600 4610
mp 36 503 4611
intro 4612
intro 4613
gen 4614
mp 4590 4597 4615
gen 4616
gen 4617
mp 41 4585 4618
intro 4619
+ 111 18
= 4621 1
+ 381 5
= 4623 1
+ 1311 1
+ 17 112
= 398 4626
spec 639 17 640
spec 4627 1 4628
= 4623 13
refl 19
law 4631
subst 4630 18 1311 1325 4632
subst 4624 4625 31 4629 4633
= 1 4623
+ 381 1
+ 111 25
= 4636 4637
spec 1959 5 1960
spec 4638 1 4639
subst 4635 19 20 4640 4632
subst 4622 19 31 4634 4641
gen 4642
gen 4643
gen 4644
mp 35 4620 4645
intro 4646
+ 17 13
+ 134 17
= 1 4649
spec 1959 1 1960
spec 638 5 4651
refl 26
law 4653
subst 4650 26 4648 4652 4654
= 4621 112
refl 20
law 4657
subst 4656 8 13 835 4658
subst 4622 4648 26 4655 4659
subst 4624 20 26 4660 4640
gen 4661
gen 4662
gen 4663
mp 30 4647 4664
intro 4665
+ 18 192
+ 17 3339
= 4667 4668
imp 21 4669
all 4670
+ 8 0
+ 5 3050
= 4672 4673
ind 21
+ 18 0
= 4676 1
= 18 25
= 1 1758
refl 3050
law 4680
subst 4679 3050 1 3054 4681
subst 4678 1 3050 4682 1766
add0 8
law 4684
subst 4677 8 4673 4683 4685
mp 4674 4675 4686
+ 381 6
= 4688 1
s 19
s 4623
= 4691 1
s 20
s 4621
= 4694 1
+ 17 9
+ 111 4279
= 4697 112
= 1 3353
subst 4699 3339 9 4330 3390
refl 4696
law 4701
subst 4698 9 3339 4700 4702
= 1 4697
addS 17 8
law 4705
subst 4704 4696 4693 4706 4702
subst 4695 4696 4668 4703 4707
= 4691 192
refl 4690
law 4710
subst 4709 19 20 503 4711
subst 4692 4693 4668 4708 4712
addS 18 1
law 4714
subst 4689 4690 4668 4713 4715
intro 4716
gen 4717
mp 4671 4687 4718
gen 4719
gen 4720
mp 24 4666 4721
intro 4722
+ 192 5
= 3339 4724
imp 14 4725
all 4726
= 3050 2
ind 14
= 1 2328
refl 2
law 4731
subst 4730 2 1 4174 4732
subst 4152 1 2 4733 3054
mp 4728 4729 4734
= 4279 1
s 13
+ 6 17
= 1 4738
spec 11 1 503
spec 10 5 4740
refl 4724
law 4742
subst 4739 4724 4737 4741 4743
= 4279 192
refl 9
law 4746
subst 4745 8 13 503 4747
subst 4736 4737 4724 4744 4748
subst 3354 9 4724 4749 4330
intro 4750
gen 4751
mp 4727 4735 4752
gen 4753
mp 16 4723 4754
intro 4755
+ 6 192
s 3339
= 4757 4758
imp 10 4759
all 4760
+ 192 0
= 4762 3051
ind 10
+ 6 0
= 4765 1
subst 3292 1 3050 4682 3315
add0 192
law 4768
subst 4766 192 3051 4767 4769
mp 4763 4764 4770
+ 167 6
= 4772 1
s 7
s 3355
= 4775 1
s 9
s 4279
= 4778 192
refl 4777
law 4780
subst 4779 9 3339 4700 4781
= 4775 192
refl 4774
law 4784
subst 4783 7 9 503 4785
subst 4776 4777 4758 4782 4786
addS 6 1
law 4788
subst 4773 4774 4758 4787 4789
intro 4790
gen 4791
mp 4761 4771 4792
gen 4793
mp 12 4756 4794
intro 4795
+ 0 192
= 4797 192
imp 3 4798
all 4799
+ 0 0
= 4801 0
ind 3
add0 0
law 4804
mp 4802 4803 4805
+ 0 6
= 4807 1
s 2
s 2328
= 4810 192
refl 4809
law 4812
subst 4811 2 1 503 4813
addS 0 1
law 4815
subst 4808 4809 192 4814 4816
intro 4817
gen 4818
mp 4800 4806 4819
mp 4 4796 4820"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ 0))))))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ 0)))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → ((((n0 * n3) + n2) = n1) → (n2 = n1)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((n1 = ((Nat.succ (Nat.succ 0)) * n4)) → ((n0 = ((n1 * n2) + n3)) → ((n0 = (((Nat.succ (Nat.succ 0)) * n5) + n6)) → ((n3 = (((Nat.succ (Nat.succ 0)) * n7) + n8)) → (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n6 = n8)))))))))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ 0))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → (((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ 0)))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → ((((n0 * n3) + n2) = n1) → (n2 = n1)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((n1 = ((Nat.succ (Nat.succ 0)) * n4)) → ((n0 = ((n1 * n2) + n3)) → ((n0 = (((Nat.succ (Nat.succ 0)) * n5) + n6)) → ((n3 = (((Nat.succ (Nat.succ 0)) * n7) + n8)) → ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ (Nat.succ 0)))) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ (Nat.succ 0)))) → (n6 = n8))))))))))))))))))) :=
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
